/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun
-/

module

public import Cslib.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.MinMax

/-!
# The RRT* sampling-based motion-planning algorithm

This file is a direct Lean rendering of Algorithm 6 (RRT*) in
[KaramanFrazzoli2011].

The algorithm is deterministic once its sample sequence has been fixed:
`run` consumes a supplied list `[SampleFree₁, …, SampleFreeₙ]`, in order, and
returns the finite directed graph produced by the pseudocode. The interface
neither samples nor assumes that the list is i.i.d. or contained in any free
space. Vertex and edge sets are represented by insertion-ordered duplicate-free
lists. As in the source, `Nearest` is an `argmin`; ties go to the earliest
inserted vertex. The two `foreach` loops over `Xnear` likewise run in insertion
order over the pre-insertion vertex list.

The source defines `Parent` and `Cost` only for the maintained tree. If every
accepted steering output is new, the graph stays a tree and the definitions here
agree with the source. The literal set updates do not skip a repeated steering
output: line 13 can then add a self-loop or a second incoming edge. Outside the
tree case, `Graph.parent` reads the earliest incoming edge and `Graph.cost` is
a bounded extension, as documented below; the source leaves that case undefined.

The file deliberately formalises only the program. It does not state or prove
probabilistic completeness, asymptotic optimality, or complexity results for
RRT*.

## Main definitions

- `Setup` packages `Steer`, the collision test, the line cost and the
  parameters; `Nearest` and `Near` use the ambient (pseudo)metric.
- `Graph` is the finite directed graph `(V, E)` maintained by the algorithm.
- `step` is one loop iteration, and `run` is the complete algorithm.
- `Euclidean.steer` instantiates `Steer` on `ℝ^d`; `Euclidean.setup` combines
  it with a caller-supplied collision test and a line cost that defaults to
  Euclidean distance.

## Implementation notes

Algorithm 6 writes `ObtacleFree` (sic) in its first connection test and
`CollisionFree` thereafter. §3.1 defines only the latter, as the segment test,
so a single `collisionFree` primitive is used throughout.

`nearRadius` uses the natural logarithm; the source does not state a base,
and another base only rescales `γRRT*`. At `card V = 1` the formula gives
radius `0`, although §3.1 states `Near` for `r > 0`; `near` extends it as the
closed ball of radius `0`. `Setup` also admits `η = 0`, `γRRT* = 0` and
`d = 1`, whereas the source assumes `η > 0` (§3.1) and `d ≥ 2` (§2.1).
`Euclidean.Point d` is all of `ℝ^d`, which contains the source's
configuration space `X = (0, 1)^d`.

The source defines `Parent` and `Cost` from the current tree. Here they are
likewise derived from the current edge list, rather than cached, so rewiring
automatically changes the costs of descendants.

Caller-supplied `Setup` fields are not checked against the source's primitive
contracts. In particular, `Euclidean.setup` models the §3.1 collision test only
when its supplied predicate satisfies `Euclidean.IsCollisionFreeFor`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RRTStar

universe u

variable {State : Type u}

/-- The primitive procedures and numerical parameters used by RRT*.

`steer x y` is the source's `Steer(x, y)`, `collisionFree x y` is its Boolean
straight-line collision test, and `lineCost x y` is `c(Line(x, y))`. The
parameters `eta`, `gamma`, and `dimension` are the source's `η`, `γRRT*`, and
state-space dimension `d`, respectively. -/
structure Setup (State : Type u) where
  /-- The steering primitive. -/
  steer : State → State → State
  /-- The straight-line collision test. -/
  collisionFree : State → State → Bool
  /-- The cost assigned to a straight-line path. -/
  lineCost : State → State → NNReal
  /-- The steering bound and the cap on the connection radius. -/
  eta : NNReal
  /-- The connection-radius constant `γRRT*`. -/
  gamma : NNReal
  /-- The dimension of the state space. -/
  dimension : ℕ+

/-- A finite directed graph represented by vertex and directed-edge lists.

Updates starting from `initial` maintain insertion order and avoid duplicate
entries, but the structure itself imposes neither invariant. Algorithm edges
point from parent to child; in a non-tree graph, an edge `(x, y)` need not be
the edge read by `Graph.parent` for `y`. -/
structure Graph (State : Type u) where
  /-- The graph's vertices, in insertion order. -/
  vertices : List State
  /-- The graph's directed edges, in insertion order. -/
  edges : List (State × State)
deriving DecidableEq

namespace Graph

/-- The graph at line 1 of the pseudocode: `V ← {xinit}; E ← ∅`. -/
def initial (root : State) : Graph State :=
  ⟨[root], []⟩

@[simp]
theorem vertices_initial (root : State) : (initial root).vertices = [root] :=
  rfl

@[simp]
theorem edges_initial (root : State) : (initial root).edges = [] :=
  rfl

variable [DecidableEq State]

/-- Insert a vertex if it is not already present, as in the set update
`V ← V ∪ {xnew}`. -/
def addVertex (g : Graph State) (x : State) : Graph State :=
  if x ∈ g.vertices then g else { g with vertices := g.vertices ++ [x] }

theorem mem_vertices_addVertex {g : Graph State} {x y : State} :
    x ∈ (g.addVertex y).vertices ↔ x ∈ g.vertices ∨ x = y := by
  unfold addVertex
  split_ifs with hy
  · constructor
    · exact Or.inl
    · rintro (hx | rfl)
      · exact hx
      · exact hy
  · simp

theorem addVertex_length_le (g : Graph State) (x : State) :
    (g.addVertex x).vertices.length ≤ g.vertices.length + 1 := by
  unfold addVertex
  split_ifs <;> simp

theorem addVertex_nodup {g : Graph State} (hg : g.vertices.Nodup) (x : State) :
    (g.addVertex x).vertices.Nodup := by
  unfold addVertex
  split_ifs with hx
  · exact hg
  · simpa [hx] using hg.append (List.nodup_singleton x)

/-- Insert a directed edge if it is not already present. -/
def addEdge (g : Graph State) (e : State × State) : Graph State :=
  if e ∈ g.edges then g else { g with edges := g.edges ++ [e] }

@[simp]
theorem vertices_addEdge (g : Graph State) (e : State × State) :
    (g.addEdge e).vertices = g.vertices := by
  unfold addEdge
  split_ifs <;> rfl

/-- Remove the first occurrence of a directed edge. -/
def eraseEdge (g : Graph State) (e : State × State) : Graph State :=
  { g with edges := g.edges.erase e }

@[simp]
theorem vertices_eraseEdge (g : Graph State) (e : State × State) :
    (g.eraseEdge e).vertices = g.vertices :=
  rfl

/-- The parent of a vertex under the edge-list reading used here: the root is
its own parent; other vertices use the source of their earliest incoming edge,
or themselves when there is no such edge.

For a rooted tree this is the source's `Parent`. A vertex whose earliest
incoming edge is a self-loop is likewise its own parent. After a repeated
steering output, the earliest incoming edge can be stale and need not be the
edge most recently inserted by a rewire. -/
def parent (g : Graph State) (root x : State) : State :=
  if x = root then root
  else
    ((g.edges.find? fun e => decide (e.2 = x)).map Prod.fst).getD x

/-- Cost accumulated along at most `fuel` parent links. The walk stops with `0` at the root,
at a vertex that `Graph.parent` returns as its own parent (no incoming edge, or an earliest
incoming edge that is a self-loop), or when `fuel` runs out. -/
def costUpTo (setup : Setup State) (g : Graph State) (root x : State) : ℕ → NNReal
  | 0 => 0
  | fuel + 1 =>
      if x = root then 0
      else
        let p := g.parent root x
        if p = x then 0 else costUpTo setup g root p fuel + setup.lineCost p x

/-- The cost accumulated along the first-parent chain from the root to `x`.

On a rooted tree this is the source's `Cost`, and the `card V + 1` link bound is inert. On
other graphs it is a total extension that the source does not define: a vertex that is its own
parent has cost `0`, and on a parent cycle the sum is truncated after `card V + 1` links. -/
def cost (setup : Setup State) (g : Graph State) (root x : State) : NNReal :=
  g.costUpTo setup root x (g.vertices.length + 1)

@[simp]
theorem cost_root (setup : Setup State) (g : Graph State) (root : State) :
    g.cost setup root root = 0 := by
  simp [cost, costUpTo]

/-- Replace the incoming edge to `child` currently read by `parent` with the
edge from `newParent`, as in line 16 of the pseudocode. -/
def replaceParent (g : Graph State) (root child newParent : State) : Graph State :=
  (g.eraseEdge (g.parent root child, child)).addEdge (newParent, child)

@[simp]
theorem vertices_replaceParent (g : Graph State) (root child newParent : State) :
    (g.replaceParent root child newParent).vertices = g.vertices := by
  simp only [replaceParent, vertices_addEdge, vertices_eraseEdge]

end Graph

variable [DecidableEq State]

/-- The connection radius at line 7, using the natural logarithm:
`min {γRRT* (log (card V) / card V) ^ (1 / d), η}`. -/
noncomputable def nearRadius (setup : Setup State) (vertexCount : ℕ) : NNReal :=
  min
    (Real.toNNReal
      ((setup.gamma : ℝ) *
        (Real.log vertexCount / vertexCount) ^
          (((setup.dimension : ℕ) : ℝ)⁻¹)))
    setup.eta

variable [PseudoMetricSpace State]

/-- The `Nearest` primitive: a vertex minimising the distance to `x`. Ties are
broken in favour of the earliest inserted vertex. -/
noncomputable def nearest (vertices : List State) (x : State) : Option State :=
  vertices.argmin (fun v => dist x v)

omit [DecidableEq State] in
theorem mem_of_nearest_eq_some {vertices : List State} {x v : State}
    (h : nearest vertices x = some v) : v ∈ vertices :=
  List.argmin_mem (by simpa [nearest, Option.mem_def] using h)

omit [DecidableEq State] in
theorem dist_nearest_le {vertices : List State} {x v w : State}
    (hv : nearest vertices x = some v) (hw : w ∈ vertices) :
    dist x v ≤ dist x w :=
  List.le_of_mem_argmin hw (by simpa [nearest, Option.mem_def] using hv)

/-- The `Near` primitive: vertices in the closed ball of the given radius
centred at `x`, retaining insertion order. -/
noncomputable def near (vertices : List State) (x : State) (radius : NNReal) : List State :=
  vertices.filter fun v => dist x v ≤ radius

omit [DecidableEq State] in
@[simp]
theorem mem_near {vertices : List State} {x v : State} {radius : NNReal} :
    v ∈ near vertices x radius ↔ v ∈ vertices ∧ dist x v ≤ radius := by
  simp [near]

/-- Lines 9–12: start with `xnearest` and replace it by a collision-free
near vertex whenever the latter gives a strictly smaller cost to `xNew`.
Costs are read from `g`, before `xNew`'s parent edge is inserted. -/
noncomputable def chooseParent (setup : Setup State) (g : Graph State) (root xNew xNearest : State)
    (nearVertices : List State) : State × NNReal :=
  nearVertices.foldl
    (fun best xNear =>
      let candidateCost := g.cost setup root xNear + setup.lineCost xNear xNew
      if setup.collisionFree xNear xNew && candidateCost < best.2 then
        (xNear, candidateCost)
      else best)
    (xNearest, g.cost setup root xNearest + setup.lineCost xNearest xNew)

/-- Lines 14–16: process the near vertices in order, rewiring each through
`xNew` when that route is collision-free and strictly cheaper in the graph as
updated by earlier rewires in this loop. -/
noncomputable def rewire (setup : Setup State) (root xNew : State) (nearVertices : List State)
    (g : Graph State) : Graph State :=
  nearVertices.foldl
    (fun current xNear =>
      if setup.collisionFree xNew xNear &&
          current.cost setup root xNew + setup.lineCost xNew xNear <
            current.cost setup root xNear then
        current.replaceParent root xNear xNew
      else current)
    g

omit [PseudoMetricSpace State] in
theorem vertices_rewire (setup : Setup State) (root xNew : State)
    (nearVertices : List State) (g : Graph State) :
    (rewire setup root xNew nearVertices g).vertices = g.vertices := by
  unfold rewire
  induction nearVertices generalizing g with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.foldl_cons]
      split
      · simpa using ih (g := g.replaceParent root y xNew)
      · simpa using ih (g := g)

/-- One RRT* loop iteration after the connection radius has been selected.

This is lines 3–16 with the radius from line 7 supplied as an argument. The
neighborhood is computed from `g`, and parent selection reads costs from `g`;
insertion of the still-unconnected vertex is materialized immediately before
its parent edge. The source-specific `step` below supplies `nearRadius`. -/
noncomputable def stepWithRadius (setup : Setup State) (root : State) (radius : NNReal)
    (g : Graph State) (sample : State) : Graph State :=
  match nearest g.vertices sample with
  | none => g
  | some xNearest =>
      let xNew := setup.steer xNearest sample
      if setup.collisionFree xNearest xNew then
        let nearVertices := near g.vertices xNew radius
        let xMin := (chooseParent setup g root xNew xNearest nearVertices).1
        rewire setup root xNew nearVertices
          ((g.addVertex xNew).addEdge (xMin, xNew))
      else g

theorem root_mem_vertices_stepWithRadius (setup : Setup State) (root : State)
    (radius : NNReal) {g : Graph State} (sample : State) (hroot : root ∈ g.vertices) :
    root ∈ (stepWithRadius setup root radius g sample).vertices := by
  cases h : nearest g.vertices sample with
  | none => simpa [stepWithRadius, h] using hroot
  | some xNearest =>
      by_cases hc : setup.collisionFree xNearest (setup.steer xNearest sample) = true
      · have hmem : root ∈ (g.addVertex (setup.steer xNearest sample)).vertices :=
          Graph.mem_vertices_addVertex.2 (Or.inl hroot)
        simpa [stepWithRadius, h, hc, vertices_rewire] using hmem
      · simpa [stepWithRadius, h, hc] using hroot

theorem nodup_vertices_stepWithRadius (setup : Setup State) (root : State)
    (radius : NNReal) {g : Graph State} (sample : State) (hg : g.vertices.Nodup) :
    (stepWithRadius setup root radius g sample).vertices.Nodup := by
  cases h : nearest g.vertices sample with
  | none => simpa [stepWithRadius, h] using hg
  | some xNearest =>
      by_cases hc : setup.collisionFree xNearest (setup.steer xNearest sample) = true
      · simpa [stepWithRadius, h, hc, vertices_rewire] using Graph.addVertex_nodup hg _
      · simpa [stepWithRadius, h, hc] using hg

theorem vertices_length_stepWithRadius_le (setup : Setup State) (root : State)
    (radius : NNReal) (g : Graph State) (sample : State) :
    (stepWithRadius setup root radius g sample).vertices.length ≤
      g.vertices.length + 1 := by
  cases h : nearest g.vertices sample with
  | none => simp [stepWithRadius, h]
  | some xNearest =>
      by_cases hc : setup.collisionFree xNearest (setup.steer xNearest sample) = true
      · simpa [stepWithRadius, h, hc, vertices_rewire] using Graph.addVertex_length_le g _
      · simp [stepWithRadius, h, hc]

/-- One iteration of RRT*, using the source's connection-radius formula. -/
noncomputable def step (setup : Setup State) (root : State) (g : Graph State) (sample : State) :
    Graph State :=
  stepWithRadius setup root (nearRadius setup g.vertices.length) g sample

/-- Run the loop with a general connection-radius schedule. At each iteration,
the schedule receives the current number of vertices. -/
noncomputable def runWithRadius (setup : Setup State) (root : State) (radiusOf : ℕ → NNReal)
    (samples : List State) : Graph State :=
  samples.foldl
    (fun g sample => stepWithRadius setup root (radiusOf g.vertices.length) g sample)
    (Graph.initial root)

@[simp]
theorem runWithRadius_nil (setup : Setup State) (root : State) (radiusOf : ℕ → NNReal) :
    runWithRadius setup root radiusOf [] = Graph.initial root :=
  rfl

@[simp]
theorem runWithRadius_cons (setup : Setup State) (root sample : State)
    (radiusOf : ℕ → NNReal) (samples : List State) :
    runWithRadius setup root radiusOf (sample :: samples) =
      samples.foldl
        (fun g next => stepWithRadius setup root (radiusOf g.vertices.length) g next)
        (stepWithRadius setup root (radiusOf 1) (Graph.initial root) sample) :=
  rfl

theorem root_mem_vertices_runWithRadius (setup : Setup State) (root : State)
    (radiusOf : ℕ → NNReal) (samples : List State) :
    root ∈ (runWithRadius setup root radiusOf samples).vertices := by
  unfold runWithRadius
  have aux : ∀ (samples : List State) (g : Graph State), root ∈ g.vertices →
      root ∈ (samples.foldl
        (fun current sample =>
          stepWithRadius setup root (radiusOf current.vertices.length) current sample)
        g).vertices := by
    intro samples
    induction samples with
    | nil => intro g hg; exact hg
    | cons sample samples ih =>
        intro g hg
        exact ih _ (root_mem_vertices_stepWithRadius setup root _ sample hg)
  exact aux samples _ (by simp [Graph.initial])

theorem nodup_vertices_runWithRadius (setup : Setup State) (root : State)
    (radiusOf : ℕ → NNReal) (samples : List State) :
    (runWithRadius setup root radiusOf samples).vertices.Nodup := by
  unfold runWithRadius
  have aux : ∀ (samples : List State) (g : Graph State), g.vertices.Nodup →
      (samples.foldl
        (fun current sample =>
          stepWithRadius setup root (radiusOf current.vertices.length) current sample)
        g).vertices.Nodup := by
    intro samples
    induction samples with
    | nil => intro g hg; exact hg
    | cons sample samples ih =>
        intro g hg
        exact ih _ (nodup_vertices_stepWithRadius setup root _ sample hg)
  exact aux samples _ (by simp [Graph.initial])

theorem vertices_length_runWithRadius_le (setup : Setup State) (root : State)
    (radiusOf : ℕ → NNReal) (samples : List State) :
    (runWithRadius setup root radiusOf samples).vertices.length ≤ samples.length + 1 := by
  unfold runWithRadius
  have aux : ∀ (samples : List State) (g : Graph State),
      (samples.foldl
        (fun current sample =>
          stepWithRadius setup root (radiusOf current.vertices.length) current sample)
        g).vertices.length ≤ g.vertices.length + samples.length := by
    intro samples
    induction samples with
    | nil => intro g; simp
    | cons sample samples ih =>
        intro g
        simp only [List.foldl_cons, List.length_cons]
        have hstep := vertices_length_stepWithRadius_le setup root
          (radiusOf g.vertices.length) g sample
        have hrest := ih (stepWithRadius setup root (radiusOf g.vertices.length) g sample)
        omega
  have h := aux samples (Graph.initial root)
  simp only [Graph.vertices_initial, List.length_cons, List.length_nil] at h
  omega

/-- Fold RRT* over a supplied finite sample list, using the source radius
schedule and returning `G = (V, E)` as in line 17. -/
noncomputable def run (setup : Setup State) (root : State) (samples : List State) : Graph State :=
  runWithRadius setup root (nearRadius setup) samples

/-- `run` is the fold of the one-iteration operation `step`. -/
theorem run_eq_foldl_step (setup : Setup State) (root : State) (samples : List State) :
    run setup root samples = samples.foldl (step setup root) (Graph.initial root) :=
  rfl

@[simp]
theorem run_nil (setup : Setup State) (root : State) :
    run setup root [] = Graph.initial root :=
  rfl

theorem root_mem_vertices_run (setup : Setup State) (root : State)
    (samples : List State) :
    root ∈ (run setup root samples).vertices :=
  root_mem_vertices_runWithRadius setup root _ samples

theorem nodup_vertices_run (setup : Setup State) (root : State)
    (samples : List State) :
    (run setup root samples).vertices.Nodup :=
  nodup_vertices_runWithRadius setup root _ samples

/-- The source's bound `card V ≤ n + 1` for the returned graph. -/
theorem vertices_length_run_le (setup : Setup State) (root : State)
    (samples : List State) :
    (run setup root samples).vertices.length ≤ samples.length + 1 :=
  vertices_length_runWithRadius_le setup root _ samples

namespace Euclidean

/-- Points in the Euclidean state space `ℝ ^ d`. -/
abbrev Point (d : ℕ+) := EuclideanSpace ℝ (Fin (d : ℕ))

/-- Radial steering toward `y`: return `y` when it is within `η` of `x`, and
otherwise the point on the segment from `x` toward `y` at distance `η` from
`x`. This is the closed-ball `argmin` of the source's `Steer` definition. -/
noncomputable def steer (eta : NNReal) {d : ℕ+} (x y : Point d) : Point d :=
  if dist x y ≤ eta then y
  else x + ((eta : ℝ) / dist x y) • (y - x)

theorem steer_eq_of_dist_le (eta : NNReal) {d : ℕ+} {x y : Point d}
    (h : dist x y ≤ eta) :
    steer eta x y = y := by
  simp [steer, h]

theorem dist_steer_le (eta : NNReal) {d : ℕ+} (x y : Point d) :
    dist x (steer eta x y) ≤ eta := by
  unfold steer
  split_ifs with h
  · exact h
  · have hdist : 0 < dist x y := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    have hnorm :
        dist x (x + ((eta : ℝ) / dist x y) • (y - x)) =
          |(eta : ℝ) / dist x y| * dist x y := by
      have hsub : x - (x + ((eta : ℝ) / dist x y) • (y - x)) =
          -(((eta : ℝ) / dist x y) • (y - x)) := by abel
      have hnormyx : ‖y - x‖ = dist x y := by rw [dist_eq_norm, norm_sub_rev]
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, hnormyx]
    have hfin : |(eta : ℝ) / dist x y| * dist x y = (eta : ℝ) := by
      rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hdist.ne']
    exact le_of_eq (hnorm.trans hfin)

/-- The Euclidean steering point is no farther from `y` than any other point
in the closed ball of radius `eta` around `x`. -/
theorem dist_steer_le_dist (eta : NNReal) {d : ℕ+} (x y z : Point d)
    (hz : dist x z ≤ eta) :
    dist (steer eta x y) y ≤ dist z y := by
  unfold steer
  split_ifs with h
  · simp
  · have hdist : 0 < dist x y := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    have hsteer : dist (x + ((eta : ℝ) / dist x y) • (y - x)) y =
        dist x y - eta := by
      have hsub : (x + ((eta : ℝ) / dist x y) • (y - x)) - y =
          (1 - ((eta : ℝ) / dist x y)) • (x - y) := by
        rw [sub_smul, one_smul, smul_sub, smul_sub]
        abel
      have ht : 0 ≤ 1 - ((eta : ℝ) / dist x y) := by
        rw [sub_nonneg, div_le_one hdist]
        exact le_of_lt (lt_of_not_ge h)
      calc
        dist (x + ((eta : ℝ) / dist x y) • (y - x)) y =
            (1 - ((eta : ℝ) / dist x y)) * dist x y := by
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht, ← dist_eq_norm]
        _ = dist x y - eta := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hdist.ne']
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [hsteer]
    have hz' : dist x z ≤ (eta : ℝ) := hz
    linarith

/-- The intended meaning of a Boolean straight-line collision test with
respect to an obstacle-free set, following §3.1 of the source. -/
def IsCollisionFreeFor {d : ℕ+} (free : Set (Point d))
    (collisionFree : Point d → Point d → Bool) : Prop :=
  ∀ x y, collisionFree x y ↔ segment ℝ x y ⊆ free

/-- Assemble the Euclidean RRT* primitives. The straight-line cost defaults to
Euclidean distance. -/
noncomputable def setup (eta gamma : NNReal) {d : ℕ+}
    (collisionFree : Point d → Point d → Bool)
    (lineCost : Point d → Point d → NNReal := fun x y => nnDist x y) :
    Setup (Point d) where
  steer := steer eta
  collisionFree := collisionFree
  lineCost := lineCost
  eta := eta
  gamma := gamma
  dimension := d

@[simp]
theorem setup_steer (eta gamma : NNReal) {d : ℕ+}
    (collisionFree : Point d → Point d → Bool)
    (lineCost : Point d → Point d → NNReal) :
    (setup eta gamma collisionFree lineCost).steer = steer eta :=
  rfl

end Euclidean

end Cslib.Algorithms.Lean.RRTStar
