/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun
-/
import Cslib.Algorithms.Lean.RRTStar

set_option linter.hashCommand false

open Cslib.Algorithms.Lean

/-- A toy RRT* setup on the natural-number line. Steering jumps straight to the
sample and every segment is collision-free. The direct edge from `0` to `10`
is artificially expensive, so the algorithm should later rewire `10` through
the cheaper intermediate vertex `1`. -/
def rrtStarToySetup : RRTStar.Setup ℕ where
  steer _ y := y
  collisionFree _ _ := true
  lineCost x y := if x = 0 ∧ y = 10 then 100 else (Int.natAbs ((x : ℤ) - (y : ℤ)) : NNReal)
  eta := 10
  gamma := 1
  dimension := 1

/-- A setup in which every connection collides, so no sample is ever added. -/
def rrtStarBlockedSetup : RRTStar.Setup ℕ where
  steer _ y := y
  collisionFree _ _ := false
  lineCost x y := (Int.natAbs ((x : ℤ) - (y : ℤ)) : NNReal)
  eta := 10
  gamma := 1
  dimension := 1

-- The initial graph contains only the root.
#guard (RRTStar.Graph.initial 0).vertices = [0]
#guard (RRTStar.Graph.initial 0).edges = []

-- Vertices and edges are appended once; duplicates are ignored.
#guard ((RRTStar.Graph.initial 0).addVertex 10).vertices = [0, 10]
#guard (((RRTStar.Graph.initial 0).addVertex 10).addVertex 10).vertices = [0, 10]
#guard (((RRTStar.Graph.initial 0).addVertex 10).addEdge (0, 10)).edges = [(0, 10)]
#guard ((((RRTStar.Graph.initial 0).addVertex 10).addEdge (0, 10)).addEdge (0, 10)).edges
  = [(0, 10)]

-- The parent pointers read off the edge list; the root is its own parent.
#guard (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ).parent 0 10 = 0
#guard (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ).parent 0 0 = 0
#guard (⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ : RRTStar.Graph ℕ).parent 0 10 = 1

-- The root-to-vertex cost accumulates line costs along parent links.
example : (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ).cost rrtStarToySetup 0 10 = 100 := by
  norm_num [RRTStar.Graph.cost, RRTStar.Graph.costUpTo, RRTStar.Graph.parent, rrtStarToySetup]

example : (⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ : RRTStar.Graph ℕ).cost rrtStarToySetup 0 10
    = 10 := by
  norm_num [RRTStar.Graph.cost, RRTStar.Graph.costUpTo, RRTStar.Graph.parent, rrtStarToySetup]

-- `nearest` picks the closest vertex, breaking ties towards earlier vertices.
example : RRTStar.nearest [0, 4] 3 = some 4 := by
  norm_num [RRTStar.nearest, List.argmin_cons, Nat.dist_eq]

example : RRTStar.nearest [0, 2] 1 = some 0 := by
  norm_num [RRTStar.nearest, List.argmin_cons, Nat.dist_eq]

-- `near` keeps the vertices in the closed ball, in insertion order.
example : RRTStar.near [0, 1, 10] 1 5 = [0, 1] := by
  norm_num [RRTStar.near, Nat.dist_eq]

-- When every segment collides, the loop never extends the initial graph.
example : RRTStar.runWithRadius rrtStarBlockedSetup 0 (fun _ => 20) [5, 7]
    = RRTStar.Graph.initial 0 := by
  simp [RRTStar.runWithRadius, RRTStar.stepWithRadius, RRTStar.nearest, rrtStarBlockedSetup]

-- The full loop on the toy inputs: `10` is first attached directly to the root
-- at cost `100`; when `1` arrives it attaches to the root, and `10` is rewired
-- through `1`, lowering its cost to `10`.
example : RRTStar.runWithRadius rrtStarToySetup 0 (fun _ => 20) [10, 1]
    = ⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ := by
  have h1 : RRTStar.stepWithRadius rrtStarToySetup 0 20 (RRTStar.Graph.initial 0) 10
      = ⟨[0, 10], [(0, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge, RRTStar.Graph.eraseEdge,
      RRTStar.Graph.replaceParent, RRTStar.Graph.initial, List.argmin_cons, Nat.dist_eq]
  have h2 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ) 1
      = ⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge, RRTStar.Graph.eraseEdge,
      RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  simp [RRTStar.runWithRadius, h1, h2]

-- `Near` uses the closed ball, including boundary points and radius zero.
example : RRTStar.near [0, 6] 1 5 = [0, 6] := by
  norm_num [RRTStar.near, Nat.dist_eq]

example : RRTStar.near [0] 0 0 = [0] := by
  norm_num [RRTStar.near, Nat.dist_eq]

-- Parent choice replaces the nearest seed only on a strict improvement: here
-- vertex `0` ties the seed `1` at cost `2` and does not win.
example : (RRTStar.chooseParent rrtStarToySetup
    (⟨[0, 1], [(0, 1)]⟩ : RRTStar.Graph ℕ) 0 2 1 [0]).1 = 1 := by
  norm_num [RRTStar.chooseParent, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
    RRTStar.Graph.parent, rrtStarToySetup]

-- At `card V = 1` the source radius is zero because `log 1 = 0`. This checks
-- `nearRadius` alone (an internal `card V + 1` would fail it); the count that
-- the loop supplies is checked by the schedule test below.
example : RRTStar.nearRadius rrtStarToySetup 1 = 0 := by
  simp [RRTStar.nearRadius, rrtStarToySetup]

-- Only the pre-insertion count gives radius `9` at the second iteration,
-- admitting `10` for rewiring. A post-insertion count would use radius `0`
-- there and leave the expensive edge in place.
example : RRTStar.runWithRadius rrtStarToySetup 0
    (fun n => if n = 2 then 9 else 0) [10, 1]
    = ⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ := by
  have h1 : RRTStar.stepWithRadius rrtStarToySetup 0 0 (RRTStar.Graph.initial 0) 10
      = ⟨[0, 10], [(0, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge, RRTStar.Graph.eraseEdge,
      RRTStar.Graph.replaceParent, RRTStar.Graph.initial, List.argmin_cons, Nat.dist_eq]
  have h2 : RRTStar.stepWithRadius rrtStarToySetup 0 9
        (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ) 1
      = ⟨[0, 10, 1], [(0, 1), (1, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge, RRTStar.Graph.eraseEdge,
      RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  simp [RRTStar.runWithRadius, h1, h2]

-- Ties between distinct vertices keep `xnearest` as parent, and a rewire
-- that only ties the existing cost does not happen. Both comparisons in
-- Algorithm 6 are strict.
example : RRTStar.runWithRadius rrtStarToySetup 0 (fun _ => 20) [3, 1, 4]
    = ⟨[0, 3, 1, 4], [(0, 3), (0, 1), (3, 4)]⟩ := by
  have h1 : RRTStar.stepWithRadius rrtStarToySetup 0 20 (RRTStar.Graph.initial 0) 3
      = ⟨[0, 3], [(0, 3)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, RRTStar.Graph.initial,
      List.argmin_cons, Nat.dist_eq]
  have h2 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 3], [(0, 3)]⟩ : RRTStar.Graph ℕ) 1
      = ⟨[0, 3, 1], [(0, 3), (0, 1)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  have h3 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 3, 1], [(0, 3), (0, 1)]⟩ : RRTStar.Graph ℕ) 4
      = ⟨[0, 3, 1, 4], [(0, 3), (0, 1), (3, 4)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  simp [RRTStar.runWithRadius, h1, h2, h3]

-- Rewiring is scored against the current graph: after `10` is rewired, its
-- child `21` already has cost `21`, tying the route through `1`, so its edge
-- stays. Against the stale graph, `21` would still appear to cost `111`.
example : RRTStar.runWithRadius rrtStarToySetup 0 (fun _ => 20) [10, 21, 1]
    = ⟨[0, 10, 21, 1], [(10, 21), (0, 1), (1, 10)]⟩ := by
  have h1 : RRTStar.stepWithRadius rrtStarToySetup 0 20 (RRTStar.Graph.initial 0) 10
      = ⟨[0, 10], [(0, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, RRTStar.Graph.initial,
      List.argmin_cons, Nat.dist_eq]
  have h2 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ) 21
      = ⟨[0, 10, 21], [(0, 10), (10, 21)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  have h3 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 10, 21], [(0, 10), (10, 21)]⟩ : RRTStar.Graph ℕ) 1
      = ⟨[0, 10, 21, 1], [(10, 21), (0, 1), (1, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  simp [RRTStar.runWithRadius, h1, h2, h3]

-- A repeated sample follows the pseudocode's literal set updates: the second
-- `10` inserts the self-loop `(10, 10)`. That stale edge is then the earliest
-- incoming edge read for `10` after the third step. This is the non-tree case
-- on which the source's `Parent` and `Cost` are not defined.
example : RRTStar.runWithRadius rrtStarToySetup 0 (fun _ => 20) [10, 10, 1]
    = ⟨[0, 10, 1], [(10, 10), (0, 1), (1, 10)]⟩ := by
  have h1 : RRTStar.stepWithRadius rrtStarToySetup 0 20 (RRTStar.Graph.initial 0) 10
      = ⟨[0, 10], [(0, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, RRTStar.Graph.initial,
      List.argmin_cons, Nat.dist_eq]
  have h2 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 10], [(0, 10)]⟩ : RRTStar.Graph ℕ) 10
      = ⟨[0, 10], [(0, 10), (10, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  have h3 : RRTStar.stepWithRadius rrtStarToySetup 0 20
        (⟨[0, 10], [(0, 10), (10, 10)]⟩ : RRTStar.Graph ℕ) 1
      = ⟨[0, 10, 1], [(10, 10), (0, 1), (1, 10)]⟩ := by
    norm_num [rrtStarToySetup, RRTStar.stepWithRadius, RRTStar.chooseParent, RRTStar.rewire,
      RRTStar.near, RRTStar.nearest, RRTStar.Graph.cost, RRTStar.Graph.costUpTo,
      RRTStar.Graph.parent, RRTStar.Graph.addVertex, RRTStar.Graph.addEdge,
      RRTStar.Graph.eraseEdge, RRTStar.Graph.replaceParent, List.argmin_cons, Nat.dist_eq]
  simp [RRTStar.runWithRadius, h1, h2, h3]
