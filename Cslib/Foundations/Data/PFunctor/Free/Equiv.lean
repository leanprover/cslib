/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Cslib.Foundations.Control.Monad.Free.Fold
public import Cslib.Foundations.Data.PFunctor.Free.Fold

/-!
# The free monad on a type constructor

Given a type constructor `F : Type u → Type v`, we can first form the free functor on `F`,
which is polynomial, and then take its free monad. The resulting monad is isomorphic to
`Cslib.FreeM F` via `Cslib.FreeM.equivPFunctorFreeM`. This isomorphism preserves lifted
operations, folds and monadic interpretations.

The polynomial `P := Cslib.FreePFunctor F` has shapes `Σ ι : Type u, F ι` and
directions `ι` at each shape `⟨ι, op⟩`. It is free in the following sense. For any lawful
functor `G`, every family of maps `F ι → G ι` extends uniquely along `op ↦ ⟨⟨ι, op⟩, id⟩`
to a natural transformation from `P.Obj` to `G`
(`Cslib.FreePFunctor.existsUnique_extension`).
-/

@[expose] public section

universe u v w w' z

namespace Cslib

/-- The polynomial whose shapes are operations and whose directions are their responses. -/
abbrev FreePFunctor (F : Type u → Type v) : PFunctor.{max (u + 1) v, u} where
  A := Σ ι : Type u, F ι
  B := fun a => a.1

namespace FreePFunctor

variable {F : Type u → Type v} {G : Type u → Type w} [Functor G] [LawfulFunctor G]

/-- The canonical map from the generating family into its free functor. -/
def lift {α : Type u} (op : F α) : (FreePFunctor F).Obj α := ⟨⟨α, op⟩, id⟩

/-- A family of maps out of `F` extends uniquely to a natural transformation. -/
def homEquiv :
    ({ι : Type u} → F ι → G ι) ≃
      {e : {α : Type u} → (FreePFunctor F).Obj α → G α //
        IsFunctorHom (FreePFunctor F).Obj G e} where
  toFun h := ⟨fun x => x.2 <$> h x.1.2, IsFunctorHom.mk' fun f x =>
    LawfulFunctor.comp_map x.2 f (h x.1.2)⟩
  invFun e := fun op => e.val (lift op)
  left_inv h := by
    funext ι op
    exact LawfulFunctor.id_map (h op)
  right_inv e := by
    apply Subtype.ext
    funext α x
    exact (e.property.map_map x.2 (lift x.1.2)).symm

/-- Every map from the generators to a lawful functor extends uniquely to a functor morphism. -/
theorem existsUnique_extension (h : {α : Type u} → F α → G α) :
    ∃! e : {α : Type u} → (FreePFunctor F).Obj α → G α,
      IsFunctorHom (FreePFunctor F).Obj G e ∧ ∀ {α : Type u} (op : F α), e (lift op) = h op := by
  refine ⟨(homEquiv h).val, ⟨(homEquiv h).property, fun op => LawfulFunctor.id_map (h op)⟩, ?_⟩
  rintro e ⟨he, hι⟩
  funext α x
  exact (he.map_map x.2 (lift x.1.2)).trans (congrArg (x.2 <$> ·) (hι x.1.2))

end FreePFunctor

namespace FreeM

variable {F : Type u → Type v} {ι : Type u} {α : Type w} {β : Type w'}

/-- Package the response type and operation at each node into a polynomial shape. -/
def equivPFunctorFreeM : FreeM F α ≃ (FreePFunctor F).FreeM α where
  toFun := foldFreeM pure fun op =>
    PFunctor.FreeM.liftBind (P := FreePFunctor F) ⟨_, op⟩
  invFun := PFunctor.FreeM.foldFreeM pure fun a => FreeM.liftBind a.2
  left_inv x := by
    induction x with
    | pure => rfl
    | lift_bind op k ih => exact congrArg (FreeM.liftBind op) (funext ih)
  right_inv x := by
    induction x with
    | pure => rfl
    | lift_bind a k ih =>
      exact congrArg (PFunctor.FreeM.liftBind (P := FreePFunctor F) a) (funext ih)

@[simp]
theorem equivPFunctorFreeM_pure (a : α) :
    equivPFunctorFreeM (pure a : FreeM F α) = pure a := rfl

@[simp]
theorem equivPFunctorFreeM_lift (op : F ι) :
    equivPFunctorFreeM (lift op) = PFunctor.FreeM.lift (P := FreePFunctor F) ⟨ι, op⟩ := rfl

@[simp]
theorem equivPFunctorFreeM_bind (x : FreeM F α) (k : α → FreeM F β) :
    equivPFunctorFreeM (x.bind k) =
      (equivPFunctorFreeM x).bind (fun a => equivPFunctorFreeM (k a)) := by
  induction x with
  | pure => rfl
  | lift_bind op cont ih =>
    exact congrArg (PFunctor.FreeM.liftBind (P := FreePFunctor F) ⟨_, op⟩) (funext ih)

@[simp]
theorem equivPFunctorFreeM_map (f : α → β) (x : FreeM F α) :
    equivPFunctorFreeM (x.map f) = (equivPFunctorFreeM x).map f := by
  rw [← FreeM.bind_pure_comp, ← PFunctor.FreeM.bind_pure_comp, equivPFunctorFreeM_bind]
  rfl

theorem isMonadHom_equivPFunctorFreeM :
    IsMonadHom (FreeM.{u, v, w} F) (FreePFunctor F).FreeM equivPFunctorFreeM :=
  IsMonadHom.mk' equivPFunctorFreeM_pure equivPFunctorFreeM_bind

theorem isMonadHom_equivPFunctorFreeM_symm :
    IsMonadHom (FreePFunctor F).FreeM (FreeM.{u, v, w} F) equivPFunctorFreeM.symm := by
  refine IsMonadHom.mk' (fun _ => rfl) ?_
  intro α β x k
  apply equivPFunctorFreeM.injective
  simp only [Equiv.apply_symm_apply, isMonadHom_equivPFunctorFreeM.map_bind]

/-- The equivalence preserves folds into arbitrary algebras. -/
theorem foldFreeM_equivPFunctorFreeM (onValue : α → β)
    (onEffect : {ι : Type u} → F ι → (ι → β) → β) (x : FreeM F α) :
    PFunctor.FreeM.foldFreeM onValue (fun (a : (FreePFunctor F).A) k => onEffect a.2 k)
        (equivPFunctorFreeM x) =
      foldFreeM onValue onEffect x := by
  induction x with
  | pure => rfl
  | lift_bind op k ih => exact congrArg (onEffect op) (funext ih)

/-- Monadic interpretation is unchanged by packaging the response type with the operation. -/
theorem liftM_equivPFunctorFreeM {m : Type u → Type z} [Monad m] {δ : Type u}
    (h : {ι : Type u} → F ι → m ι) (x : FreeM F δ) :
    (equivPFunctorFreeM x).liftM (fun (a : (FreePFunctor F).A) => h a.2) = x.liftM h := by
  rw [PFunctor.FreeM.liftM_eq_foldFreeM, liftM_eq_foldFreeM]
  exact foldFreeM_equivPFunctorFreeM pure (fun op k => h op >>= k) x

end FreeM

end Cslib
