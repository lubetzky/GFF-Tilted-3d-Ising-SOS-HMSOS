-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedPositiveOrders
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Rooted tests on the two marked columns at a receiving depth -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

universe u

private theorem rootedPositiveTest_eq_of_tupleWords
    {I J : Fin 2 → Type*} (L : NativePositionWordLabels I) (L' : NativePositionWordLabels J)
    (V : NativePositionWords L) (V' : NativePositionWords L')
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    {M : Type*} [AddCommMonoid M] (test : ℂ → M)
    (u : I 1 × (Fin r → I 0)) (u' : J 1 × (Fin r → J 0)) :
    let p := nativePositionRootedTupleEquiv (I := I) 1 r u
    let q := nativePositionRootedTupleEquiv (I := J) 1 r u'
    (∀ k, L.degree _ (p k) = L'.degree _ (q k)) →
    (∀ k, HEq (L.colors _ (p k)) (L'.colors _ (q k))) →
    (∀ k, HEq (L.directions _ (p k)) (L'.directions _ (q k))) →
    (∀ k, HEq (V _ (p k)) (V' _ (q k))) →
    routeBRootedPositiveTest L V D g w j r a test u =
      routeBRootedPositiveTest L' V' D g w j r a test u' := by
  classical
  intro p q hDegree hColors hDirs hWords
  let src := fun k : Fin (r+1) => (nativePositionTupleSector 1 k).val
  let F (d : Fin (r+1) → ℕ) (col : ∀ k, Fin (d k) → Bool × Bool)
      (dirs : ∀ k, Fin (d k) → List (Fin 2))
      (U : ∀ k, VectorMeasure ((Fin (d k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
    letI instRetainedSubset : Fintype (NativePositionRetainedSubset d col) :=
      nativePositionRetainedSubsetFintype
    ∑ K : {K : NativePositionRetainedSubset d col // 0 < K.pairs},
      test (routeBPlaneOutgoingProbe D g w (j+1) a K.val.colors (K.val.directions dirs)
        (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          (nativePositionTupleSource (m := 1) (r := r)) U
          (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1))
  have h (d e : Fin (r+1) → ℕ) (hd : d = e)
      (col : ∀ k, Fin (d k) → Bool × Bool) (col' : ∀ k, Fin (e k) → Bool × Bool)
      (dirs : ∀ k, Fin (d k) → List (Fin 2)) (dirs' : ∀ k, Fin (e k) → List (Fin 2))
      (U : ∀ k, VectorMeasure ((Fin (d k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (U' : ∀ k, VectorMeasure ((Fin (e k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (hc : ∀ k, HEq (col k) (col' k)) (hs : ∀ k, HEq (dirs k) (dirs' k))
      (hu : ∀ k, HEq (U k) (U' k)) : F d col dirs U = F e col' dirs' U' := by
    subst e
    rw [show col' = col from funext fun k => (eq_of_heq (hc k)).symm,
      show dirs' = dirs from funext fun k => (eq_of_heq (hs k)).symm,
      show U' = U from funext fun k => (eq_of_heq (hu k)).symm]
  exact h _ _ (funext hDegree) _ _ _ _ _ _ hColors hDirs hWords

/-- The two native columns may have different marked indices at
positive depth. On a rooted tuple the ordinary words are supplied
by the same track, and the marked root uses exactly its chosen column. -/
theorem routeBRootedPositiveTest_join_nativeColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K)
    (V₀ : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V₁ : NativePositionWords L) (V₂ : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    {M : Type*} [AddCommMonoid M] (test : ℂ → M) (l : J 1 ⊕ K 1) (o : Fin r → I 0) :
    routeBRootedPositiveTest (nativeColumnLabels O (nativePositionSumWordLabels L R))
        (nativeColumnWords O (nativePositionSumWordLabels L R) V₀
          (nativePositionSumWords V₁ V₂ 1)) D g w j r a test (l,o) =
      l.elim (fun t => routeBRootedPositiveTest (nativeColumnLabels O L)
        (nativeColumnWords O L V₀ (V₁ 1)) D g w j r a test (t,o))
        (fun t => routeBRootedPositiveTest (nativeColumnLabels O R)
          (nativeColumnWords O R V₀ (V₂ 1)) D g w j r a test (t,o)) := by
  cases l with
  | inl l =>
      change _ = routeBRootedPositiveTest (nativeColumnLabels O L)
        (nativeColumnWords O L V₀ (V₁ 1)) D g w j r a test (l,o)
      apply rootedPositiveTest_eq_of_tupleWords <;>
        intro k <;> cases k using Fin.cases <;> rfl
  | inr l =>
      change _ = routeBRootedPositiveTest (nativeColumnLabels O R)
        (nativeColumnWords O R V₀ (V₂ 1)) D g w j r a test (l,o)
      apply rootedPositiveTest_eq_of_tupleWords <;>
        intro k <;> cases k using Fin.cases <;> rfl

private theorem hasSum_sum_prod_elim {A B P M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (left : A × P → M) (right : B × P → M) {x y : M}
    (hLeft : HasSum left x) (hRight : HasSum right y) :
    HasSum (fun z : (A ⊕ B) × P =>
      z.1.elim (fun t => left (t,z.2)) (fun t => right (t,z.2))) (x+y) := by
  let E := Equiv.sumProdDistrib A B P
  let F : (A × P ⊕ B × P) → M := Sum.elim left right
  have hf : HasSum F (x+y) := HasSum.sum (f := F) hLeft hRight
  have hTransport : HasSum (F ∘ E) (x+y) := E.hasSum_iff.mpr hf
  refine hTransport.congr_fun ?_
  rintro ⟨a | b, p⟩
  · rfl
  · rfl

/-- Reassemble either the signed rooted probe or its absolute mass on
the common ordinary tail, with the weights of the two columns retained. -/
theorem routeBRootedPositiveTest_hasSum_join_nativeColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K)
    (V₀ : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V₁ : NativePositionWords L) (V₂ : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (left right : ℂ → M) (x y : M)
    (hLeft : HasSum (fun t => routeBRootedPositiveTest (nativeColumnLabels O L)
      (nativeColumnWords O L V₀ (V₁ 1)) D g w j r a left t) x)
    (hRight : HasSum (fun t => routeBRootedPositiveTest (nativeColumnLabels O R)
      (nativeColumnWords O R V₀ (V₂ 1)) D g w j r a right t) y) :
    HasSum (fun t : (J 1 ⊕ K 1) × (Fin r → I 0) =>
      routeBRootedPositiveTest (nativeColumnLabels O (nativePositionSumWordLabels L R))
        (nativeColumnWords O (nativePositionSumWordLabels L R) V₀
          (nativePositionSumWords V₁ V₂ 1)) D g w j r a
        (t.1.elim (fun _ => left) (fun _ => right)) t) (x+y) := by
  refine (hasSum_sum_prod_elim _ _ hLeft hRight).congr_fun ?_
  rintro ⟨l | l,o⟩
  · exact routeBRootedPositiveTest_join_nativeColumns O L R V₀ V₁ V₂
      D g w j r a left (.inl l) o
  · exact routeBRootedPositiveTest_join_nativeColumns O L R V₀ V₁ V₂
      D g w j r a right (.inr l) o

end TiltedIsing.Impl.Reference.Packet7R1
