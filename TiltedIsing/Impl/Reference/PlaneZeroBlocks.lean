-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSum
public import TiltedIsing.Impl.Reference.PlaneRowsZero
import Mathlib.Tactic

/-! # Plane blocks with a vanishing coefficient

Step (b4-leaf), flavour charge conservation. A block whose coefficient measure vanishes
has the zero plane leaf, hence contributes the zero lattice term `datumTerm` and the zero plane term
`planeTerm`. This is the reason the flavour neutrality invariant is stated as `neutral or zero`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem planeLatticeLeaf_zero (D : AdaptedInfraredCutoffData) {r : ℕ} {f : Fin (r + 1) → ℕ}
    {v : Fin (r + 1)} (dirs : Fin (f v) → List (Fin 2)) (β : Fin (f v) → Fin 4)
    (ℓ : Fin (f v) → ℝ × ℝ) :
    planeLatticeLeaf D (0 : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) dirs β ℓ = 0 := by
  unfold planeLatticeLeaf planeLeafSymbolTerm planeLeafReadout
  simp

theorem planeColourLeaf_zero (D : AdaptedInfraredCutoffData) {r : ℕ} {f : Fin (r + 1) → ℕ}
    {v : Fin (r + 1)} (col : Fin (f v) → Bool × Bool) (dirs : Fin (f v) → List (Fin 2))
    (β : Fin (f v) → Fin 4) (ℓ : Fin (f v) → ℝ × ℝ) :
    planeColourLeaf D col (0 : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) dirs β ℓ = 0 := by
  unfold planeColourLeaf
  split_ifs
  · exact planeLatticeLeaf_zero D dirs β ℓ
  · rfl

theorem blockPermLeaf_zero (D : AdaptedInfraredCutoffData) {n : ℕ} (col : Fin n → Bool × Bool)
    (dirs : Fin n → List (Fin 2)) (N : ℕ) (π : Equiv.Perm (Fin N)) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) :
    blockPermLeaf D col (0 : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) dirs N π β p = 0 := by
  unfold blockPermLeaf
  split_ifs
  · rw [planeColourLeaf_zero, mul_zero]
  · rfl

theorem planeOutputTerm_zero (D : AdaptedInfraredCutoffData) {N : ℕ} (col : Fin N → Bool × Bool)
    (dirs : Fin N → List (Fin 2)) (α : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) :
    planeOutputTerm D col (0 : VectorMeasure ((Fin N ⊕ Fin 0) → ℝ × ℝ) ℂ) dirs α u = 0 := by
  unfold planeOutputTerm
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [planeColourLeaf_zero, mul_zero]

/-- The lattice term of a datum vanishes if one of the plane blocks has the zero coefficient. -/
theorem datumTerm_eq_zero_of_exists_zero (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r : ℕ} (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (Dd : JetKernelOneStepColorDatum (r + 1))
    (πin : ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))) (v₀ : Fin (r + 1)) (hv : Ub v₀ = 0) :
    datumTerm D z j cc colb Ub dirb α u Dd πin = 0 := by
  unfold datumTerm
  split_ifs with hext
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _
      (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)))
    exact latticeRoutedSumT_eq_zero_of_mask D z j (datum_external_pos Dd) Dd.family _ _ Dd.degree
      Dd.length
      (fun v β' p' => blockPermLeaf D (colb v) (Ub v) (dirb v) (Dd.degree v + 2) (πin v) β' p')
      (latticeDatumMask Dd) v₀ (fun β ℓ _ => by rw [hv]; exact blockPermLeaf_zero ..)
  · rfl

/-- The plane term of a retained subset vanishes if one of the plane blocks has the zero
coefficient. -/
theorem planeTerm_eq_zero_of_exists_zero (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ}
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (v₀ : Fin (r + 1)) (hv : Ub v₀ = 0) :
    planeTerm D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTerm
  split_ifs with hdeg
  · rw [planeHistoryRowSum_eq_zero_of_exists_zero D g j K.occurrences K.pick root _ _ _ _ _ Ub
      factor v₀ hv, planeOutputTerm_zero]
    simp
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1
