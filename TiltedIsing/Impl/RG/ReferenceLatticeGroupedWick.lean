-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrierWickExpansion
public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWick
import Mathlib.Tactic

/-! # Grouped Wick weights on a general carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The connected Wick weight grouped by free-current cycles on an arbitrary carrier. -/
@[expose] noncomputable def referenceLatticeCarrierGroupedWickWeight
    (D : ReferenceLatticeCarrierDatum) {V : Type*} [Fintype V] [LinearOrder V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) : ℂ :=
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
  let M (i : Fin q) := referenceLatticeCarrierDensityMatrix D
    (χ (e.symm i).1 (e.symm i).2) (p (e.symm i).1 (e.symm i).2)
  let G i := D.volume * D.multiplier (referenceLatticeCarrierDecode D i).1
    (referenceLatticeCarrierDecode D i).2
  (referenceDensityPairedOccurrenceFamily owner).wickSign *
    ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
      if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        ∏ j : Quotient S, referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk S i = j} => M i.val) G
      else 0

/-- Uniform cycle bounds imply a uniform bound for each fixed grouped Wick weight. -/
theorem referenceLatticeCarrierGroupedWickWeight_uniformBound_of_cycleBounds
    {T V : Type*} [Fintype V] [LinearOrder V]
    (D : T → ReferenceLatticeCarrierDatum) (degree : V → ℕ)
    (hcycle : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T) (χ : A → Bool) (p : A → ℤ × ℤ),
        ‖referenceDensityGroupedCycleWeight
          (fun i => referenceLatticeCarrierDensityMatrix (D t) (χ i) (p i))
          (fun k => (D t).volume * (D t).multiplier
            (referenceLatticeCarrierDecode (D t) k).1
            (referenceLatticeCarrierDecode (D t) k).2)‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T) (χ : (v : V) → Fin (degree v) → Bool)
      (p : (v : V) → Fin (degree v) → ℤ × ℤ),
      ‖referenceLatticeCarrierGroupedWickWeight (D t) degree χ p‖ ≤ C := by
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
  let I := (Finset.univ : Finset (Equiv.Perm (Fin q))).image P
  let B (S : Setoid (Fin q)) (j : Quotient S) := {i : Fin q // Quotient.mk S i = j}
  have hB (S : Setoid (Fin q)) (j : Quotient S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T) (χ : B S j → Bool) (p : B S j → ℤ × ℤ),
        ‖referenceDensityGroupedCycleWeight
          (fun i => referenceLatticeCarrierDensityMatrix (D t) (χ i) (p i))
          (fun k => (D t).volume * (D t).multiplier
            (referenceLatticeCarrierDecode (D t) k).1
            (referenceLatticeCarrierDecode (D t) k).2)‖ ≤ C := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep j
    letI : Nonempty (B S j) := ⟨⟨i, hi⟩⟩
    exact hcycle (B S j)
  choose C hC using hB
  have hnonneg (S : Setoid (Fin q)) : 0 ≤ ∏ j, C S j :=
    Finset.prod_nonneg fun j _ => (hC S j).1
  let s := (referenceDensityPairedOccurrenceFamily owner).wickSign
  refine ⟨‖s‖ * ∑ S ∈ I, ∏ j, C S j,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun S _ => hnonneg S), ?_⟩
  intro t χ p
  unfold referenceLatticeCarrierGroupedWickWeight
  dsimp only
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ =>
      (hC S j).2 t (fun i => χ (e.symm i.val).1 (e.symm i.val).2)
        (fun i => p (e.symm i.val).1 (e.symm i.val).2))
  · rw [norm_zero]
    exact hnonneg S

end TiltedIsing.Impl.RG
