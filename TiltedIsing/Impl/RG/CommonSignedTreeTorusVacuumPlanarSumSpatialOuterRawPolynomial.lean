-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLabelledLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedAmbient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawDegrees
import Mathlib.Tactic

/-! # The zero-jet outer polynomial in the complete ordered input format -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_zeroJet_sum
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (n : ℕ) (hn : 2 ≤ n)
    (W : ConditionalRGOrderedKernelFamily) :
    (∑ y : Fin n → JetLeg × V, coefficientRgZeroJetRaw W n (fun j => (y j).1)
        (fun j => (y j).2.val) • ExteriorAlgebra.ιMulti ℂ n
          (fun j => vacuumPlanarSpatial_jetGenerator ix (y j))) =
    ∑ α : Fin n → Fin 4, ∑ x : Fin n → V, coefficientRgZeroJetRaw W n
      (fun i => (α i,JetMultiIndex.zero)) (fun i => (x i).val) •
      ExteriorAlgebra.ιMulti ℂ n (fun i => vacuumPlanarSpatial_jetGenerator ix ((α i,JetMultiIndex.zero),x i)) := by
  classical
  let Y := Fin n → JetLeg × V
  let S : Finset Y := Finset.univ.filter (fun y => ∀ j, (y j).1.2 = JetMultiIndex.zero)
  let term (y : Y) := coefficientRgZeroJetRaw W n (fun j => (y j).1) (fun j => (y j).2.val) •
    ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix (y j))
  let E : ((Fin n → Fin 4) × (Fin n → V)) ≃ S :=
    { toFun := fun x => ⟨fun i => ((x.1 i,JetMultiIndex.zero),x.2 i), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
      invFun := fun y => (fun i => (y.val i).1.1,fun i => (y.val i).2)
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (funext fun i => Prod.ext
        (Prod.ext rfl ((Finset.mem_filter.mp y.property).2 i).symm) rfl) }
  change (∑ y, term y) = _
  calc
    _ = ∑ y ∈ S, term y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y _ hy
      have h : ¬ ∀ j, (y j).1.2 = JetMultiIndex.zero :=
        fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp only [term, coefficientRgZeroJetRaw, hn, true_and, ite_eq_right h, zero_smul]
    _ = ∑ y : S, term y.val := (Finset.sum_coe_sort S term).symm
    _ = ∑ x, term (E x).val := (E.sum_comp (fun y => term y.val)).symm
    _ = _ := Fintype.sum_prod_type (fun x => term (E x).val)

private theorem vacuumPlanarSpatial_zeroJet_raw_eq_zero_of_degrees
    [LinearOrder FieldOccurrence] (V : Finset Pt) (p : Fin 2 → ℝ × ℝ)
    (K : Finset FieldOccurrence → ℂ) (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → V)
    (hK : ∀ S : Finset FieldOccurrence, ¬ Even S.card → K S = 0)
    (hn : Fintype.card (Fin 2 × V) < n ∨ ¬ Even n) :
    coefficientRgTorusFirstStepOrderedBulkKernel K p n α (fun i => (x i).val) = 0 := by
  classical
  let u (i : Fin n) : Fin 2 × V := (⟨(α i).val % 2, Nat.mod_lt _ (by decide)⟩,x i)
  let S := vacuumPlanarSpatial_originalOccurrence V ∘ u
  have hS : initialEndpoint_originalTuple α (fun i => -(x i).val) = S := by
    funext j
    exact Prod.ext (Fin.ext rfl) rfl
  unfold coefficientRgTorusFirstStepOrderedBulkKernel
  rw [hS]
  by_cases hi : Function.Injective S
  · have hCard : n ≤ Fintype.card (Fin 2 × V) := by
      have hu : Function.Injective u := fun i j h => hi (congrArg (vacuumPlanarSpatial_originalOccurrence V) h)
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u hu
    have hn' : ¬ Even n := hn.resolve_left (Nat.not_lt_of_ge hCard)
    have hcount : (Finset.univ.image S).card = n := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    let T := @Finset.image _ _ (fun a b : FieldOccurrence => LinearOrder.toDecidableEq a b) S Finset.univ
    have hT : T = Finset.univ.image S := by
      ext t
      simp only [T, Finset.mem_image]
    have hzero := hK T (by rw [hT,hcount]; exact hn')
    unfold initialEndpoint_orderedSupport
    change initialEndpoint_orderingSign S * K T * infraredFermiPhase p α (fun i => (x i).val) = 0
    rw [hzero, mul_zero, zero_mul]
  · rw [initialEndpoint_orderedSupport_repeated K S hi, zero_mul]

/-- The signed zero-jet table of the outer dictionary gives the same
ordered finite polynomial used by the correction. Extra complete degrees
vanish by the original occurrence support and odd degrees by parity. -/
theorem vacuumPlanarSpatial_zeroJetPolynomial_eq_rawPolynomial
    [LinearOrder FieldOccurrence] {m : ℕ} (V : Finset Pt) (p : Fin 2 → ℝ × ℝ)
    (ix : Fin m ≃ JetLeg × V) (cut : ℕ) (K : Finset FieldOccurrence → ℂ)
    (hcut : Fintype.card (Fin 2 × V) ≤ cut)
    (hK : ∀ S : Finset FieldOccurrence, ¬ Even S.card → K S = 0) :
    vacuumPlanarSpatial_zeroJetPolynomial V p (vacuumPlanarSpatial_jetGenerator ix) K =
      vacuumPlanarSpatial_rawPolynomial V cut ix
        (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)) := by
  classical
  let W := coefficientRgTorusFirstStepOrderedBulkKernel K p
  let term (n : ℕ) := if 2 ≤ n then
    (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin 4, ∑ x : Fin n → V,
      coefficientRgZeroJetRaw W n (fun j => (α j,JetMultiIndex.zero)) (fun j => (x j).val) •
        ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix ((α j,JetMultiIndex.zero),x j))
    else 0
  have hz {n : ℕ} (hn : Fintype.card (Fin 2 × V) < n ∨ ¬ Even n) : term n = 0 := by
    simp only [term, coefficientRgZeroJetRaw,
      vacuumPlanarSpatial_zeroJet_raw_eq_zero_of_degrees V p K n _ _ hK hn, W,
      ite_self, zero_smul, Finset.sum_const_zero, smul_zero]
  change (∑ n ∈ Finset.range (Fintype.card (Fin 2 × V)+1), term n) = _
  calc
    _ = ∑ n ∈ Finset.range (cut+1), term n := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcut))
      intro n _ hn
      exact hz (.inl (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn))
    _ = _ := by
      rw [vacuumPlanarSpatial_rawPolynomial_eq_degreeSum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : 2 ≤ n
      · by_cases he : Even n
        · simp only [term, hn, he, true_and, ite_true]
          exact congrArg ((n.factorial : ℂ)⁻¹ • ·) (vacuumPlanarSpatial_zeroJet_sum V ix n hn W).symm
        · rw [hz (.inr he), ite_eq_right (fun h => he h.2)]
      · simp only [term, hn, false_and, ite_false]

end TiltedIsing.Impl.RG.Packet3

