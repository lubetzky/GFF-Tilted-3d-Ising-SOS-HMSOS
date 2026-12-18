-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep

/-! # Signed spatial complements of tagged planar correction histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer
open scoped Classical

/-- The restriction of a tagged colour contraction to a finite section
subtracts exactly the signed histories with at least one occurrence
outside the section. This uses the same exterior permutation on both
sides and applies at every connected order, including unary corrections. -/
theorem physicalT3_nativeUVPlanarTaggedColor_eq_sub_sectionComplement_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : ℕ → Raw) (k : ℕ)
    (V : Finset Pt) (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let assignments := Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ j, (z j).val = k)
    let J := Equiv.Perm (Fin d.external) × ((Fin (d.pairs + d.pairs) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    let input (z : Fin (r+1) → Fin (k+1)) :=
      sourceRGRawMaskedInput d.family d.mask (fun j => U (z j).val)
    let row (z : Fin (r+1) → Fin (k+1)) (i : J) :=
      correctionAlternatingHistoryRow d.family g.value (input z) a x i
    let inside : Set J := {i | ∀ j, (jetKernelOneStepOccurrences i.2.1
      (a ∘ i.1) (x ∘ i.1) j).2 ∈ V}
    (∀ z ∈ assignments, ∀ σ : Equiv.Perm (Fin d.external),
      Summable (fun i => ‖correctionRetainedHistoryRow d.family g.value
        (input z) (a ∘ σ) (x ∘ σ) i‖)) →
    physicalT3NativeUVPlanarTaggedColor g d
        (fun j => vacuumPlanarSpatialRestrict V (fun _ => U j) []) k d.external a x =
      physicalT3NativeUVPlanarTaggedColor g d U k d.external a x -
        ∑ z ∈ assignments, ∑' i : {i : J // i ∉ inside}, row z i.val := by
  intro assignments J input row inside h
  let restrict (z : Fin (r+1) → Fin (k+1)) (j : Fin (r+1))
      (α : Fin (d.family.words j).length → JetLeg) (y : Fin (d.family.words j).length → Pt) :=
    if ∀ i, y i ∈ V then input z j α y else 0
  have hInput (z : Fin (r+1) → Fin (k+1)) :
      sourceRGRawMaskedInput d.family d.mask
          (fun j => vacuumPlanarSpatialRestrict V (fun _ => U (z j).val) []) = restrict z := by
    funext j α y
    by_cases hm : d.mask j α <;> by_cases hv : ∀ i, y i ∈ V <;>
      simp [restrict, input, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hm, hv]
  have hEven (j : Fin (r+1)) : Even (d.family.words j).length :=
    (d.length j).symm ▸ d.even j
  have hColour (K : Fin (r+1) → Raw) :
      sourceRGRawColorContraction g (r+1) d K d.external a x =
        jetKernelOneStepAlternatingContraction d.family g.value
          (sourceRGRawMaskedInput d.family d.mask K) a x := by
    let F := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (sourceRGRawMaskedInput d.family d.mask K)
    change sourceRGRawSector F d.external a x = F a x
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  change (∑ z ∈ assignments, sourceRGRawColorContraction g (r+1) d
      (fun j => vacuumPlanarSpatialRestrict V (fun _ => U (z j).val) []) d.external a x) =
    (∑ z ∈ assignments, sourceRGRawColorContraction g (r+1) d
      (fun j => U (z j).val) d.external a x) -
      ∑ z ∈ assignments, ∑' i : {i : J // i ∉ inside}, row z i.val
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hRet (σ : Equiv.Perm (Fin d.external))
      (i : (Fin (d.pairs + d.pairs) → JetLeg × Pt) ×
        JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
      correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
          d.family g.value (restrict z) (a ∘ σ) (x ∘ σ) i =
        if ∀ j, (jetKernelOneStepOccurrences i.1 (a ∘ σ) (x ∘ σ) j).2 ∈ V then
          correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
            d.family g.value (input z) (a ∘ σ) (x ∘ σ) i else 0 :=
    vacuumPlanarSpatial_correctionHistory_restrict (q := d.pairs) (n := d.external)
      d.family g.value (input z) V (a ∘ σ) (x ∘ σ) i
  have hRes (σ : Equiv.Perm (Fin d.external)) :
      Summable (fun i => ‖correctionRetainedHistoryRow d.family g.value
        (restrict z) (a ∘ σ) (x ∘ σ) i‖) := by
    refine (h z hz σ).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    let v := correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
      d.family g.value (input z) (a ∘ σ) (x ∘ σ) i
    calc
      _ = ‖if ∀ j, (jetKernelOneStepOccurrences i.1 (a ∘ σ) (x ∘ σ) j).2 ∈ V then
          v else 0‖ := congrArg norm (hRet σ i)
      _ ≤ ‖v‖ := by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
  have hRow (i : J) : correctionAlternatingHistoryRow d.family g.value (restrict z) a x i =
      inside.indicator (row z) i := by
    let c := ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign i.1 : ℂ))
    let value := correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
      d.family g.value (input z) (a ∘ i.1) (x ∘ i.1) i.2
    calc
      _ = c * (if i ∈ inside then value else 0) := congrArg (c * ·) (hRet i.1 i.2)
      _ = _ := by
        by_cases hi : i ∈ inside
        · simpa only [Set.indicator_of_mem hi, ite_eq_left hi] using
            (show c * value = row z i from rfl)
        · rw [Set.indicator_of_notMem hi, ite_eq_right hi, mul_zero]
  have hAbs : Summable (fun i : J => ‖row z i‖) := by
    apply (summable_prod_of_nonneg (fun i : J => norm_nonneg (row z i))).mpr
    refine ⟨fun σ => ?_, Summable.of_finite⟩
    let c := ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ))
    refine ((h z hz σ).mul_left ‖c‖).congr (fun i => ?_)
    let v := correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
      d.family g.value (input z) (a ∘ σ) (x ∘ σ) i
    change ‖c‖ * ‖v‖ = ‖c * v‖
    exact (norm_mul c v).symm
  rw [hColour, hInput, hColour, ← (correctionAlternatingHistoryRows_hasSum_of_summable
    d.family hEven g.value (restrict z) a x hRes).tsum_eq,
    ← (correctionAlternatingHistoryRows_hasSum_of_summable
      d.family hEven g.value (input z) a x (h z hz)).tsum_eq]
  change (∑' i : J, correctionAlternatingHistoryRow d.family g.value (restrict z) a x i) =
    (∑' i : J, row z i) - ∑' i : {i : J // i ∉ inside}, row z i.val
  simp_rw [hRow]
  rw [← tsum_subtype, ← hAbs.of_norm.tsum_subtype_add_tsum_subtype_compl inside]
  exact (add_sub_cancel_right _ _).symm

/-- The positive finite correction logarithm is the exterior readout of
the tagged colour coefficients on the same section. The primitive
assignment sum belongs to the coefficient of each original exterior word. -/
theorem physicalT3_nativeUVPlanarPrimitiveLog_eq_taggedSection
    {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (K : ℕ → Raw) (r k : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let v := emit ∘ vacuumPlanarSpatial_jetGenerator ix
    let P := PowerSeries.mk (fun j => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K j))
    let F := PowerSeries.mk (fun n => PowerSeries.mk (fun j =>
      ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C LinearMap.id emit (coeff j (P^n))))
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    vacuumPlanarSpatial_positivePart d (coeff k (firstSourceOrdinaryLogCoefficient F (r+1))) =
      (((r+1).factorial : ℂ)⁻¹) •
        ∑ i : VacuumPlanarSpatialBoundedColorIndex r cut,
          let a := vacuumPlanarSpatial_boundedColorDatum i
          (a.external.factorial : ℂ)⁻¹ •
            (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
              physicalT3NativeUVPlanarTaggedColor g a U k a.external α (Subtype.val ∘ x) •
              ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro C v P F U
  rw [physicalT3_nativeUVPlanarPrimitiveLog_eq_canonicalRows g V cut ix emit K r k]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [physicalT3NativeUVPlanarTaggedColor, U, v, Finset.sum_smul]

/-- The finite degree index sums precisely the original tagged colours
with every complete child degree inside the bound. Equivalently, one
can sum over all colours after applying the degree cutoff to the children. -/
theorem physicalT3_nativeUVPlanarTaggedDegreeSum_eq_tsum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : ℕ → Raw) (r k cut n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let restrict (j m : ℕ) (α : Fin m → JetLeg) (y : Fin m → Pt) :=
      if m ≤ 2*cut then U j m α y else 0
    (∑ i : VacuumPlanarSpatialBoundedColorIndex r cut,
      physicalT3NativeUVPlanarTaggedColor g (vacuumPlanarSpatial_boundedColorDatum i) U k n a x) =
      ∑' d : JetKernelOneStepColorDatum (r+1),
        physicalT3NativeUVPlanarTaggedColor g d restrict k n a x := by
  classical
  intro restrict
  let J := VacuumPlanarSpatialBoundedColorIndex r cut
  let S := {d : JetKernelOneStepColorDatum (r+1) // ∀ i, d.degree i+2 ≤ 2*cut}
  let e := vacuumPlanarSpatial_boundedColorEquiv r cut
  let boundedFintype : Fintype S := Fintype.ofEquiv J e
  let row (d : JetKernelOneStepColorDatum (r+1)) :=
    physicalT3NativeUVPlanarTaggedColor g d restrict k n a x
  have hInside (d : S) : row d.val =
      physicalT3NativeUVPlanarTaggedColor g d.val U k n a x := by
    apply Finset.sum_congr rfl
    intro z _
    have hInput : sourceRGRawMaskedInput d.val.family d.val.mask (fun j => restrict (z j).val) =
        sourceRGRawMaskedInput d.val.family d.val.mask (fun j => U (z j).val) := by
      funext j α y
      have hj : (d.val.family.words j).length ≤ 2*cut := (d.val.length j).trans_le (d.property j)
      simp only [sourceRGRawMaskedInput, restrict, ite_eq_left hj]
    simp only [sourceRGRawColorContraction, hInput]
  have hSupport : Function.support row ⊆ {d | ∀ i, d.degree i+2 ≤ 2*cut} := by
    intro d hd
    change ∀ i, d.degree i+2 ≤ 2*cut
    by_contra! h
    obtain ⟨j, hj⟩ := h
    have hOutside (z : Fin (r+1) → Fin (k+1)) :
        sourceRGRawColorContraction g (r+1) d (fun i => restrict (z i).val) n a x = 0 := by
      have hSlot : ¬ (d.family.words j).length ≤ 2*cut := by
        rw [d.length]
        exact not_le.mpr hj
      rw [sourceRGRawColorContraction_eq_zero_of_slot g d _ j (fun α y => by simp [restrict, hSlot])]
      rfl
    exact hd (by simp only [row, physicalT3NativeUVPlanarTaggedColor, hOutside, Finset.sum_const_zero])
  calc
    _ = ∑ i : J, row (e i).val := Finset.sum_congr rfl fun i _ => (hInside (e i)).symm
    _ = ∑ d : S, row d.val := e.sum_comp (fun d => row d.val)
    _ = ∑' d : S, row d.val :=
      (@tsum_fintype ℂ S _ _ (SummationFilter.unconditional S) _ boundedFintype _).symm
    _ = _ := tsum_subtype_eq_of_support_subset hSupport

end TiltedIsing.Impl.RG.Packet3
