-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSectionDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionUnaryOrder

/-! # Complete native plane sections through a finite correction order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- All canonical data at this arity with child degrees at most `2 * cut`. -/
noncomputable def uvPlaneSectionColors (r cut : ℕ) :
    Finset (JetKernelOneStepColorDatum (r + 1)) :=
  let Q := {d : JetKernelOneStepColorDatum (r + 1) // ∀ i, d.degree i + 2 ≤ 2 * cut}
  letI : Fintype Q := Fintype.ofEquiv _ (vacuumPlanarSpatial_boundedColorEquiv r cut)
  Finset.univ.map (⟨Subtype.val, Subtype.val_injective⟩ : Q ↪ _)

private theorem mem_uvPlaneSectionColors {r cut : ℕ} {d : JetKernelOneStepColorDatum (r + 1)} :
    d ∈ uvPlaneSectionColors r cut ↔ ∀ i, d.degree i + 2 ≤ 2 * cut := by
  unfold uvPlaneSectionColors
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun h => ⟨⟨d, h⟩, rfl⟩⟩

/-- All proper unary self data with their child degree at most `2 * cut`. -/
noncomputable def uvPlaneSectionSelf (cut : ℕ) :
    Finset JetKernelOneStepCanonicalSelfIndex := by
  let P := {d : JetKernelOneStepCanonicalSelfIndex // ∀ i, d.datum.degree i + 2 ≤ 2 * cut}
  let Q := {d : JetKernelOneStepColorDatum 1 // ∀ i, d.degree i + 2 ≤ 2 * cut}
  letI : Fintype Q := Fintype.ofEquiv _ (vacuumPlanarSpatial_boundedColorEquiv 0 cut)
  let toColor : P → Q := fun d => ⟨d.val.datum, d.property⟩
  have h : Function.Injective toColor := by
    intro a b hab
    apply Subtype.ext
    apply witnessGridCanonicalSelfEquiv.injective
    apply Subtype.ext
    simpa only [witnessGridCanonicalSelfEquiv_apply] using
      (congrArg (Subtype.val : Q → JetKernelOneStepColorDatum 1) hab)
  letI : Fintype P := Fintype.ofInjective toColor h
  exact Finset.univ.map (⟨Subtype.val, Subtype.val_injective⟩ : P ↪ _)

private theorem mem_uvPlaneSectionSelf {cut : ℕ} {d : JetKernelOneStepCanonicalSelfIndex} :
    d ∈ uvPlaneSectionSelf cut ↔ ∀ i, d.datum.degree i + 2 ≤ 2 * cut := by
  unfold uvPlaneSectionSelf
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun h => ⟨⟨d, h⟩, rfl⟩⟩

/-- The original carry and proper self data, followed by all branching data
through correction order `R + 1`, with the full internal spatial section.
The field readout never queries the scalar window. -/
@[expose] noncomputable def uvPlaneCorrectionSection (V : Finset Pt) (cut R : ℕ) :
    PhysicalT3PlaneShellCutoff where
  self := uvPlaneSectionSelf cut
  branch := (Finset.range R).sigma (fun r => uvPlaneSectionColors (r + 1) cut)
  scalar := ∅
  internal := uvPlaneSectionInternal V

private theorem allocate_nil_raw {r : ℕ} (U : SourceWord → Raw) (row : (Fin r → Raw) → ℂ) :
    allocate [] U row = row (fun _ => U []) := by
  simp [allocate, subword]

private theorem correctionOrderRaw_nil_eq_bounded
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : SourceWord → Raw)
    (cut r n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hK : ∀ n (b : Fin n → JetLeg) (y : Fin n → Pt), 2 * cut < n → K [] n b y = 0) :
    vacuumPlanarSpatial_correctionOrderRaw g K [] r n a x =
      ∑ d ∈ uvPlaneSectionColors r cut,
        ((r + 1).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction g (r + 1) d (fun _ => K []) n a x := by
  unfold vacuumPlanarSpatial_correctionOrderRaw
  simp_rw [allocate_nil_raw, ← Finset.mul_sum]
  congr 1
  apply tsum_eq_sum
  intro d hd
  rw [mem_uvPlaneSectionColors] at hd
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  rw [sourceRGRawColorContraction_eq_zero_of_slot g d (fun _ => K []) i
    (fun b y => hK _ b y (by rwa [d.length]))]
  rfl

/-- The completed field evaluator equals the sum of its connected correction
orders on the original section. The unary order includes both carry and all
proper self data. Each branching datum belongs to its own arity. -/
theorem uvPlaneCorrectionSection_field_eq_orderSum_of_supported
    {p : Fin 2 → ℝ × ℝ} (V : Finset Pt) (cut R : ℕ)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {n : ℕ} (hn : 2 ≤ n) (he : Even n) (hncut : n ≤ 2 * cut)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (hx : ∀ i, x i ∈ V)
    (hAlt : jetKernelOneStepAlternating (vacuumPlanarSpatialRestrict V U [] n) a x =
      vacuumPlanarSpatialRestrict V U [] n a x)
    (hK : ∀ m (b : Fin m → JetLeg) (y : Fin m → Pt),
      2 * cut < m → vacuumPlanarSpatialRestrict V U [] m b y = 0) :
    (uvPlaneCorrectionSection V cut R).field g (vacuumPlanarSpatialRestrict V U) [] n a x =
      ∑ r ∈ Finset.range (R + 1),
        vacuumPlanarSpatial_correctionOrderRaw g (vacuumPlanarSpatialRestrict V U) [] r n a x := by
  let F := uvPlaneCorrectionSection V cut R
  let K := vacuumPlanarSpatialRestrict V U
  have hd {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1)) :
      F.fieldDatum g d K [] n a x =
        ((s + 1).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction g (s + 1) d (fun _ => K []) n a x := by
    rw [F.fieldDatum_eq_spatialRestriction_of_internal V g d (by rfl) U [] n a x hx,
      allocate_nil_raw]
  have hUnary :
      K [] n a x + (∑ d : F.self, F.fieldDatum g d.val.datum K [] n a x) =
        vacuumPlanarSpatial_correctionOrderRaw g K [] 0 n a x := by
    have h := vacuumPlanarSpatial_correctionOrderRaw_zero_eq_carry_add_self_of_cutoff g K [] cut
      (n - 2) (by rwa [Nat.sub_add_cancel hn]) (by rwa [Nat.sub_add_cancel hn])
    have h' : vacuumPlanarSpatial_correctionOrderRaw g K [] 0 n a x =
        K [] n a x + ∑' d : JetKernelOneStepCanonicalSelfIndex,
          sourceRGRawColorContraction g 1 d.datum (fun _ => K []) n a x := by
      generalize hn' : n - 2 = m at h
      have hm : m + 2 = n := by omega
      subst n
      exact h a x hK hAlt
    rw [h']
    simp only [hd, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    congr 1
    let row (d : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction g 1 d.datum (fun _ => K []) n a x
    change (∑ d : F.self, row d.val) = ∑' d, row d
    rw [Finset.sum_coe_sort F.self row]
    symm
    apply tsum_eq_sum
    intro d hnmem
    have hnot : ¬ ∀ i, d.datum.degree i + 2 ≤ 2 * cut :=
      fun hall => hnmem (mem_uvPlaneSectionSelf.mpr hall)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    unfold row
    rw [sourceRGRawColorContraction_eq_zero_of_slot g d.datum (fun _ => K []) i
      (fun b y => hK _ b y (by rwa [d.datum.length]))]
    rfl
  have hBranch :
      (∑ d : F.branch, F.fieldDatum g d.val.2 K [] n a x) =
        ∑ r ∈ Finset.range R, vacuumPlanarSpatial_correctionOrderRaw g K [] (r + 1) n a x := by
    simp only [hd]
    let row (d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1 + 1)) :=
      ((d.1 + 1 + 1).factorial : ℂ)⁻¹ *
        sourceRGRawColorContraction g (d.1 + 1 + 1) d.2 (fun _ => K []) n a x
    change (∑ d : F.branch, row d.val) = _
    rw [Finset.sum_coe_sort F.branch row]
    change (∑ d ∈ (Finset.range R).sigma (fun r => uvPlaneSectionColors (r + 1) cut), row d) = _
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl (fun r _ =>
      (correctionOrderRaw_nil_eq_bounded g K cut (r + 1) n a x hK).symm)
  change (K [] n a x + (∑ d : F.self, F.fieldDatum g d.val.datum K [] n a x)) +
    (∑ d : F.branch, F.fieldDatum g d.val.2 K [] n a x) = _
  rw [hUnary, hBranch, Finset.sum_range_succ']
  exact add_comm _ _

end TiltedIsing.Impl.RG.Packet3
