-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
import Mathlib.Tactic

/-! # The singleton sector in the actual source anchor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

private theorem physicalT2_anchor_coord (e : CoefficientRgEdge) :
    anchor e = selectedPatchFourierCoord e.1 := by
  ext <;> simp [anchor, selectedPatchFourierCoord, firstTreePlanarOccurrence, blackVertex]

private theorem physicalT2_flip_coord (x : Pt) :
    selectedPatchFourierCoord (selectedPatchFourierCoord x) = x := by
  ext <;> simp [selectedPatchFourierCoord]

private abbrev T2BilinearIndex :=
  ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → Pt)

private def physicalT2_bilinearEquiv : CorrectionPositiveWord 0 1 ≃ T2BilinearIndex where
  toFun z := ((fun i => (z.1.val i).1.1,fun i => (z.1.val i).1.2),
    fun i => (z.1.val i).2-z.2 0)
  invFun u :=
    (⟨fun i => ((u.1.1 i,u.1.2 i),u.2 i-u.2 0),by simp⟩,fun _ => -u.2 0)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      have hp := z.1.property
      dsimp only
      rw [hp]
      simp
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hp := z.1.property
      change -((z.1.val 0).2 - z.2 0) = z.2 0
      rw [hp]
      simp
  right_inv u := by
    apply Prod.ext
    · rfl
    · funext j
      dsimp only
      abel

private theorem physicalT2_singleton_spatialWeight (κ s : ℝ)
    (z : CorrectionPositiveWord 0 1) :
    correctionRetainedWordWeight κ s z =
      sourceBilinearWeight κ s (physicalT2_bilinearEquiv z) / 2 := by
  let x := Prod.snd ∘ z.1.val
  let b := z.2 0
  let y : Fin 3 → Pt := Fin.cons b x
  have hy : Set.range (rgIntegerDisplacement ∘ y) =
      Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ z.2) := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inr ⟨0,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨i.succ,rfl⟩
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact ⟨0,rfl⟩
  have hx : (sourceBilinearAnchor (physicalT2_bilinearEquiv z).2).val =
      fun i => y i + -b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 = b + -b
      simp
    · exact sub_eq_add_neg _ _
  unfold correctionRetainedWordWeight sourceBilinearWeight jetPositionWeight
  rw [hx,jetPositionDiameter_translate,jetKernelOneStep_diameter_eq_range]
  change _ = s ^ jetWordOrder (Prod.fst ∘ z.1.val) *
    Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range (rgIntegerDisplacement ∘ y)))) / 2
  rw [hy]
  rfl

private theorem physicalT2_singleton_bilinear_norm {p : Fin 2 → ℝ × ℝ}
    {K : SourceWord → Raw} (hK : PhysicalT2SourceCovariant p K)
    (r : Fin 3) (z : CorrectionPositiveWord 0 1) :
    let u := physicalT2_bilinearEquiv z
    ‖K [(selectedPatchFourierCoord (z.2 0),r)] 2 (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ =
      ‖bilinear (0,r) (K [(0,r)]) u.1.1 u.1.2 u.2‖ := by
  intro u
  have h := hK.norm_translate (z.2 0) [(0,r)] 2 (Prod.fst ∘ z.1.val) u.2
  have he : physicalT2ShiftEdge (z.2 0) (0,r) = (selectedPatchFourierCoord (z.2 0),r) := by
    simp [physicalT2ShiftEdge]
  have hx (j : Fin 2) : u.2 j + z.2 0 = (z.1.val j).2 := sub_add_cancel _ _
  simpa only [u,physicalT2_bilinearEquiv,Equiv.coe_fn_mk,Function.comp_def,Prod.eta,sub_add_cancel,List.map_cons,List.map_nil,he,hx,bilinear,physicalT2_anchor_coord,
    selectedPatchFourierCoord, Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero,add_zero]
    using h

/-- The relatively rooted two-field, one-source sector is the 
bilinear norm at the fixed source, with its field factorial exposed. -/
theorem physicalT2_bilinearMass_iff_sector {p : Fin 2 → ℝ × ℝ}
    {K : SourceWord → Raw} (hK : PhysicalT2SourceCovariant p K)
    (r : Fin 3) (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    sourceBilinearMass κ s (bilinear (0,r) (K [(0,r)])) < ⊤ ↔
      Summable (fun z : CorrectionPositiveWord 0 1 =>
        correctionSectorRow K (fun _ => r) κ ρ s ⟨0,z⟩) := by
  let B := bilinear (0,r) (K [(0,r)])
  let f (u : T2BilinearIndex) := sourceBilinearWeight κ s u * ‖B u.1.1 u.1.2 u.2‖
  have hf (u : T2BilinearIndex) : 0 ≤ f u := by unfold f sourceBilinearWeight jetPositionWeight; positivity
  have hb : sourceBilinearMass κ s B = ∑' u, ENNReal.ofReal (f u) := by
    apply tsum_congr
    intro u
    unfold f sourceBilinearWeight
    have hw : 0 ≤ s ^ (∑ i, (u.1.2 i).order) *
        jetPositionWeight κ s (sourceBilinearAnchor u.2).val :=
      mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hw, ofReal_norm]
  have hweight : 0 < ρ^2 * s⁻¹ / 2 := by positivity
  have h (z : CorrectionPositiveWord 0 1) :
      correctionSectorRow K (fun _ => r) κ ρ s ⟨0,z⟩ =
        (ρ^2 * s⁻¹ / 2) * f (physicalT2_bilinearEquiv z) := by
    unfold correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [List.ofFn_succ,List.ofFn_zero,physicalT2_singleton_spatialWeight,
      physicalT2_singleton_bilinear_norm hK r z]
    norm_num [Real.rpow_neg_one]
    unfold f B
    ring
  rw [hb, lt_top_iff_ne_top, ← show (Summable f ↔ (∑' u, ENNReal.ofReal (f u)) ≠ ⊤) from by
    simpa only [← ofReal_norm, Real.norm_of_nonneg (hf _)] using
      (tsum_enorm_ne_top_iff_summable_norm (f := f)).symm]
  simp_rw [h]
  rw [summable_mul_left_iff hweight.ne']
  exact physicalT2_bilinearEquiv.summable_iff.symm

end TiltedIsing.Impl.RG.Packet3
