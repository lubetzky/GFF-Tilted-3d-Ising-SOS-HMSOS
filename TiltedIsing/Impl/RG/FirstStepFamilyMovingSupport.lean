-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
public import TiltedIsing.Impl.RG.FirstStepFamilyExternal
import Mathlib.Tactic

/-! # Uniform bare-ball support of moving cutoffs

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The support radius is proportional to the scale,
with a constant depending only on the bare source data.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- A source-only constant for the moving support radius. -/
noncomputable def firstStepFamilyMovingSupportConstant (S : DressedSourceWitnessedData) : ℝ :=
  (dressedSourceChartControl S).matrixBound+(dressedSourcePointEstimate S).pointBound

private theorem movingPoint_bound (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    ‖dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1-F.source.chart.p 0‖ ≤
      (dressedSourcePointEstimate F.source).pointBound * F.s₀.1 := by
  let G := dressedSourcePointEstimate F.source
  let α := dressedSourceFastScale F.source
  have hspec := dressedSourceFastScale_spec F.source
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hαpos : 0 < α := hspec.1
  have hαone : α ≤ 1 := hspec.2.2.2.2
  have hsα : F.s₀.1 ≤ α := F.s₀_small
  have hbα : F.bStar ≤ α := F.bStar_small
  have hs1 : F.s₀.1 ≤ 1 := hsα.trans hαone
  have hb1 : F.bStar ≤ 1 := hbα.trans hαone
  have hprodα : F.bStar * F.s₀.1 ^ 2 ≤ α := by
    have hsquare : F.s₀.1 ^ 2 ≤ α ^ 2 :=
      (sq_le_sq₀ F.s₀.property.le hαpos.le).2 hsα
    have hαsquare : α ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ hαpos.le (by norm_num : (0:ℝ) ≤ 1)).2 hαone
    have hcube : α ^ 3 ≤ α := by
      have := mul_le_mul_of_nonneg_left hαsquare hαpos.le
      nlinarith
    calc
      _ ≤ α * α ^ 2 := mul_le_mul hbα hsquare (sq_nonneg _) hαpos.le
      _ = α ^ 3 := by ring
      _ ≤ α := hcube
  have hpointPremise : F.bStar * F.s₀.1 ^ 2 < G.scaleBound := by
    have hle : α ≤ G.scaleBound/2 := hspec.2.1.trans hsmall.2.2.2.1
    linarith [G.scaleBound_pos]
  have hpoint := G.point_spec F.s₀.1 F.s₀.property hs1 F.bStar F.bStar_pos
    hpointPremise y.1 y.2
  have hy1 : physicalChartParameterNorm y.1 ≤ 1 :=
    y.2.trans (mul_le_one₀ hb1 F.s₀.property.le hs1)
  exact hpoint.trans (mul_le_of_le_one_right (mul_nonneg G.pointBound_pos.le F.s₀.property.le) hy1)

/-- Every nonzero moving cutoff has a lift within `K*s₀` of one bare root.
The constant `K` is a function of the bare source only. -/
theorem firstStepFamilyMoving_support_lift (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (k : ℝ × ℝ) (hk : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0) :
    ∃ t : ℝ × ℝ, ∃ m n : ℤ,
      k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
      (‖t-Complex.equivRealProd (F.source.chart.p 0)‖ ≤
          firstStepFamilyMovingSupportConstant F.source*F.s₀.1 ∨
       ‖t-Complex.equivRealProd (F.source.chart.p 1)‖ ≤
          firstStepFamilyMovingSupportConstant F.source*F.s₀.1) := by
  let C := dressedSourceChartControl F.source
  let P := sourceFastSetup F y
  let pY := dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1
  have hscale : dressedSourceFastScale F.source ≤ C.scaleBound := by
    calc
      _ ≤ dressedDispersionSourceSmallScale F.source :=
        (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source :=
        (dressedSourceContinuityEpsilon_spec F.source).2.1
      _ = C.scaleBound := rfl
  have hqbound (q : ℝ × ℝ) (hq : physicalDispersionAdaptedCutoff P q ≠ 0) :
      ‖q‖ ≤ C.matrixBound*F.s₀.1 := by
    apply (momentumProductNorm_le q).trans
    apply C.plusSupport F.s₀.1 F.s₀.property (F.s₀_small.trans hscale)
      F.bStar F.bStar_pos (F.bStar_small.trans hscale) y.1 y.2 q
    simpa [P, sourceFastSetup, dressedDispersionSourceFamilySetup_cutoff_eq,
      DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using hq
  have hcenter (i : Fin 2) :
      ‖Complex.equivRealProd (physicalDispersionPoint P i)-
        Complex.equivRealProd (F.source.chart.p i)‖ ≤
        (dressedSourcePointEstimate F.source).pointBound*F.s₀.1 := by
    have hmove := movingPoint_bound F y
    have hnorm (z : ℂ) : ‖Complex.equivRealProd z‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact max_le (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_re_le_norm z)
        (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_im_le_norm z)
    have hpoint : physicalDispersionPlusPoint P = pY := rfl
    fin_cases i
    · simpa [physicalDispersionPoint, hpoint, pY] using
        (hnorm (pY-F.source.chart.p 0)).trans hmove
    · change ‖Complex.equivRealProd (physicalDispersionPoint P 1)-
        Complex.equivRealProd (F.source.chart.p 1)‖ ≤ _
      rw [F.source.chart.minus_eq_neg_plus]
      have heq : Complex.equivRealProd (physicalDispersionPoint P 1)-
          Complex.equivRealProd (-F.source.chart.p 0) =
          -Complex.equivRealProd (pY-F.source.chart.p 0) := by
        ext <;> simp [physicalDispersionPoint, hpoint, Complex.equivRealProd] <;> ring
      rw [heq, norm_neg]
      exact (hnorm (pY-F.source.chart.p 0)).trans hmove
  have hex : ∃ i : Fin 2, physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (Complex.equivRealProd (physicalDispersionPoint P i))) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hk
    change physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (Complex.equivRealProd (physicalDispersionPoint P 0))) +
      physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (Complex.equivRealProd (physicalDispersionPoint P 1))) = 0
    rw [h 0, h 1, add_zero]
  obtain ⟨i,hi⟩ := hex
  let p := Complex.equivRealProd (physicalDispersionPoint P i)
  let q := physicalTorusChartDifference k p
  obtain ⟨m,n,hmn⟩ := physicalTorusChartDifference_reconstruct_shell k p
  refine ⟨p+q,m,n,hmn,?_⟩
  have hb : ‖p+q-Complex.equivRealProd (F.source.chart.p i)‖ ≤
      firstStepFamilyMovingSupportConstant F.source*F.s₀.1 := by
    calc
      _ = ‖(p-Complex.equivRealProd (F.source.chart.p i))+q‖ := by congr 1; abel
      _ ≤ ‖p-Complex.equivRealProd (F.source.chart.p i)‖+‖q‖ := norm_add_le _ _
      _ ≤ (dressedSourcePointEstimate F.source).pointBound*F.s₀.1+C.matrixBound*F.s₀.1 :=
        add_le_add (hcenter i) (hqbound q hi)
      _ = _ := by unfold firstStepFamilyMovingSupportConstant; dsimp [C]; ring
  fin_cases i
  · exact Or.inl hb
  · exact Or.inr hb

end TiltedIsing.Impl.RG
