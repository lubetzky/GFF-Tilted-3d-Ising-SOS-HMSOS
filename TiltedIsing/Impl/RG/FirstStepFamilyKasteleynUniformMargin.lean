-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMargin
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import Mathlib.Tactic

/-!
# One scale for the whole compact weight set: the moving full class and its fat-node margin

The tie of a
matched-flow output to the matched member (`TiedToMatchedMemberAt`) pins
`C.scale = (matrixBound + pointBound)·s` and the fat-node margin
`E_C(2ec) √(C.scale) ≤ P_free(w)/32`; the uniform node fixes `s` before the weight. Lemma 5.27 [`lem:moving-first-integration`]
(the first integration at fixed small `s₀`, uniformly in `|y| ≤ b⋆ s₀`), the proof of Lemma 5.27 [`lem:moving-first-integration`] (the class
constants, the margin), §5.5.2 [`sec:finite-volume-sources`] (uniformity on compact weight sets).

* `firstStepFamilyMovingData_of_symbol_and_support_control` — the moving class data of
  `firstStepFamilyMovingData_of_symbol_and_support` for an ARBITRARY exterior control `E` (the
  original selects `firstStepFamilyExternalControl w` by `Classical.choose`);
* `kasteleynMovingFastFamilyOf_fullClass_control` — the full class on
  `kasteleynMovingFastFamilyOf w W` for any witness `W`, any control `E` and any threshold `ε`
  satisfying the four explicit smallness conditions of the proof of `…Of_fullClass` (fast scale,
  `1/4`, boundary scale, root distance), instead of the per-weight `ε` built inside it;
* `kasteleynMovingFastFamily_fullClass_margin_uniform` — on a compact weight set `W` and for a
  degree weight `c ≥ 0`: ONE `ε > 0` and ONE support constant `A > 0`, and for every `w ∈ W` a witness
  with support constant `A`, such that every `s, b ≤ ε` admits the class with `C.scale = A s` and the
  margin `E_C(c) √(C.scale) ≤ P_free(w)/32`;
* `matchedBulkFlowUniform_marginClauses_hold` — the compiled check against the tie: the scale and
  margin clauses of `TiedToMatchedMemberAt` (field-degree weight `c ≥ 1`, cost evaluated at `2ec`)
  hold with one `ε` on every compact `W`.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- `firstStepFamilyMovingData_of_symbol_and_support` for an arbitrary exterior control `E` of the
fixed profile: the class constants carry `E.mass` and an exponent at most `E.exponent`. The proof is
the original one with `E` in place of `firstStepFamilyExternalControl w hζ hs hp`. -/
theorem firstStepFamilyMovingData_of_symbol_and_support_control
    (F : DressedDispersionSourceFastFamily) (w : LiquidHoneycombWeights)
    (hbare : (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol w)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (E : FirstStepFamilyExternalControl w ζ)
    (d : ℝ) (hd : 0 < d) (hdhalf : d ≤ 1/2)
    (hboundary : d < firstIntegrationBoundaryScale w/2)
    (hsep : 6*d < ‖liquidRootPlus w-liquidRootMinus w‖)
    (hsupport : ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k, physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0 →
      ∃ t : ℝ × ℝ, ∃ m n : ℤ,
        k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
        (‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d)) :
    ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData
        (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C,
      C.scale = d ∧ K.weights = w ∧
      (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
      (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w ζ (2*d) k) ∧
      C.externalMass = E.mass ∧ C.externalExponent ≤ E.exponent := by
  obtain ⟨Cg,cov,hcov,hmult,hcut⟩ := firstStepFamilyMoving_covariance F
  have hsymbol : cov.symbol = kasteleynSymbol w := hcov.trans hbare
  have hkernel (y) (x) : cov.kernel y x = dressedSourceFastSpatialMatrixElement F y x := by
    rw [FirstStepFamilyCovariance.kernel, hmult]
    exact (firstStepFamilyMoving_normalizedInverse F y x).symm
  obtain ⟨a,G,envelope,ha,hG,hnonneg,hsum,hmass,hdom⟩ := movingCutoffFirstStep_commonEnvelope F
  let Ce := E.mass
  have hCe : 0 < Ce := E.mass_pos
  obtain ⟨ae,hae,haeb,hfourier⟩ := E.bounds d hd hdhalf hboundary
  have hneighbor := firstIntegrationExternalKernel_neighbor w hζ.1
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
    (2*d) (by positivity)
  let C : FirstStepFamilyConstants :=
    { toFirstStepFamilyGramConstants := Cg
      scale := d
      scale_pos := hd
      scale_le_half := hdhalf
      externalExponent := ae
      externalExponent_pos := hae
      externalMass := Ce
      externalMass_pos := hCe
      rowExponent := a
      rowExponent_pos := ha
      rowMass := G
      rowMass_pos := hG }
  refine ⟨C, { weights := w
               covariance := cov
               symbol_eq := hsymbol
               externalMultiplier := fun _ => firstStepFamilyPeriodicExternal w ζ (2*d)
               external_plateau := ?_
               externalKernel := fun _ => firstIntegrationExternalKernel w ζ (2*d) 0
               external_fourier := ?_
               externalInterior := fun _ => firstIntegrationExternalKernel w ζ (2*d) 1
               external_interior_fourier := ?_
               external_neighbor := fun _ => hneighbor
               external_summable := fun _ => (hfourier 0).2.1
               external_mass := ?_
               external_interior_summable := fun _ => (hfourier 1).2.1
               external_interior_mass := ?_
               envelope := envelope
               envelope_nonneg := hnonneg
               envelope_summable := hsum
               envelope_mass := hmass
               ordinary_le := ?_
               restricted_le := ?_ }, rfl,rfl,hkernel,(fun _ _ => rfl),rfl,haeb⟩
  · intro y k hk
    rw [hcut] at hk
    have hX : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0 := by
      intro hzero
      apply hk
      simp [hzero]
    obtain ⟨t,m,n,hk',ht⟩ := hsupport y k hX
    rw [hk']
    exact firstStepFamilyPeriodicExternal_one_of_lift w hs hp (by positivity)
      (by linarith) (by linarith) t m n ht
  · intro y x
    simpa only [Fin.val_zero, pow_zero, one_mul] using (hfourier 0).1 x
  · intro y x
    rw [hsymbol]
    simpa only [Fin.val_one, pow_one] using (hfourier 1).1 x
  · intro y
    simpa only [Fin.val_zero, pow_zero, mul_one] using (hfourier 0).2.2
  · intro y
    simpa only [Fin.val_one, pow_one] using (hfourier 1).2.2
  · intro y x
    rw [hkernel]
    exact (hdom y).1 x
  · intro y J c hc x
    simp_rw [hkernel]
    exact (hdom y).2 J c hc x

/-- **The full moving class at an explicit threshold** (the proof of Lemma 5.27 [`lem:moving-first-integration`]): for a witness `W`, an
exterior control `E` and a threshold `ε` meeting the four smallness conditions of the proof of
`kasteleynMovingFastFamilyOf_fullClass` (with `A` the support constant: `ε` below the fast scale,
`A ε ≤ 1/4`, `A ε` below a quarter of the boundary scale and a twelfth of the root distance), every
`s, b ≤ ε` admits the class with `C.scale = A s` and the exterior constants of `E`. -/
theorem kasteleynMovingFastFamilyOf_fullClass_control (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (E : FirstStepFamilyExternalControl w firstParametersProfile.toFun)
    (ε : ℝ)
    (hεf : ε ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hε4 : firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*ε ≤ 1/4)
    (hεb : firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*ε ≤
      firstIntegrationBoundaryScale w/4)
    (hεd : firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*ε ≤
      ‖liquidRootPlus w-liquidRootMinus w‖/12) :
    ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        C.externalMass = E.mass ∧ C.externalExponent ≤ E.exponent ∧
        C.scale ≤ firstIntegrationBoundaryScale w/4 ∧
        C.scale ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := by
  let S := kasteleynDressedDispersionSourceWith w W
  let A := firstStepFamilyMovingSupportConstant S
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos S
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hdist := firstStepFamily_liquidRoot_distance_pos w
  intro s hsε b hb hbε
  have hs : s.1 ≤ dressedSourceFastScale S := hsε.trans hεf
  have hbsmall : b ≤ dressedSourceFastScale S := hbε.trans hεf
  let F := kasteleynMovingFastFamilyOf w W s b hb hs hbsmall
  let d := A*s.1
  have hd : 0 < d := mul_pos hA s.property
  have hdA : d ≤ A*ε := mul_le_mul_of_nonneg_left hsε hA.le
  have hdquarter : d ≤ 1/4 := hdA.trans hε4
  have hdboundary : d ≤ firstIntegrationBoundaryScale w/4 := hdA.trans hεb
  have hddist : d ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := hdA.trans hεd
  have hbare : (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol w := by
    funext k
    exact kasteleynBareDispersion_plane w k
  have hsupport (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (k : ℝ × ℝ) (hk : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0) :
      ∃ t : ℝ × ℝ, ∃ m n : ℤ,
        k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
        (‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d) := by
    obtain ⟨t,m,n,ht,hball⟩ := firstStepFamilyMoving_support_lift F y k hk
    refine ⟨t,m,n,ht,?_⟩
    have hball' : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d := by
      simpa [F, kasteleynMovingFastFamily, kasteleynMovingFastFamilyOf, kasteleynDressedDispersionSource,
        kasteleynDressedDispersionSourceData, DressedDispersionSourceData.withDefaultWitness,
        kasteleynDressedDispersionSourceWith,
        kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
        Complex.equivRealProd, d, A, S] using hball
    exact hball'.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
  obtain ⟨C,K,hscale,hw,hkernel,hext,hmass,hexponent⟩ :=
    firstStepFamilyMovingData_of_symbol_and_support_control F w hbare
      firstParametersProfile.gevrey firstParametersProfile.support firstParametersProfile.plateau E
      d hd (by linarith) (by linarith) (by linarith) hsupport
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,?_,hmass,hexponent,
    by rw [hscale]; exact hdboundary, by rw [hscale]; exact hddist⟩
  intro y k
  rw [hscale]
  exact hext y k

/-- **One threshold and one support constant on a compact weight set, with the fat-node margin**. For a compact liquid weight
set `W` and a degree weight `c ≥ 0` there are `ε, A > 0` such that every `w ∈ W` has a witness with
moving support constant `A`, and for all `s, b ≤ ε` the moving class exists with `C.scale = A s` and
`E_C(c) √(C.scale) ≤ P_free(w)/32`. -/
theorem kasteleynMovingFastFamily_fullClass_margin_uniform (W : CoefficientRgCompactLiquidWeightSet)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w Wt) = A ∧
        ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
          ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ C : FirstStepFamilyConstants,
          ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
            C.scale =
              firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w Wt)*s.1 ∧
            K.weights = w ∧
            (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
              (kasteleynMovingFastFamilyOf w Wt s b hb hs hbsmall) y x) ∧
            (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
              firstParametersProfile.toFun (2*C.scale) k) ∧
            firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale ≤ freeDimerPressure w/32 ∧
            C.scale ≤ firstIntegrationBoundaryScale w/4 ∧
            C.scale ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := by
  obtain ⟨dd, δ, Ag, ρ, -, -, -, -, hWit⟩ := kasteleynDressedSourceWitness_uniform W
  rcases W.weights.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨1, 1, one_pos, one_pos, by simp [hempty]⟩
  obtain ⟨Wt₀, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hWit w₀ hw₀
  let B₀ : DressedSourceWitnessedData := kasteleynDressedDispersionSourceWith w₀ Wt₀
  let sf := dressedSourceFastScale B₀
  let A := firstStepFamilyMovingSupportConstant B₀
  have hsf : 0 < sf := (dressedSourceFastScale_spec B₀).1
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos B₀
  obtain ⟨M, bE, hM, hbE, hEW⟩ := firstStepFamilyExternalControl_uniform
    firstParametersProfile.gevrey firstParametersProfile.support
  obtain ⟨P₀, hP₀, hPW⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨β₀, hβ₀, hβW⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨δ₀, hδ₀, hδW⟩ := liquidRoot_distance_uniform_lowerBound W
  let Mc := c*(3*Real.exp bE*M)
  let δm := firstStepFamilyMarginScale P₀ Mc
  have hδm : 0 < δm := firstStepFamilyMarginScale_pos hP₀
  let ε := min sf (min ((1/4)/A) (min ((β₀/4)/A) (min ((δ₀/12)/A) (δm/A))))
  have hε : 0 < ε := lt_min hsf (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (div_pos hδm hA))))
  have hAε (x : ℝ) (hx : ε ≤ x/A) : A*ε ≤ x := by
    have := mul_le_mul_of_nonneg_left hx hA.le
    rwa [mul_div_cancel₀ x hA.ne'] at this
  refine ⟨ε, A, hε, hA, fun w hw => ?_⟩
  obtain ⟨Wt, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hWit w hw
  let B := kasteleynDressedDispersionSourceWith w Wt
  have hscales := dressedSourceScales_congr (B₁ := B) (B₂ := B₀) (b1.trans a1.symm)
    (b2.trans a2.symm) (b3.trans a3.symm) (b4.trans a4.symm) (b5.trans a5.symm)
    (b6.trans a6.symm) (b7.trans a7.symm) (b8.trans a8.symm)
  have hAw : firstStepFamilyMovingSupportConstant B = A := by
    change Wt.chart.matrixBound + Wt.point.pointBound = Wt₀.chart.matrixBound + Wt₀.point.pointBound
    rw [b2, b4, a2, a4]
  obtain ⟨E, hEm, hEe⟩ := hEW w
  have hclass := kasteleynMovingFastFamilyOf_fullClass_control w Wt E ε
    (by rw [hscales.1]; exact min_le_left _ _)
    (by rw [hAw]; exact hAε _ ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [hAw]; exact (hAε _ ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))).trans (by linarith [hβW w hw]))
    (by rw [hAw]; exact (hAε _ ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans (by linarith [hδW w hw]))
  refine ⟨Wt, hAw, fun s hsε b hb hbε => ?_⟩
  obtain ⟨hs, hbsmall, C, K, hscale, hw', hkernel, hext, hmass, hexponent, hCb, hCr⟩ :=
    hclass s hsε b hb hbε
  refine ⟨hs, hbsmall, C, K, hscale, hw', hkernel, hext, ?_, hCb, hCr⟩
  have hCd : C.scale ≤ δm := by
    rw [hscale]
    change firstStepFamilyMovingSupportConstant B * s.1 ≤ δm
    rw [hAw]
    have hεm : ε ≤ δm/A := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left hsε hA.le).trans (hAε _ hεm)
  have hcost : firstStepFamilyExternalCostConstant C c ≤ Mc :=
    firstStepFamilyExternalCostConstant_le C hc (hexponent.trans hEe.le) (hmass.trans hEm).le
  have hmargin := (firstStepFamilyMarginScale_spec hP₀ C.scale_pos.le hCd hcost).2
  linarith [hPW w hw]

/-- **The compiled check against the tie**. The scale and margin clauses of
`CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAt` — `1 ≤ c`,
`C.scale = firstStepFamilyMovingSupportConstant (…With w W) * s`, the margin
`E_C(2ec) √(C.scale) ≤ P_free(w)/32`, `K.weights = w`, the covariance and the exterior multiplier,
on the moving family `kasteleynMovingFastFamilyOf w W s b …` — hold with ONE threshold `ε` for
every weight of a compact set `W`, every `s, b ≤ ε` and every field-degree weight `c ≥ 1`. -/
theorem matchedBulkFlowUniform_marginClauses_hold (W : CoefficientRgCompactLiquidWeightSet)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
          ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ C : FirstStepFamilyConstants,
          ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
            1 ≤ c.val ∧
            C.scale =
              firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w Wt)*s.1 ∧
            firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
              freeDimerPressure w / 32 ∧
            K.weights = w ∧
            (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
              (kasteleynMovingFastFamilyOf w Wt s b hb hs hbsmall) y' x) ∧
            (∀ y' k, K.externalMultiplier y' k =
              firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) := by
  obtain ⟨ε, A, hε, -, h⟩ := kasteleynMovingFastFamily_fullClass_margin_uniform W
    (2 * Real.exp 1 * c.val) (by have := c.property; positivity)
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨Wt, -, hWt⟩ := h w hw
  refine ⟨Wt, fun s hsε b hb hbε => ?_⟩
  obtain ⟨hs, hbsmall, C, K, hscale, hw', hkernel, hext, hmargin, -, -⟩ := hWt s hsε b hb hbε
  exact ⟨hs, hbsmall, C, K, hc, hscale, hmargin, hw', hkernel, hext⟩

end TiltedIsing.Impl.RG

/-!
## `kasteleynMovingFastFamily_fullClass_margin_uniform`

```lean
theorem kasteleynMovingFastFamily_fullClass_margin_uniform (W : CoefficientRgCompactLiquidWeightSet)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ w ∈ W.weights,
      ∃ Wt, firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w Wt) = A ∧
        ∀ s, s.1 ≤ ε → ∀ b, ∀ hb : 0 < b, b ≤ ε → ∃ hs hbsmall C K,
          C.scale = (support constant)*s.1 ∧ K.weights = w ∧ (covariance) ∧ (exterior multiplier) ∧
          firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤ freeDimerPressure w / 32 ∧
          C.scale ≤ firstIntegrationBoundaryScale w / 4 ∧
          C.scale ≤ ‖liquidRootPlus w - liquidRootMinus w‖ / 12
```

* Source: the first integration at fixed small `s₀`, uniformly in `|y| ≤ b⋆ s₀` (Lemma 5.27 [`lem:moving-first-integration`]);
  the class constants and the strictly negative fat-node margin (the proof of Lemma 5.27 [`lem:moving-first-integration`]); uniformity of the
  first-integration estimates on compact weight sets (§5.5.2 [`sec:finite-volume-sources`]).
* Quantifier order: `W`, `c`; then `ε, A`; then the weight and its witness (with the common
  constants of `kasteleynDressedSourceWitness_uniform`); then `s, b`; then the class `C, K`.
* Constants: `ε = min(sf, 1/(4A), β₀/(4A), δ₀/(12A), δ_m/A)`, with `sf` the common fast scale, `A`
  the common support constant, `β₀`, `δ₀` the uniform boundary-scale and root-distance bounds,
  `δ_m = firstStepFamilyMarginScale P₀ (c(3e^{b}M))`, `P₀` the uniform pressure bound and `M, b`
  the weight-independent exterior constants (`firstStepFamilyExternalControl_uniform`).
* Premises: `0 ≤ c` only. No source premise is added.

## `matchedBulkFlowUniform_marginClauses_hold`

* The clauses of `TiedToMatchedMemberAt` (`CoefficientRgMatchedCompensation.lean`) from `1 ≤ c.val`
  through the exterior multiplier, in the tie's order, with cost argument `2ec`. Role: the compiled
  check that the margin clause is satisfiable with one `s` on every compact `W`. It does NOT prove `MatchedBulkFlowUniformStatement`: the flow, its estimates, the
  chart identifications and the remaining clauses of the tie are not addressed here.
-/
