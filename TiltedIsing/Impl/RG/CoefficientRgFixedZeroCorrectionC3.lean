-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroBareC3
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # The compensating jets in the fixed-zero dispersion estimate -/

public section

namespace TiltedIsing.Impl.RG

open Set Filter TiltedIsing.Impl.Transfer
open scoped ContDiff Topology

private noncomputable def fixedZeroLocalCorrection (s : ℝ)
    (ell : ℂ × ℂ) (y : PhysicalChartParameter) (q : ℝ × ℝ) : ℂ :=
  let l := ell.1 * (q.1 : ℂ) + ell.2 * (q.2 : ℂ)
  (honeycombShellCutoff (l.re / s, l.im / s) : ℂ) *
    ((s : ℂ) * y.1 + y.2.1 * (q.1 : ℂ) + y.2.2 * (q.2 : ℂ))

private theorem fixedZeroLocalCorrection_contDiff (s : ℝ) :
    ContDiff ℝ 3 (fun t : ((ℂ × ℂ) × PhysicalChartParameter) × (ℝ × ℝ) =>
      fixedZeroLocalCorrection s t.1.1 t.1.2 t.2) := by
  let E := ((ℂ × ℂ) × PhysicalChartParameter) × (ℝ × ℝ)
  let l (t : E) : ℂ :=
    t.1.1.1 * (t.2.1 : ℂ) + t.1.1.2 * (t.2.2 : ℂ)
  have h₁ : ContDiff ℝ 3 (fun t : E => (t.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h₂ : ContDiff ℝ 3 (fun t : E => (t.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hl : ContDiff ℝ 3 l := by
    exact ((by fun_prop : ContDiff ℝ 3 (fun t : E => t.1.1.1)).mul h₁).add
      ((by fun_prop : ContDiff ℝ 3 (fun t : E => t.1.1.2)).mul h₂)
  have hq : ContDiff ℝ 3 (fun t => ((l t).re / s, (l t).im / s)) := by
    exact (Complex.reCLM.contDiff.comp hl |>.div_const s).prodMk
      (Complex.imCLM.contDiff.comp hl |>.div_const s)
  have hχ : ContDiff ℝ 3 honeycombShellCutoff :=
    honeycombShellCutoff_gevreyTwo.1.of_le (by norm_num)
  unfold fixedZeroLocalCorrection
  refine (Complex.ofRealCLM.contDiff.comp (hχ.comp hq)).mul ?_
  exact ((contDiff_const.mul (by fun_prop : ContDiff ℝ 3 (fun t : E => t.1.2.1))).add
    ((by fun_prop : ContDiff ℝ 3 (fun t : E => t.1.2.2.1)).mul h₁)).add
      ((by fun_prop : ContDiff ℝ 3 (fun t : E => t.1.2.2.2)).mul h₂)

private theorem fixedZeroLocalCorrection_contDiff_fiber (s : ℝ)
    (ell : ℂ × ℂ) (y : PhysicalChartParameter) :
    ContDiff ℝ 3 (fixedZeroLocalCorrection s ell y) := by
  let g : ℝ × ℝ → ((ℂ × ℂ) × PhysicalChartParameter) × (ℝ × ℝ) :=
    fun q => ((ell, y), q)
  have hconst : ContDiff ℝ 3 (fun _ : ℝ × ℝ => (ell, y)) := contDiff_const
  have hid : ContDiff ℝ 3 (id : ℝ × ℝ → ℝ × ℝ) := contDiff_id
  have hg : ContDiff ℝ 3 g := hconst.prodMk hid
  have hf := (fixedZeroLocalCorrection_contDiff s).comp hg
  exact hf

private theorem fixedZeroLocalCorrection_uniform_on_ball (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ell : ℂ × ℂ), ‖ell‖ ≤ 2 →
      ∀ (y : PhysicalChartParameter) (j : ℕ), j ≤ 3 →
        ∀ q : ℝ × ℝ, ‖q‖ ≤ Real.pi →
          ‖iteratedFDeriv ℝ j (fixedZeroLocalCorrection s ell y) q‖ ≤ C * ‖y‖ := by
  let E := (ℂ × ℂ) × PhysicalChartParameter
  let B : Set (E × (ℝ × ℝ)) :=
    (Metric.closedBall (0 : ℂ × ℂ) 2 ×ˢ Metric.closedBall (0 : PhysicalChartParameter) 1) ×ˢ
      Metric.closedBall (0 : ℝ × ℝ) Real.pi
  let f (t : E × (ℝ × ℝ)) := fixedZeroLocalCorrection s t.1.1 t.1.2 t.2
  have hf : ContDiff ℝ 3 f := fixedZeroLocalCorrection_contDiff s
  have hB : IsCompact B := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  have horders (j : Fin 4) : (j.val : ℕ∞ω) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  have hbound (j : Fin 4) :
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ B, ‖iteratedFDeriv ℝ j.val f t‖ ≤ C :=
    (hB.image (hf.continuous_iteratedFDeriv (horders j))).isBounded.exists_pos_norm_le.imp
      (fun C ⟨hC, h⟩ => ⟨hC, fun t ht => h _ ⟨t, ht, rfl⟩⟩)
  choose C hC hCbound using hbound
  let M := Finset.univ.sup' Finset.univ_nonempty C
  refine ⟨M, (hC 0).trans_le (Finset.le_sup' C (Finset.mem_univ (0 : Fin 4))), ?_⟩
  intro ell hell y j hj q hq
  by_cases hy : y = 0
  · subst y
    have he : fixedZeroLocalCorrection s ell 0 = fun _ => 0 := by
      funext z
      simp [fixedZeroLocalCorrection]
    rw [he]
    simp
  let u : PhysicalChartParameter := ‖y‖⁻¹ • y
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le),
      inv_mul_cancel₀ hypos.ne']
  let i : Fin 4 := ⟨j, by omega⟩
  let L := ContinuousLinearMap.inr ℝ E (ℝ × ℝ)
  let G : E × (ℝ × ℝ) → ℂ := fun t => f (t + ((ell, u), 0))
  have hG : ContDiff ℝ 3 G := hf.comp (contDiff_id.add contDiff_const)
  have hcomp : fixedZeroLocalCorrection s ell u = G ∘ L := by
    funext p
    simp [G, f, L]
  have hj' : (j : ℕ∞ω) ≤ 3 := horders i
  have ht : ((ell, u), q) ∈ B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    all_goals rw [Metric.mem_closedBall, dist_zero_right]
    · exact hell
    · rw [hu]
    · exact hq
  have hrestrict : ‖iteratedFDeriv ℝ j (fixedZeroLocalCorrection s ell u) q‖ ≤ M := by
    rw [hcomp, L.iteratedFDeriv_comp_right hG q hj']
    have hnL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro p
      simp [L, Prod.norm_def]
    have htranslate : iteratedFDeriv ℝ j G (L q) = iteratedFDeriv ℝ j f ((ell, u), q) := by
      rw [show G = (fun t => f (t + ((ell, u), 0))) from rfl, iteratedFDeriv_comp_add_right]
      simp [L]
    rw [htranslate]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j f ((ell, u), q)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ j f ((ell, u), q)‖ * ‖L‖ ^ j := by simp
      _ ≤ C i * 1 :=
        mul_le_mul (hCbound i _ ht) (pow_le_one₀ (norm_nonneg _) hnL) (by positivity) (hC i).le
      _ ≤ M := by simpa using (Finset.le_sup' C (Finset.mem_univ i) : C i ≤ M)
  have hscale : ‖y‖ • u = y := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
  have hlin : fixedZeroLocalCorrection s ell y =
      fun p => ‖y‖ • fixedZeroLocalCorrection s ell u p := by
    funext p
    conv_lhs => rw [← hscale]
    simp only [fixedZeroLocalCorrection, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    ring
  rw [hlin, iteratedFDeriv_const_smul_apply'
    ((fixedZeroLocalCorrection_contDiff_fiber s ell u).contDiffAt.of_le hj'), norm_smul,
    Real.norm_of_nonneg (norm_nonneg y), mul_comm]
  exact mul_le_mul_of_nonneg_right hrestrict (norm_nonneg y)

private theorem fixedZeroPeriodizedCorrection_bound
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 3 f) (p : ℝ × ℝ)
    (R A : ℝ) (hR : 0 ≤ R) (hRπ : R < Real.pi) (hA : 0 ≤ A)
    (hzero : ∀ q, R < momentumNorm q → f q = 0)
    (hbound : ∀ j : ℕ, j ≤ 3 → ∀ q : ℝ × ℝ, ‖q‖ ≤ Real.pi →
      ‖iteratedFDeriv ℝ j f q‖ ≤ A) :
    ContDiff ℝ 3 (fun k => f (physicalTorusChartDifference k p)) ∧
      ∀ j : ℕ, j ≤ 3 → ∀ k,
        ‖iteratedFDeriv ℝ j (fun z => f (physicalTorusChartDifference z p)) k‖ ≤ A := by
  let F (k : ℝ × ℝ) := f (physicalTorusChartDifference k p)
  suffices ∀ k, ContDiffAt ℝ 3 F k ∧
      ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j F k‖ ≤ A from
    ⟨contDiff_iff_contDiffAt.mpr (fun k => (this k).1), fun j hj k => (this k).2 j hj⟩
  intro k
  by_cases hseam : physicalChartFloorCoordinate1 p k = (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p k = (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
  · have hz : F =ᶠ[𝓝 k] fun _ => 0 :=
      physicalTorusChartDifference_comp_eq_zero_eventually_of_seam R hR hRπ hzero k p hseam
    refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq hz, fun j _ => ?_⟩
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    simpa using hA
  · push Not at hseam
    obtain ⟨m, n, hq, hwrap⟩ := physicalTorusChartDifference_eventually_affine k p hseam.1 hseam.2
    let c := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
    let q := physicalTorusChartDifference k p
    have hq' : k - c = q := by
      dsimp [q, c]
      rw [hq]
      abel
    let G (x : ℝ × ℝ) := f (x - c)
    have hnear : F =ᶠ[𝓝 k] G := by
      filter_upwards [hwrap] with x hx
      change f (physicalTorusChartDifference x p) = f (x - c)
      rw [hx, sub_add_eq_sub_sub]
    have hG : ContDiff ℝ 3 G := hf.comp (contDiff_id.sub contDiff_const)
    refine ⟨hG.contDiffAt.congr_of_eventuallyEq hnear, fun j hj => ?_⟩
    rw [(hnear.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds, show G = _ from rfl,
      iteratedFDeriv_comp_sub, hq']
    by_cases hqr : R < momentumNorm q
    · have hn : Continuous momentumNorm := by unfold momentumNorm; fun_prop
      have hzeroNear : f =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const hn).mem_nhds hqr] with x hx
        exact hzero x hx
      rw [(hzeroNear.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
      simpa using hA
    · have hqnorm : ‖q‖ ≤ momentumNorm q := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg q.2]))
          (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg q.1]))
      exact hbound j hj q (hqnorm.trans ((le_of_not_gt hqr).trans hRπ.le))

/-- At a fixed positive scale the two periodized cutoff jets contribute
at most a common constant times the actual chart parameter norm through
three momentum derivatives. Together with the bare-symbol estimate this
bounds the (C^3) deviation in fixed-zero tuning (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]).
The support hypothesis makes each jet vanish in a neighborhood of its
centered-chart seams. -/
theorem coefficientRgFixedZeroDispersionDeviation_le_of_chartSupport (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : PhysicalDispersionSetup) (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex),
        P.s0.val = s → P.chi = honeycombShellCutoff →
        P.mu = kasteleynSymbol w →
        ‖physicalDispersionLinearCoefficient P‖ ≤ 2 →
        (∃ R : ℝ, 0 ≤ R ∧ R < Real.pi ∧
          ∀ q, R < momentumNorm q → physicalDispersionAdaptedCutoff P q = 0) →
        ∀ j : ℕ, j ≤ 3 → ∀ k : ℝ × ℝ,
          CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
            5 * coefficientRgLiquidWeightRatioDistance w ρ + C * ‖P.y‖ := by
  obtain ⟨C, hC, hlocal⟩ := fixedZeroLocalCorrection_uniform_on_ball s
  refine ⟨2 * C, by positivity, ?_⟩
  intro P w ρ hs hχ hμ hell ⟨R, hR, hRπ, hzero⟩ j hj k
  let ell := physicalDispersionLinearCoefficient P
  let ym : PhysicalChartParameter := (star P.y.1, (-star P.y.2.1, -star P.y.2.2))
  let p := physicalDispersionPlusCenter P
  let m := physicalDispersionMinusCenter P
  have hp : fixedZeroLocalCorrection s ell P.y =
      fun q => (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q := by
    funext q
    simp only [fixedZeroLocalCorrection, physicalDispersionAdaptedCutoff, physicalDispersionCoordinateMap,
      physicalDispersionLinearPlus, physicalDispersionJetPlus, ell, hs, hχ]
  have hm : fixedZeroLocalCorrection s ell ym =
      fun q => (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetMinus P q := by
    funext q
    simp [fixedZeroLocalCorrection, physicalDispersionAdaptedCutoff, physicalDispersionCoordinateMap,
      physicalDispersionLinearPlus, physicalDispersionJetMinus, physicalDispersionJetPlus, ell, ym, hs, hχ]
  have hnm : ‖ym‖ = ‖P.y‖ := by simp [ym, Prod.norm_def]
  have period (y : PhysicalChartParameter) (c : ℝ × ℝ)
      (hy : ∀ q, R < momentumNorm q → fixedZeroLocalCorrection s ell y q = 0) :=
    fixedZeroPeriodizedCorrection_bound _ (fixedZeroLocalCorrection_contDiff_fiber s ell y) c
      R (C * ‖y‖) hR hRπ (by positivity) hy (hlocal ell hell y)
  have hplusZero (q : ℝ × ℝ) (hq : R < momentumNorm q) :
      fixedZeroLocalCorrection s ell P.y q = 0 := by simp [hp, hzero q hq]
  have hminusZero (q : ℝ × ℝ) (hq : R < momentumNorm q) :
      fixedZeroLocalCorrection s ell ym q = 0 := by simp [hm, hzero q hq]
  obtain ⟨hplus, hplusBound⟩ := period P.y p hplusZero
  obtain ⟨hminus, hminusBound⟩ := period ym m hminusZero
  let F₀ (q : ℝ × ℝ) := kasteleynSymbol w q - kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) q
  let F₁ (q : ℝ × ℝ) := fixedZeroLocalCorrection s ell P.y (physicalTorusChartDifference q p)
  let F₂ (q : ℝ × ℝ) := fixedZeroLocalCorrection s ell ym (physicalTorusChartDifference q m)
  have kasteleynSmooth (u : LiquidHoneycombWeights) : ContDiff ℝ 3 (kasteleynSymbol u) := by
    have he : ContDiff ℝ 3 Complex.exp := (Complex.contDiff_exp : ContDiff ℂ 3 Complex.exp).restrict_scalars ℝ
    have h₁ := he.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst) :
      ContDiff ℝ 3 (fun q : ℝ × ℝ => Complex.I * (q.1 : ℂ)))
    have h₂ := he.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd) :
      ContDiff ℝ 3 (fun q : ℝ × ℝ => Complex.I * (q.2 : ℂ)))
    exact (contDiff_const.add (contDiff_const.mul h₁)).add (contDiff_const.mul h₂)
  have hF : ContDiff ℝ 3 F₀ := (kasteleynSmooth w).sub (kasteleynSmooth _)
  have hid : (fun q => physicalDressedDispersion P q -
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) q) = F₀ - F₁ - F₂ := by
    funext q
    simp only [physicalDressedDispersion, F₀, F₁, F₂, hp, hm, p, m, hμ, Pi.sub_apply,
      physicalDispersionPlusCenter, physicalDispersionMinusCenter]
    ring
  have hj' : (j : ℕ∞ω) ≤ 3 := by exact_mod_cast hj
  have hF₀ : ContDiff ℝ (j : ℕ) F₀ := hF.of_le hj'
  have hF₁ : ContDiff ℝ (j : ℕ) F₁ := hplus.of_le hj'
  have hF₂ : ContDiff ℝ (j : ℕ) F₂ := hminus.of_le hj'
  unfold CoefficientRgDressedDispersionC3Deviation
  rw [hid, iteratedFDeriv_sub_apply (f := F₀ - F₁) (g := F₂) (x := k)
    (hF₀.sub hF₁).contDiffAt hF₂.contDiffAt,
    iteratedFDeriv_sub_apply (f := F₀) (g := F₁) (x := k) hF₀.contDiffAt hF₁.contDiffAt]
  calc
    _ ≤ (‖iteratedFDeriv ℝ j F₀ k‖ + ‖iteratedFDeriv ℝ j F₁ k‖) +
          ‖iteratedFDeriv ℝ j F₂ k‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (5 * coefficientRgLiquidWeightRatioDistance w ρ + C * ‖P.y‖) + C * ‖P.y‖ := by
      rw [← hnm]
      exact add_le_add (add_le_add (coefficientRgFixedZeroBareDeviation_le ρ w j k)
        (by simpa only [hnm] using hplusBound j hj k)) (hminusBound j hj k)
    _ = _ := by ring

end TiltedIsing.Impl.RG
