-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FullShellAnalytic
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsOrdinaryStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly

import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! # Analyticity of the ordinary shell multiplier on a history ball

The one-variable analyticity of the ordinary causal shell
(`criticalComplexOrdinaryPairing_analyticOnNhd_of_remainderBound`) is carried
over to an arbitrary complex normed parameter space. The parameter integral
over the compact annulus is written as a continuous linear functional of the
integrand in the Banach algebra `C(K, ℂ)`, and the integrand is an affine
expression composed with the analytic inversion of units. -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

/-- A parameter integral over a compact set of an affine-reciprocal integrand
is analytic at every parameter where the denominator does not vanish on the
set. -/
theorem analyticAt_setIntegral_div_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : Set ℂ} (hK : IsCompact K) {g₀ g₁ g₂ g₃ : ℂ → ℂ}
    (h₀ : Continuous g₀) (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃)
    {α β γ : E → ℂ} {x₀ : E} (hα : AnalyticAt ℂ α x₀) (hβ : AnalyticAt ℂ β x₀)
    (hγ : AnalyticAt ℂ γ x₀)
    (hne : ∀ q ∈ K, g₁ q + β x₀ * g₂ q + γ x₀ * g₃ q ≠ 0) :
    AnalyticAt ℂ (fun x => ∫ q in K, α x * g₀ q / (g₁ q + β x * g₂ q + γ x * g₃ q)) x₀ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : Measure K := volume.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : K → ℂ) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have : IsFiniteMeasure μ := ⟨by
    change volume.comap Subtype.val univ < ⊤
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    exact hK.measure_lt_top⟩
  let c (g : ℂ → ℂ) (hg : Continuous g) : C(K, ℂ) := ⟨fun x => g x, hg.comp continuous_subtype_val⟩
  let G₀ := c g₀ h₀
  let G₁ := c g₁ h₁
  let G₂ := c g₂ h₂
  let G₃ := c g₃ h₃
  let Den : E → C(K, ℂ) := fun x => G₁ + β x • G₂ + γ x • G₃
  have hDen : AnalyticAt ℂ Den x₀ :=
    ((analyticAt_const (v := G₁)).add (hβ.smul (analyticAt_const (v := G₂)))).add
      (hγ.smul (analyticAt_const (v := G₃)))
  have hDenApply (x : E) (q : K) : Den x q = g₁ q + β x * g₂ q + γ x * g₃ q := by
    simp [Den, G₁, G₂, G₃, c, smul_eq_mul]
  have hunit : IsUnit (Den x₀) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun q => by
      rw [hDenApply]; exact hne q q.2
  have hInv : AnalyticAt ℂ (fun x => Ring.inverse (Den x)) x₀ := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hDen
  let Φ : E → C(K, ℂ) := fun x => α x • (G₀ * Ring.inverse (Den x))
  have hΦ : AnalyticAt ℂ Φ x₀ := hα.smul (analyticAt_const.mul hInv)
  have hint (g : C(K, ℂ)) : Integrable g μ :=
    (BoundedContinuousFunction.mkOfCompact g).integrable μ
  let Ilin : C(K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ q, g q ∂μ
      map_add' := fun f g => integral_add (hint f) (hint g)
      map_smul' := fun a g => integral_smul a (g : K → ℂ) }
  let I : C(K, ℂ) →L[ℂ] ℂ := Ilin.mkContinuous (μ.real univ) fun g => by
    change ‖∫ q, g q ∂μ‖ ≤ μ.real univ * ‖g‖
    have h := (BoundedContinuousFunction.mkOfCompact g).norm_integral_le_mul_norm μ
    rwa [BoundedContinuousFunction.norm_mkOfCompact] at h
  have hIΦ : AnalyticAt ℂ (fun x => I (Φ x)) x₀ := I.analyticAt _ |>.comp hΦ
  refine hIΦ.congr ?_
  have hopen : ∀ᶠ x in 𝓝 x₀, IsUnit (Den x) :=
    hDen.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit)
  filter_upwards [hopen] with x hx
  change ∫ q, Φ x q ∂μ = _
  rw [← integral_subtype_comap hK.measurableSet]
  congr 1
  funext q
  have hq : (Ring.inverse (Den x)) q = (Den x q)⁻¹ := by
    rw [← hx.unit_spec, Ring.inverse_unit]
    apply eq_inv_of_mul_eq_one_left
    have h := DFunLike.congr_fun (Units.inv_mul hx.unit) q
    rw [ContinuousMap.mul_apply, ContinuousMap.one_apply, hx.unit_spec] at h
    exact h
  simp only [Φ, ContinuousMap.smul_apply, ContinuousMap.mul_apply, hq, hDenApply, smul_eq_mul]
  simp only [G₀, c, ContinuousMap.coe_mk]
  ring

/-- The ordinary shell pairing entries are analytic at every parameter of an
arbitrary complex normed space where the previous cumulative normalization
and the current ratio are analytic, the normalization is nonzero and the
ordinary denominator does not vanish on the adapted annulus. -/
theorem criticalComplexOrdinaryPairing_analyticAt_of_nonzeroDenominator
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg × (ℤ × ℤ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z z : E → ℂ) {x₀ : E} (hZ : AnalyticAt ℂ Z x₀) (hz : AnalyticAt ℂ z x₀)
    (hZ₀ : Z x₀ ≠ 0)
    (hden : ∀ w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      (1 + z x₀ * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q +
        (localDispersion D.shell w q - linearDispersion D.shell w q) / Z x₀ ≠ 0) :
    AnalyticAt ℂ (fun u => (sourceRGShellPairing D
      (fun w => jetWickAdaptedRunningMultiplier D k w
        (fun q => 1 + z u * (adaptedInfraredCutoff D k q : ℂ)) (Z u) (1 + z u) false)).value
          l m) x₀ := by
  classical
  change AnalyticAt ℂ (fun u => jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (jetWickAdaptedRunningMultiplier D k w
      (fun q => 1 + z u * (adaptedInfraredCutoff D k q : ℂ)) (Z u) (1 + z u) false))) l m) x₀
  by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let w := infraredLabelFlavor l.1.1
    let point (q : ℂ) : ℝ × ℝ := (q.re, q.im)
    let K := point ⁻¹' adaptedInfraredMomentumAnnulus D k
    have hp : Continuous point := Complex.continuous_re.prodMk Complex.continuous_im
    have hclosed : IsClosed K := by
      have he : Continuous (fun q => momentumNorm (D.A (point q))) :=
        (by fun_prop [momentumNorm] : Continuous momentumNorm).comp (D.A.continuous.comp hp)
      exact (isClosed_le continuous_const he).inter (isClosed_le he continuous_const)
    have hK : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) (jetWickAdaptedRadius D k)).of_isClosed_subset
        hclosed (fun q hq => mem_closedBall_zero_iff.mpr
          (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q hq))
    let cut (q : ℂ) := (adaptedInfraredShellCutoff D k (point q) : ℂ)
    let χ (q : ℂ) := (adaptedInfraredCutoff D k (point q) : ℂ)
    let L (q : ℂ) := linearDispersion D.shell w (point q)
    let Er (q : ℂ) := localDispersion D.shell w (point q) - L q
    let a (q : ℂ) :=
      jetShellPhase (jetBlackLabel w) q (jetShellSite (l.2 - m.2)) *
      (jetLegMultiplier (jetBlackLabel w) l.1.2 (point q) *
        jetLegMultiplier (jetWhiteLabel w) m.1.2 (point q) *
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ))
    have hχ₀ (j : ℕ) : Continuous (adaptedInfraredCutoff D j) := by
      unfold adaptedInfraredCutoff
      exact D.shell.chi_gevreyTwo.1.continuous.comp
        (D.A.continuous.comp (continuous_const_smul _))
    have hχ : Continuous χ := Complex.continuous_ofReal.comp ((hχ₀ k).comp hp)
    have hcut : Continuous cut :=
      Complex.continuous_ofReal.comp (((hχ₀ k).sub (hχ₀ (k + 1))).comp hp)
    have hL : Continuous L := (D.shell.differential w).continuous.comp hp
    have hE : Continuous Er :=
      ((D.shell.D_gevreyTwo.1.continuous.comp (continuous_const.add hp))).sub hL
    have ha : Continuous a := by
      simp only [a, jetShellPhase, jetLegMultiplier, Fin.prod_univ_two, jetMomentumCoordinate]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
      fun_prop
    have hInt := analyticAt_setIntegral_div_affine (g₀ := fun q => a q * cut q) (g₁ := L)
      (g₂ := fun q => χ q * L q) (g₃ := Er) (α := fun x => 1 + z x) (β := z)
      (γ := fun x => (Z x)⁻¹) hK (ha.mul hcut) hL (hχ.mul hL) hE
      (analyticAt_const.add hz) hz (hZ.inv hZ₀) (fun q hq => by
        have h0 := hden w (point q) hq
        convert h0 using 1
        simp only [L, Er, χ]
        rw [div_eq_mul_inv]
        ring)
    refine hInt.congr (Eventually.of_forall fun u => ?_)
    change (∫ q in K, (1 + z u) * (a q * cut q) /
      (L q + z u * (χ q * L q) + (Z u)⁻¹ * Er q)) = _
    calc
      _ = ∫ q in K, a q * ((1 + z u) * cut q / ((1 + z u * χ q) * L q + Er q / Z u)) := by
        congr 1
        funext q
        rw [div_eq_mul_inv (Er q)]
        ring
      _ = ∫ q, a q * ((1 + z u) * cut q / ((1 + z u * χ q) * L q + Er q / Z u)) := by
        rw [← integral_indicator hK.measurableSet]
        congr 1
        funext q
        by_cases hq : q ∈ K
        · exact indicator_of_mem hq _
        · rw [indicator_of_notMem hq]
          have hc : cut q = 0 := by
            by_contra hc
            exact hq (jetAdaptedShell_quotient_G3 D k (fun _ => 1)
              (by simpa [cut] using hc))
          simp [hc]
      _ = _ := by
        simp only [jetKernelOneStepShellPairing, ite_eq_left h, jetShellMultiplierJets]
        apply integral_congr_ae
        filter_upwards with q
        simp only [w, a, cut, χ, L, Er, point, jetWickAdaptedRunningMultiplier,
          Bool.false_eq_true, ite_false, jetShellInverseDensity, one_mul]
        ring
  · simp only [jetKernelOneStepShellPairing, ite_eq_right h]
    exact analyticAt_const

/-- Each ratio coordinate of a restricted physical prefix is analytic in the
history and bounded by its norm. -/
theorem physicalShellRatio_ordinaryLimitPrefix_analytic {j : ℕ} (k i : ℕ) (H : Hist j) :
    AnalyticAt ℂ (fun H' : Hist j => physicalShellRatio (ordinaryLimitPrefix H' k) i) H ∧
      ‖physicalShellRatio (ordinaryLimitPrefix H k) i‖ ≤ ‖H‖ := by
  by_cases hi : i ≤ k
  · by_cases hj : i < j + 1
    · have he (H' : Hist j) : physicalShellRatio (ordinaryLimitPrefix H' k) i =
          (H' ⟨i, hj⟩).2 := by
        simp [physicalShellRatio, ordinaryLimitPrefix, hi, hj]
      simp only [he]
      refine ⟨((ContinuousLinearMap.snd ℂ JetFlowLocalVector ℂ).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (j + 1) =>
          JetFlowLocalVector × ℂ) ⟨i, hj⟩)).analyticAt H, ?_⟩
      exact (norm_snd_le _).trans (norm_le_pi_norm H _)
    · have he (H' : Hist j) : physicalShellRatio (ordinaryLimitPrefix H' k) i = 0 := by
        simp [physicalShellRatio, ordinaryLimitPrefix, hi, hj]
      simp only [he, norm_zero]
      exact ⟨analyticAt_const, norm_nonneg _⟩
  · have he (H' : Hist j) : physicalShellRatio (ordinaryLimitPrefix H' k) i = 0 := by
      simp [physicalShellRatio, hi]
    simp only [he, norm_zero]
    exact ⟨analyticAt_const, norm_nonneg _⟩

/-- The quadratic dispersion remainder on the adapted annuli: the remainder
bound of `physical_ordinaryLimitPair_analyticOnNhd` holds for some constant;
only its smallness against `dStar` is a condition on the instance. -/
theorem adaptedDispersionRemainder_bound (D : AdaptedInfraredCutoffData) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
        B * infraredScale D.shell k ^ 2 := by
  obtain ⟨C, hC, hquad⟩ := localDispersion_sub_linear_uniform_quadratic D.shell
  let R := ‖jetAdaptedMomentumInverse D‖ * 2
  refine ⟨C * R ^ 2, by positivity, ?_⟩
  intro k w q hq
  have hn : momentumNorm q ≤ R * infraredScale D.shell k := by
    have h := jetShell_adaptedAnnulus_le_lowRadius D le_rfl (⟨q.1, q.2⟩ : ℂ) (by simpa using hq)
    have he : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      rfl
    rw [he]
    linarith [h]
  calc
    _ ≤ C * momentumNorm q ^ 2 := hquad w q
    _ ≤ C * (R * infraredScale D.shell k) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2) hC.le
    _ = C * R ^ 2 * infraredScale D.shell k ^ 2 := by ring

/-- Pointwise core: at a history of norm at most one half whose ordinary
denominators do not vanish on the adapted annuli, every entry of the moving
shell pairing of the restricted prefix is analytic in the history. -/
theorem physical_ordinaryLimitPair_analyticAt (A : AdaptedInfraredCutoffData) {j : ℕ}
    (H : Hist j) (hH : ‖H‖ ≤ 1 / 2) (k : ℕ)
    (hden : ∀ w q, q ∈ adaptedInfraredMomentumAnnulus (physicalNativeShellChart A) k →
      let z := physicalShellRatio (ordinaryLimitPrefix H k)
      (1 + z k * (adaptedInfraredCutoff (physicalNativeShellChart A) k q : ℂ)) *
          linearDispersion (physicalNativeShellChart A).shell w q +
        (localDispersion (physicalNativeShellChart A).shell w q -
          linearDispersion (physicalNativeShellChart A).shell w q) /
            criticalComplexCumulativeNormalization z (k - 1) ≠ 0)
    (l m : JetLeg × (ℤ × ℤ)) :
    AnalyticAt ℂ
      (fun H' => ((physicalKernelChart A false).pair (ordinaryLimitPrefix H' k)).value l m) H := by
  let D := physicalNativeShellChart A
  let z : Hist j → ℕ → ℂ := fun H' => physicalShellRatio (ordinaryLimitPrefix H' k)
  have hza (i : ℕ) : AnalyticAt ℂ (fun H' => z H' i) H :=
    (physicalShellRatio_ordinaryLimitPrefix_analytic k i H).1
  have hzb : ∀ i, ‖z H i‖ ≤ 1 / 2 := fun i =>
    (physicalShellRatio_ordinaryLimitPrefix_analytic k i H).2.trans hH
  have hZa : ∀ n, AnalyticAt ℂ (fun H' => criticalComplexCumulativeNormalization (z H') n) H := by
    intro n
    induction n with
    | zero => exact analyticAt_const
    | succ n ih => exact ih.mul (analyticAt_const.add (hza (n + 1)))
  have hZ₀ := (criticalComplexShell_ratio_le_gain D (z H) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hzb k).1
  exact criticalComplexOrdinaryPairing_analyticAt_of_nonzeroDenominator D k l m
    (fun H' => criticalComplexCumulativeNormalization (z H') (k - 1)) (fun H' => z H' k)
    (hZa _) (hza k) (norm_pos_iff.mp hZ₀) hden

/-- `hMultiplierAnalytic` of item 6 at the physical Taylor chart: every entry
of the actual moving shell pairing of every restricted prefix is analytic on
any set of histories of norm at most one half. The dispersion remainder bound
is the premise of the one-variable theorem
`criticalComplexOrdinaryPairing_analyticOnNhd_of_remainderBound`. -/
theorem physical_ordinaryLimitPair_analyticOnNhd (A : AdaptedInfraredCutoffData) {B : ℝ}
    (hB : 0 ≤ B) (hsmall : B * (physicalNativeShellChart A).shell.dStar.val ≤ 1 / 8)
    (hE : ∀ k w q, q ∈ adaptedInfraredMomentumAnnulus (physicalNativeShellChart A) k →
      ‖localDispersion (physicalNativeShellChart A).shell w q -
          linearDispersion (physicalNativeShellChart A).shell w q‖ ≤
        B * infraredScale (physicalNativeShellChart A).shell k ^ 2)
    {j : ℕ} (U : Set (Hist j)) (hU : ∀ H' ∈ U, ‖H'‖ ≤ 1 / 2) (k : ℕ)
    (l m : JetLeg × (ℤ × ℤ)) :
    AnalyticOnNhd ℂ
      (fun H' => ((physicalKernelChart A false).pair (ordinaryLimitPrefix H' k)).value l m) U :=
  fun H hH => physical_ordinaryLimitPair_analyticAt A H (hU H hH) k
    (fun w q hq => criticalComplexOrdinaryDenominator_ne_zero_of_remainderBound
      (physicalNativeShellChart A) _ hB hsmall
      (fun i => (physicalShellRatio_ordinaryLimitPrefix_analytic k i H).2.trans (hU H hH))
      k w q hq (hE k w q hq)) l m

/-- `hMultiplierAnalytic` in the exact form of item 6: the wide history ball
about a centre of norm at most `ε`, with `(1 + rWide) ε ≤ 1 / 2`. -/
theorem physical_hMultiplierAnalytic (A : AdaptedInfraredCutoffData) {B : ℝ}
    (hB : 0 ≤ B) (hsmall : B * (physicalNativeShellChart A).shell.dStar.val ≤ 1 / 8)
    (hE : ∀ k w q, q ∈ adaptedInfraredMomentumAnnulus (physicalNativeShellChart A) k →
      ‖localDispersion (physicalNativeShellChart A).shell w q -
          linearDispersion (physicalNativeShellChart A).shell w q‖ ≤
        B * infraredScale (physicalNativeShellChart A).shell k ^ 2)
    {ε rWide : ℝ} (hcap : (1 + rWide) * ε ≤ 1 / 2) {j : ℕ} (H : Hist j) (hH : ‖H‖ ≤ ε) :
    ∀ k ≤ j, ∀ l m, AnalyticOnNhd ℂ
      (fun H' => ((physicalKernelChart A false).pair (ordinaryLimitPrefix H' k)).value l m)
      (ball H (ε * rWide)) := by
  intro k _ l m
  refine physical_ordinaryLimitPair_analyticOnNhd A hB hsmall hE _ (fun H' hH' => ?_) k l m
  have h1 : ‖H'‖ ≤ ‖H‖ + ‖H' - H‖ := by
    simpa using norm_add_le H (H' - H)
  have h2 : ‖H' - H‖ < ε * rWide := by simpa [dist_eq_norm] using hH'
  nlinarith

end TiltedIsing.Impl.RG.Packet3
