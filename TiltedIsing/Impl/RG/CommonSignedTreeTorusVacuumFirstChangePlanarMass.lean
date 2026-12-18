-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilSpectralMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import Mathlib.Tactic

/-! # Normalized planar spectral mass of the complete native stencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal InnerProductSpace

private theorem eq_of_momentum_period_in_square {k p : ℝ} (m : ℤ)
    (hk : k ∈ Set.Icc (-Real.pi) Real.pi) (hp : p ∈ Set.Ioo (-Real.pi) Real.pi)
    (he : k = p + 2 * Real.pi * (m : ℝ)) : k = p := by
  by_cases h : m = 0
  · simpa [h] using he
  have hm : m ≤ -1 ∨ 1 ≤ m := by omega
  rcases hm with hneg | hpos
  · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast hneg
    have hl := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hk.1,hp.2]
  · have h' : 1 ≤ (m : ℝ) := by exact_mod_cast hpos
    have hl := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hk.2,hp.1]

/-- A multiplier of height at most two confined to the two chart
balls has normalized planar mass at most 16 R²/(2π)².
The chart balls fit strictly inside the momentum square. -/
theorem vacuumFirstChange_planarMass_le_of_chartSupport
    (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (p : Fin 2 → ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hinside : ∀ v, ‖p v‖ + R < Real.pi)
    (hbound : ∀ k, ‖f k‖ ≤ 2)
    (hzero : ∀ k, (∀ v, R < momentumNorm (physicalTorusChartDifference k (p v))) → f k = 0) :
    Integrable f fatPatternMomentumMeasure ∧
      (∫ k, ‖f k‖ ∂fatPatternMomentumMeasure) ≤ 16 * R^2 / (2*Real.pi)^2 := by
  classical
  let μ := fatPatternMomentumMeasure
  let Q (v : Fin 2) := Set.Icc ((p v).1-R) ((p v).1+R) ×ˢ Set.Icc ((p v).2-R) ((p v).2+R)
  have hQ (v : Fin 2) : MeasurableSet (Q v) := measurableSet_Icc.prod measurableSet_Icc
  have hqi (k : ℝ × ℝ) (hk : k ∈ momentumSquare) (v : Fin 2)
      (h : momentumNorm (physicalTorusChartDifference k (p v)) ≤ R) : k ∈ Q v := by
    let d := physicalTorusChartDifference k (p v)
    have h₁ : |d.1| ≤ R := (show |d.1| ≤ ‖d‖ by
      simpa only [Real.norm_eq_abs,Prod.norm_def] using le_max_left ‖d.1‖ ‖d.2‖).trans
        ((momentumProductNorm_le d).trans h)
    have h₂ : |d.2| ≤ R := (show |d.2| ≤ ‖d‖ by
      simpa only [Real.norm_eq_abs,Prod.norm_def] using le_max_right ‖d.1‖ ‖d.2‖).trans
        ((momentumProductNorm_le d).trans h)
    have hp₁ : |(p v).1| ≤ ‖p v‖ := by
      simpa only [Real.norm_eq_abs,Prod.norm_def] using le_max_left ‖(p v).1‖ ‖(p v).2‖
    have hp₂ : |(p v).2| ≤ ‖p v‖ := by
      simpa only [Real.norm_eq_abs,Prod.norm_def] using le_max_right ‖(p v).1‖ ‖(p v).2‖
    obtain ⟨l,m,he⟩ := physicalTorusChartDifference_reconstruct_shell k (p v)
    have he₁ : k.1 = (p v).1 + d.1 + 2 * Real.pi * (l : ℝ) := congrArg Prod.fst he
    have he₂ : k.2 = (p v).2 + d.2 + 2 * Real.pi * (m : ℝ) := congrArg Prod.snd he
    have hh₁ := eq_of_momentum_period_in_square l hk.1 (p := (p v).1 + d.1) (by
      obtain ⟨hpl,hpu⟩ := abs_le.mp hp₁
      obtain ⟨hdl,hdu⟩ := abs_le.mp h₁
      exact ⟨by linarith [hinside v],by linarith [hinside v]⟩) he₁
    have hh₂ := eq_of_momentum_period_in_square m hk.2 (p := (p v).2 + d.2) (by
      obtain ⟨hpl,hpu⟩ := abs_le.mp hp₂
      obtain ⟨hdl,hdu⟩ := abs_le.mp h₂
      exact ⟨by linarith [hinside v],by linarith [hinside v]⟩) he₂
    exact ⟨by rw [hh₁]; have := abs_le.mp h₁; constructor <;> linarith [this.1,this.2],
      by rw [hh₂]; have := abs_le.mp h₂; constructor <;> linarith [this.1,this.2]⟩
  have hμae : ∀ᵐ k ∂μ, k ∈ momentumSquare := by
    unfold μ fatPatternMomentumMeasure
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)) _
  have hfi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 2 (Filter.Eventually.of_forall hbound)
  let g (v : Fin 2) := (Q v).indicator (fun _ => (2 : ℝ))
  have hgi (v : Fin 2) : Integrable (g v) μ :=
    (integrable_const _).indicator (hQ v)
  have hmajor : (fun k => ‖f k‖) ≤ᵐ[μ] (g 0 + g 1) := by
    filter_upwards [hμae] with k hk
    have hg (v : Fin 2) : 0 ≤ g v k := Set.indicator_nonneg (fun _ _ => by norm_num) _
    by_cases h0 : k ∈ Q 0
    · have h0' : g 0 k = 2 := Set.indicator_of_mem h0 _
      simpa only [Pi.add_apply,h0'] using (hbound k).trans (le_add_of_nonneg_right (hg 1))
    by_cases h1 : k ∈ Q 1
    · have h1' : g 1 k = 2 := Set.indicator_of_mem h1 _
      simpa only [Pi.add_apply,h1'] using (hbound k).trans (le_add_of_nonneg_left (hg 0))
    have hz := hzero k (fun v => lt_of_not_ge (fun h => by
      fin_cases v
      · exact h0 (hqi k hk 0 h)
      · exact h1 (hqi k hk 1 h)))
    simpa only [hz,norm_zero,Pi.add_apply] using add_nonneg (hg 0) (hg 1)
  refine ⟨hfi,(integral_mono_ae hfi.norm ((hgi 0).add (hgi 1)) hmajor).trans ?_⟩
  change (∫ k, g 0 k + g 1 k ∂μ) ≤ _
  rw [integral_add (hgi 0) (hgi 1)]
  have hmass (v : Fin 2) : (∫ k, g v k ∂μ) ≤ ((2*Real.pi)^2)⁻¹ * (8 * R^2) := by
    rw [show (∫ k, g v k ∂μ) = μ.real (Q v) * 2 from integral_indicator_const _ (hQ v)]
    have hp : 0 ≤ (((2*Real.pi)^2)⁻¹ : ℝ) := by positivity
    have hvolume : (volume.prod volume) (Q v) = ENNReal.ofReal (2*R) * ENNReal.ofReal (2*R) := by
      dsimp only [Q]
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        show (p v).1 + R - ((p v).1 - R) = 2*R by ring,
        show (p v).2 + R - ((p v).2 - R) = 2*R by ring]
    have hle : μ (Q v) ≤ ENNReal.ofReal ((2*Real.pi)^2)⁻¹ * (volume.prod volume) (Q v) := by
      dsimp only [μ]
      rw [fatPatternMomentumMeasure, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hQ v)]
      have hsub : (volume.prod volume) (Q v ∩ momentumSquare) ≤ (volume.prod volume) (Q v) :=
        measure_mono Set.inter_subset_left
      exact mul_le_mul' le_rfl hsub
    rw [hvolume] at hle
    have hfin : ENNReal.ofReal ((2*Real.pi)^2)⁻¹ * (ENNReal.ofReal (2*R) * ENNReal.ofReal (2*R)) ≠ ⊤ := by
      finiteness
    have hr := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*R)] at hr
    change (μ (Q v)).toReal * 2 ≤ _
    calc
      _ ≤ (((2*Real.pi)^2)⁻¹ : ℝ) * (2*R * (2*R)) * 2 :=
        mul_le_mul_of_nonneg_right hr (by norm_num)
      _ = _ := by ring
  refine (add_le_add (hmass 0) (hmass 1)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

/-- The named planar covariance has the complete patch-row budget at either
absorbed cutoff. The small square-normalized Fourier mass supplies both
Gram factors, with no dependence on the lift or the twist. -/
theorem physicalVacuumFirstChange_planarLeftStencil_gram_of_chartBounds
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O) (j : Fin 2)
    (w : LiquidHoneycombWeights) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (hμ : (sourceFastSetup S.family S.member).mu = kasteleynSymbol w)
    {r₀ : ℝ} (hr₀ : r₀ < Real.pi)
    (hcont : ∀ v, Continuous (physicalTorusUVLocalCorrection
      (sourceFastSetup S.family S.member) O j v))
    (hzero : ∀ v k, r₀ < momentumNorm k →
      physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j v k = 0)
    (hsum : ∀ v, Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation
      (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j v) (x.1,x.2)‖))
    (I E R : ℝ) (hI : 0 < I) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (hScale : Real.sqrt 2 * I * O.shell.dStar.val ≤ R)
    (hPlus : momentumNorm (physicalTorusChartDifference (liquidRootPlus w) (O.shell.p 0)) ≤ R)
    (hMinus : momentumNorm (physicalTorusChartDifference (liquidRootMinus w) (O.shell.p 1)) ≤ R)
    (hinside : ∀ v, ‖O.shell.p v‖ + R < Real.pi) :
    let μ := fatPatternMomentumMeasure
    let B := 16 * R^2 / (2*Real.pi)^2
    ∃ U W : HexCoord → Lp ℂ 2 μ,
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ (∀ z, ‖W z‖ ≤ Real.sqrt B) ∧
      ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ := by
  intro μ B
  let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  let phase (z : HexCoord) (k : ℝ × ℝ) :=
    Complex.exp (-Complex.I * (momentumPairing k (z.1,z.2) : ℂ))
  obtain ⟨hf,hFourier⟩ := nativeLatticeRow_fourier_of_decay S.family S.member O hO j hr₀ hcont hzero hsum
  have hEq : (fun k => ∑' z, f z * phase z k) = m := funext hFourier
  have hp (z : HexCoord) (k : ℝ × ℝ) : ‖phase z k‖ = 1 := by
    unfold phase
    rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg]
    exact Complex.norm_exp_I_mul_ofReal _
  have hcm : Continuous m := by
    rw [← hEq]
    exact continuous_tsum (fun z => by dsimp only [phase]; fun_prop [momentumPairing]) hf
      (fun z k => by rw [norm_mul,hp,mul_one])
  have hm : Integrable m μ := by
    apply Integrable.of_bound hcm.aestronglyMeasurable (∑' z, ‖f z‖)
    filter_upwards [] with k
    rw [← hEq]
    have hn : Summable (fun z => ‖f z * phase z k‖) := by
      simpa only [norm_mul,hp,mul_one] using hf
    simpa only [norm_mul,hp,mul_one] using norm_tsum_le_tsum_norm hn
  have hcw : Continuous (kasteleynSymbol w) := by fun_prop [kasteleynSymbol]
  obtain ⟨hr, hmass⟩ := vacuumFirstChange_planarMass_le_of_chartSupport
    (fun k => kasteleynSymbol w k * m k - 1) ((hcw.mul hcm).sub continuous_const)
    O.shell.p R hR hinside (by
      rw [← hμ]
      exact (physicalVacuumFirstChange_stencilRemainder_support_and_bound
        S.family S.member O hO I E hI hE hmap hderiv hcapD hcapJ j).1) (by
      rw [← hμ]
      intro k hk
      obtain ⟨hN,hL⟩ := physicalVacuumFirstChange_stencilRemainder_chartSupport
        S.family S.member O w hμ I R hI hmap hScale hPlus hMinus j k hk
      exact (physicalVacuumFirstChange_stencilRemainder_support_and_bound
        S.family S.member O hO I E hI hE hmap hderiv hcapD hcapJ j).2 k hN hL)
  exact physicalVacuumFirstChange_planarLeftStencil_gram_of_spectralMass
    S O hO j w hy₀ hy₁ hy₂ hr₀ hcont hzero hsum B hm hr hmass

end TiltedIsing.Impl.RG.Packet3

