-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVScalar
public import TiltedIsing.Impl.Transfer.LastModeMovingReciprocalGrid
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKinetic
import Mathlib.Tactic

/-! # Reciprocal-grid comparison for the complex UV determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann MeasureTheory Set Transfer Weak51
open scoped ContDiff Topology

noncomputable section

private theorem nativeUVJetCorrection_support
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2) :
    Function.support (physicalT3NativeUVJetCorrection O P w) ⊆
      {q | O.shell.dStar.val / 4 ≤ momentumNorm (O.A q) ∧
        momentumNorm (O.A q) ≤ 2 * O.shell.dStar.val} := by
  intro q hq
  apply cutoffDifference_window O (0 : Fin 2)
  intro he
  have he' : adaptedInfraredCutoff O 0 q = nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q :=
    by simpa using he
  exact hq (by simp [physicalT3NativeUVJetCorrection, he'])

private theorem nativeUVJetCorrection_zero_of_outside
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2) (q : ℝ × ℝ)
    (hq : 2 * ‖O.A.symm.toContinuousLinearMap‖ * O.shell.dStar.val < ‖q‖) :
    physicalT3NativeUVJetCorrection O P w q = 0 := by
  have hχ := (lastMode_adaptedCutoff_bounds O 0 q).2.2 (by
    simpa only [infraredScale, pow_zero, div_one] using hq)
  have hν : nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q = 0 := by
    by_contra hν
    exact zero_ne_one (hχ.symm.trans (movingNativeChart_outer_plateau O 0 q hν))
  simp [physicalT3NativeUVJetCorrection, hχ, hν]

/-- The free UV correction is globally smooth, including at the zeros
of the planar dispersion. Its cutoff difference vanishes on a
neighbourhood of every zero. -/
theorem physicalT3_nativeUVJetCorrection_contDiff
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2) :
    ContDiff ℝ ∞ (physicalT3NativeUVJetCorrection O P w) := by
  let s := O.shell.dStar.val
  let U := {q | s / 4 ≤ momentumNorm (O.A q) ∧ momentumNorm (O.A q) ≤ 2 * s}
  let χ := adaptedInfraredCutoff O 0
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) 0
  let D := localDispersion O.shell w
  let a (q : ℝ × ℝ) := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
  have hχ : ContDiff ℝ ∞ χ :=
    O.shell.chi_gevreyTwo.1.comp (O.A.contDiff.comp (contDiff_id.const_smul _))
  have hν : ContDiff ℝ ∞ ν := (nativeAdaptedInfraredCutoff_spec _ _).1
  have hD : ContDiff ℝ ∞ D := O.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  have hplus : ContDiff ℝ ∞ (physicalDispersionJetPlus P) := by
    have hf : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (contDiff_const.add (contDiff_const.mul hf)).add (contDiff_const.mul hg)
  have ha : ContDiff ℝ ∞ a := by
    by_cases hw : w = 0
    · simpa only [a, hw, ite_true] using hplus
    · have hm : ContDiff ℝ ∞ (physicalDispersionJetMinus P) :=
        Complex.conjCLE.contDiff.comp (hplus.comp contDiff_neg)
      simpa only [a, hw, ite_false] using hm
  have hcont : Continuous (fun q : ℝ × ℝ => momentumNorm (O.A q)) := by
    fun_prop [momentumNorm]
  have hclosed : IsClosed U :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ U
  · have hqnorm : ‖q‖ ≤ 2 * s * ‖O.A.symm.toContinuousLinearMap‖ := calc
      ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * (2 * s) :=
        mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans hq.2) (norm_nonneg _)
      _ = _ := mul_comm _ _
    have hq₀ : q ≠ 0 := by
      intro h
      have hlo := hq.1
      rw [h, map_zero] at hlo
      have hpos : 0 < s / 4 := div_pos O.shell.dStar.property (by norm_num)
      exact hpos.not_ge (by simpa [momentumNorm] using hlo)
    have hrad := O.adapted_chart_margin.trans_le (by fin_cases w <;> simp :
      min (shellLocalRadius O.shell.toShellDispersionData 0)
        (shellLocalRadius O.shell.toShellDispersionData 1) ≤
          shellLocalRadius O.shell.toShellDispersionData w)
    have hball : q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius O.shell.toShellDispersionData w) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hqnorm.trans_lt hrad
    obtain ⟨_, hc, hlow⟩ := shellLocalRadius_spec O.shell.toShellDispersionData w
    have hne : D q ≠ 0 := norm_pos_iff.mp ((mul_pos hc ((norm_pos_iff.mpr hq₀).trans_le
      (momentumProductNorm_le q))).trans_le (hlow q hball).1)
    have hinv : ContDiffAt ℂ ∞ (fun z : ℂ => z⁻¹) (D q) := contDiffAt_inv ℂ hne
    change ContDiffAt ℝ ∞ (fun x => ((χ x - ν x : ℝ) : ℂ) / D x * a x) q
    simp only [div_eq_mul_inv]
    exact ((Complex.ofRealCLM.contDiff.comp (hχ.sub hν)).contDiffAt.mul
      ((hinv.restrict_scalars ℝ).comp q hD.contDiffAt)).mul ha.contDiffAt
  · have hnear : ∀ᶠ x in 𝓝 q, x ∉ U := hclosed.isOpen_compl.mem_nhds hq
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hnear.mono fun x hx =>
      Function.notMem_support.mp (fun hs => hx (nativeUVJetCorrection_support O P w hs)))

private theorem nativeUVJetCorrection_iteratedFDeriv_bounded
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2) (n : ℕ) :
    ∃ M : ℝ, ∀ q, ‖iteratedFDeriv ℝ n (physicalT3NativeUVJetCorrection O P w) q‖ ≤ M := by
  let R := 2 * ‖O.A.symm.toContinuousLinearMap‖ * O.shell.dStar.val
  let f := physicalT3NativeUVJetCorrection O P w
  have hf : ContDiff ℝ ∞ f := physicalT3_nativeUVJetCorrection_contDiff O P w
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousOn
  refine ⟨max 0 M, fun q => ?_⟩
  by_cases hq : ‖q‖ ≤ R
  · exact (hM q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)).trans (le_max_right ..)
  · have hnear : ∀ᶠ x in 𝓝 q, R < ‖x‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hq)
    have he : f =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) :=
      hnear.mono (nativeUVJetCorrection_zero_of_outside O P w)
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    simp

/-- The UV compensation density is the sum of the two complex logarithm
integrals with the reciprocal-cell volume normalization. -/
@[expose] def physicalT3NativeUVJetDensity
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ((2 * Real.pi)^2 : ℝ)⁻¹ *
    ∑ w : Fin 2, ∫ k : FourierTorus, Complex.log (1 + physicalT3NativeUVJetCorrection O P w
      (lastModeCenteredMomentum (k - rgFourierProjection (O.shell.p w))))

/-- Third-order reciprocal-cell quadrature for the actual complex UV
determinant. A common planar jet bound gives one constant before the
chart, torus, grid enumeration and twist. -/
theorem physicalT3_nativeUVJetGridError_le_of_planarJets
    (H B : ℝ) (hH : 0 < H) (hB : 0 < B) :
    ∃ C > 0, ∀ (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup),
      (∀ w q, ‖physicalT3NativeUVJetCorrection O P w q‖ ≤ 1/2) →
      (∀ w (n : ℕ), 1 ≤ n → n ≤ 3 → ∀ q,
        ‖iteratedFDeriv ℝ n (fun x => (2 : ℂ) * physicalT3NativeUVJetCorrection O P w x) q‖ ≤ B^n) →
      ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist),
      sourceFastSetup S.family S.member = P →
      O.shell.p = physicalDispersionPointCoordinates P →
      adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff P →
      ‖(∑ i, Complex.log (physicalTorusUVJetFactor G S O 0 i)) -
        (rgTorusVolume T : ℂ) * physicalT3NativeUVJetDensity O P‖ ≤ C / (T.scale : ℝ) := by
  obtain ⟨c, hc, hquad⟩ := physicalT3_nativeSmoothLog_gridError_le
  let d := min (Real.pi / (3 * H)) Real.pi
  let L := 2 * Real.pi * H
  let C := c * B^3 * (L^3 * ((Real.pi + (L+d))/d)^2)
  have hd : 0 < d := lt_min (div_pos Real.pi_pos (by positivity)) Real.pi_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro O P hSmall hJets T hShape hN G S hP hp hχ
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let grid := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
  let f w k := Complex.log (1 + physicalT3NativeUVJetCorrection O P w
    (lastModeCenteredMomentum (k - rgFourierProjection (O.shell.p w))))
  let V : ℝ := rgTorusVolume T
  let pref : ℝ := V / (2 * Real.pi)^2
  have hOne : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hEach (w : Fin 2) :
      ‖(∑ k ∈ grid, f w k) - (pref : ℂ) * ∫ k : FourierTorus, f w k‖ ≤
        C * ((1/2 : ℝ) / T.scale) := by
    let p := O.shell.p w
    let R := 2 * ‖O.A.symm.toContinuousLinearMap‖ * O.shell.dStar.val
    have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) O.shell.dStar.property.le
    have hRπ : R < Real.pi := lastMode_adaptedCutoff_radius_lt_pi O
    let g (q : ℝ × ℝ) := (2 : ℂ) * physicalT3NativeUVJetCorrection O P w q
    let χ (k : FourierTorus) := g (lastModeCenteredMomentum (k - rgFourierProjection p))
    have hg : ContDiff ℝ ∞ g := contDiff_const.mul (physicalT3_nativeUVJetCorrection_contDiff O P w)
    have hzero (q : ℝ × ℝ) (hq : R < ‖q‖) : g q = 0 := by
      simp [g, nativeUVJetCorrection_zero_of_outside O P w q hq]
    let K (n : ℕ) := if 1 ≤ n ∧ n ≤ 3 then B^n else
      2 * Classical.choose (nativeUVJetCorrection_iteratedFDeriv_bounded O P w n)
    have hK (n : ℕ) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ n g q‖ ≤ K n := by
      by_cases hn : 1 ≤ n ∧ n ≤ 3
      · rw [show K n = B^n from ite_eq_left hn]
        exact hJets w n hn.1 hn.2 q
      · have hf := physicalT3_nativeUVJetCorrection_contDiff O P w
        dsimp only [g]
        rw [show (fun q => (2 : ℂ) * physicalT3NativeUVJetCorrection O P w q) =
          (fun q => (2 : ℂ) • physicalT3NativeUVJetCorrection O P w q) by rfl,
          iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul]
        simp only [K, hn, ite_false, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (Classical.choose_spec
          (nativeUVJetCorrection_iteratedFDeriv_bounded O P w n) q) (by norm_num)
    have hK₀ (n : ℕ) : 0 ≤ K n := (norm_nonneg _).trans (hK n 0)
    have hχeq : χ ∘ rgFourierProjection = fun x => g (physicalTorusChartDifference x p) := by
      funext x
      simp only [Function.comp_apply, χ, lastModeCenteredMomentum_projection_sub]
    obtain ⟨hsm, hjets⟩ := lastMode_periodicCutoff_jets g hg p hR hRπ hzero K hK₀ hK
    rw [← hχeq] at hsm hjets
    have hχnorm (k : FourierTorus) : ‖χ k‖ ≤ 1 := by
      dsimp only [χ, g]
      rw [norm_mul, Complex.norm_ofNat]
      linarith [hSmall w (lastModeCenteredMomentum (k - rgFourierProjection p))]
    have hχsupport (k : FourierTorus) (hk : Real.pi * 1 < dist k (rgFourierProjection p)) :
        χ k = 0 := by
      apply hzero
      rw [lastModeCenteredMomentum_norm_sub]
      linarith
    have h := hquad (rgKasteleynModeTorus T) (by rwa [rgKasteleynModeTorus_shapeNorm])
      hH hN (rgKasteleynModeShift T G.twist) (rgFourierProjection p)
      Real.pi_pos.le (by norm_num : (0 : ℝ) < 1) hB (by norm_num : (0 : ℝ) < 1)
      (by change (1 : ℝ) ≤ (T.scale : ℝ) * 1; simpa only [mul_one] using hOne)
      χ (hsm.of_le (by simp)) hχnorm hχsupport
      (fun n hn hle q => by simpa only [K, and_true, hn, hle, ite_true, div_one] using hjets n q)
      (1/2 : ℂ) (by norm_num)
    have hf (k : FourierTorus) : Complex.log (1 + (1/2 : ℂ) * χ k) = f w k := by
      dsimp only [χ, g, f, p]
      congr 2
      ring
    have hV : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
      rgKasteleynModeBasis_volume T.basis
    change ‖(∑ k ∈ grid, Complex.log (1 + (1/2 : ℂ) * χ k)) -
      (((rgTorusVolume (rgKasteleynModeTorus T) : ℝ) / (2 * Real.pi)^2 : ℝ) : ℂ) *
        ∫ k : FourierTorus, Complex.log (1 + (1/2 : ℂ) * χ k)‖ ≤
      c * B^3 * (L^3 * ((Real.pi + (L+d)/1)/d)^2) *
        (‖(1/2 : ℂ)‖ / ((T.scale : ℝ) * 1)) at h
    simpa only [hf, hV, div_one, mul_one, Complex.norm_div, norm_one, Complex.norm_ofNat] using h
  have hsum : (∑ i, Complex.log (physicalTorusUVJetFactor G S O 0 i)) =
      ∑ w : Fin 2, ∑ k ∈ grid, f w k := by
    let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let l w x := Complex.log (1 + physicalT3NativeUVJetCorrection O P w x)
    calc
      _ = ∑ i, l (G.grid i).1 (q i) := Finset.sum_congr rfl fun i _ => by
        rw [physicalT3_nativeUVJetFactor_eq_planar_of_chart G S O
          (by rw [hP]; exact hp) (by rw [hP]; exact hχ) i]
        rw [hP]
      _ = ∑ a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T),
          l a.1 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) a) :=
        Equiv.sum_comp G.grid (fun a => l a.1
          (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) a))
      _ = _ := lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T G.twist O.shell.p l
  rw [hsum]
  have hvac : (rgTorusVolume T : ℂ) * physicalT3NativeUVJetDensity O P =
      ∑ w : Fin 2, (pref : ℂ) * ∫ k : FourierTorus, f w k := by
    simp only [physicalT3NativeUVJetDensity, f, ← Finset.mul_sum, pref, V,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]
  rw [hvac, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => hEach w).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- A fixed pair of outer chart and physical dispersion admits the UV
determinant estimate on all shifted grids. The derivative bound comes
from compact support of the planar correction. -/
theorem physicalT3_nativeUVJetGridError_le_of_chartBounds
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (H I M : ℝ)
    (hH : 0 < H) (hI : 0 < I) (hM : 0 ≤ M)
    (hs : P.s0 = O.shell.dStar)
    (hInv : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hHess : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ M)
    (hcapD : M * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (hy : physicalChartParameterNorm P.y ≤ O.shell.dStar.val) :
    ∃ C > 0, ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist),
      sourceFastSetup S.family S.member = P →
      O.shell.p = physicalDispersionPointCoordinates P →
      adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff P →
      (∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2) ∧
      ‖(∑ i, Complex.log (physicalTorusUVJetFactor G S O 0 i)) -
        (rgTorusVolume T : ℂ) * physicalT3NativeUVJetDensity O P‖ ≤ C / (T.scale : ℝ) := by
  choose A hA using nativeUVJetCorrection_iteratedFDeriv_bounded O P
  let wgt (w : Fin 2) (n : ℕ) := max 0 (2 * A w n)
  let B := 1 + ∑ w : Fin 2, ∑ n ∈ Finset.range 4, wgt w n
  have hwgt (w n) : 0 ≤ wgt w n := le_max_left _ _
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun n _ => hwgt w n)
  have hJets (w : Fin 2) (n : ℕ) (hn : 1 ≤ n) (hn₃ : n ≤ 3) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (fun x => (2 : ℂ) * physicalT3NativeUVJetCorrection O P w x) q‖ ≤ B^n := by
    have hf := physicalT3_nativeUVJetCorrection_contDiff O P w
    change ‖iteratedFDeriv ℝ n (fun x => (2 : ℂ) • physicalT3NativeUVJetCorrection O P w x) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul]
    have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm]
    calc
      _ ≤ 2 * A w n := mul_le_mul_of_nonneg_left (hA w n q) (by norm_num)
      _ ≤ wgt w n := le_max_right _ _
      _ ≤ ∑ m ∈ Finset.range 4, wgt w m :=
        Finset.single_le_sum (fun m _ => hwgt w m) (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ a : Fin 2, ∑ m ∈ Finset.range 4, wgt a m :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun m _ => hwgt a m) (Finset.mem_univ w)
      _ ≤ B := by dsimp [B]; linarith
      _ ≤ B ^ n := by simpa only [pow_one] using pow_le_pow_right₀ hB hn
  have hSmall := physicalT3_nativeUVJetCorrection_le_of_chartBounds O P hs I M hI hM hInv
    hHess hcapD hcapJ hy
  obtain ⟨C, hC, hGrid⟩ := physicalT3_nativeUVJetGridError_le_of_planarJets H B hH
    (zero_lt_one.trans_le hB)
  refine ⟨C, hC, fun {T} hT hN G S hP hp hχ => ⟨?_, hGrid O P hSmall hJets hT hN G S hP hp hχ⟩⟩
  intro i
  rw [physicalT3_nativeUVJetFactor_eq_planar_of_chart G S O
    (by rw [hP]; exact hp) (by rw [hP]; exact hχ) i, add_sub_cancel_left, hP]
  exact hSmall _ _

/-- Separate the computed free determinant error from the interacting
UV order comparison. The exact augmentation is on the original
compensated polynomial, with the complex UV logarithm prior to any
regular shell or selected-mode deletion. -/
theorem physicalT3_nativeUVVacuum_of_chartBounds_and_orderComparison
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (H I M : ℝ)
    (hH : 0 < H) (hI : 0 < I) (hM : 0 ≤ M) (hs : P.s0 = O.shell.dStar)
    (hInv : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hHess : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ M)
    (hcapD : M * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (hy : physicalChartParameterNorm P.y ≤ O.shell.dStar.val) :
    ∃ C > 0, ∀ (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist),
      sourceFastSetup S.family S.member = P →
      O.shell.p = physicalDispersionPointCoordinates P →
      adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff P →
      ∀ (cut : TorusFirstStepCutoff) (r : ℝ) (bulk : ℕ → ℂ) (Bsite : ℝ),
      let order := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
      let volume : ℂ := rgTorusVolume T
      Summable (fun k => ‖bulk k‖) →
      Summable (fun k => ‖order k - volume * bulk k‖) →
      (∑' k, ‖order k - volume * bulk k‖) ≤ Bsite →
      let uv := (∑ i, Complex.log (physicalTorusUVJetFactor G S O 0 i)) + ∑' k, order k
      let Δuv := physicalT3NativeUVJetDensity O P + ∑' k, bulk k
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
        (∅ : Finset CoefficientRgEdge) 0
      Summable (fun k => ‖order k‖) ∧
        grassmannScalarPart G.modes UV = Complex.exp uv ∧
        ‖uv - volume * Δuv‖ ≤ C / (T.scale : ℝ) + Bsite := by
  obtain ⟨C, hC, hGrid⟩ := physicalT3_nativeUVJetGridError_le_of_chartBounds O P H I M
    hH hI hM hs hInv hHess hcapD hcapJ hy
  refine ⟨C, hC, ?_⟩
  intro β ξ T hT hShape hN G S hP hp hχ cut r bulk Bsite order volume hBulk hDiff hSite
  obtain ⟨hReserve, hError⟩ := hGrid hShape hN G S hP hp hχ
  exact physicalT3_nativeUVVacuum_of_orderComparison F β ξ hT G S O cut r bulk
    (physicalT3NativeUVJetDensity O P) (C / (T.scale : ℝ)) Bsite hReserve hError hBulk hDiff hSite

end

end TiltedIsing.Impl.RG.Packet3
