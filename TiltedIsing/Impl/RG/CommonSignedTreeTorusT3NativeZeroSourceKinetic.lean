-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import all TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import TiltedIsing.Impl.Transfer.WitnessLastModeSmoothGrid
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Smooth complex kinetic logarithms on the native grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer MeasureTheory Set Filter
open scoped ContDiff Topology

private theorem nativeComplexLog_contDiffOn :
    ContDiffOn ℝ 3 Complex.log Complex.slitPlane := by
  intro w hw
  exact ((Complex.contDiffAt_log (n := 3) hw).restrict_scalars (𝕜 := ℝ)).contDiffWithinAt

private theorem nativeComplexLog_thirdJets_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Metric.closedBall (1 : ℂ) (1/2 : ℝ),
      ∀ i : ℕ, i ≤ 3 →
        ‖iteratedFDerivWithin ℝ i Complex.log Complex.slitPlane w‖ ≤ C := by
  let S := Metric.closedBall (1 : ℂ) (1/2 : ℝ)
  have hS : S ⊆ Complex.slitPlane := by
    intro w hw
    have hh : ‖w - 1‖ ≤ 1/2 := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hw
    have hh' := Complex.mem_slitPlane_of_norm_lt_one (z := w-1) (by linarith)
    rwa [add_comm 1, sub_add_cancel] at hh'
  let A (i : ℕ) (w : ℂ) :=
    ‖iteratedFDerivWithin ℝ i Complex.log Complex.slitPlane w‖
  have hA (i : Fin 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ S, A i w ≤ M := by
    have hi : (i.val : ℕ∞ω) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    have hc := (nativeComplexLog_contDiffOn.continuousOn_iteratedFDerivWithin hi
      Complex.isOpen_slitPlane.uniqueDiffOn).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) (1/2 : ℝ)).bddAbove_image (hc.mono hS)
    exact ⟨max 0 M, le_max_left _ _, fun w hw => (hM ⟨w, hw, rfl⟩).trans (le_max_right _ _)⟩
  choose M hM hbound using hA
  refine ⟨(∑ i, M i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hM i) zero_lt_one,
    fun w hw i hi => ?_⟩
  let j : Fin 4 := ⟨i, by omega⟩
  exact (hbound j w hw).trans ((Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_right zero_le_one))

/-- The complex smooth logarithm in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] has
third-derivative bound proportional to the running coefficient. The input
cutoff jets may scale as `(B/s)^i`; the output bound scales as
`‖z‖ * (B/s)^3`. This is the derivative bound used with centered cells. -/
theorem nativeComplexSmoothLog_thirdDerivative_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : ℝ × ℝ → ℂ), ContDiff ℝ 3 χ →
      (∀ x, ‖χ x‖ ≤ 1) → ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ B : ℝ, 0 < B →
      (∀ (i : ℕ), 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B^i) →
      let f := fun x => Complex.log (1 + z * χ x)
      ContDiff ℝ 3 f ∧ ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C * ‖z‖ * B^3 := by
  obtain ⟨C,hC,hlog⟩ := nativeComplexLog_thirdJets_bounded
  refine ⟨6*C, by positivity, ?_⟩
  intro χ hχ hχ₀ z hz B hB hχjet f
  let u := fun x => (1 : ℂ) + z * χ x
  have hu : ContDiff ℝ 3 u := contDiff_const.add (contDiff_const.mul hχ)
  have hball x : u x ∈ Metric.closedBall (1 : ℂ) (1/2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖1 + z * χ x - 1‖ ≤ _
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) (hχ₀ x)).trans hz
  have hrange : Set.range u ⊆ Complex.slitPlane := by
    rintro _ ⟨x, rfl⟩
    have hh : ‖z * χ x‖ < 1 := by
      rw [norm_mul]
      linarith [(mul_le_of_le_one_right (norm_nonneg z) (hχ₀ x)).trans hz]
    exact Complex.mem_slitPlane_of_norm_lt_one hh
  refine ⟨contDiffOn_univ.mp (nativeComplexLog_contDiffOn.comp hu.contDiffOn
    (fun x _ => hrange ⟨x,rfl⟩)), fun x => ?_⟩
  let D := B * ‖z‖^(1/3 : ℝ)
  have hD (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      ‖iteratedFDeriv ℝ i u x‖ ≤ D^i := by
    have hχi : ContDiffAt ℝ i χ x := (hχ.of_le (by exact_mod_cast hi')).contDiffAt
    have hprod : ContDiffAt ℝ i (fun x => z * χ x) x := contDiffAt_const.mul hχi
    have hderiv : iteratedFDeriv ℝ i u x = z • iteratedFDeriv ℝ i χ x := by
      change iteratedFDeriv ℝ i ((fun _ : ℝ × ℝ => (1 : ℂ)) + (fun x => z * χ x)) x = _
      rw [iteratedFDeriv_add_apply contDiffAt_const hprod,
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
      simp only [Pi.zero_apply, zero_add]
      exact iteratedFDeriv_const_smul_apply' (a := z) hχi
    have hpow : ‖z‖ ≤ (‖z‖^(1/3 : ℝ))^i := by
      rw [← Real.rpow_mul_natCast (norm_nonneg z)]
      nth_rw 1 [← Real.rpow_one ‖z‖]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) (by linarith)
        (by positivity) (by
          have hh : (i : ℝ) ≤ 3 := by exact_mod_cast hi'
          linarith)
    dsimp only [D]
    rw [hderiv, norm_smul, mul_pow, mul_comm (B^i)]
    exact mul_le_mul hpow (hχjet i hi hi' x) (norm_nonneg _) (by positivity)
  have hh := norm_iteratedFDeriv_comp_le' hrange Complex.isOpen_slitPlane.uniqueDiffOn
    nativeComplexLog_contDiffOn hu (n := 3) (by norm_num) x (hlog (u x) (hball x)) hD
  change ‖iteratedFDeriv ℝ 3 (Complex.log ∘ u) x‖ ≤ _
  refine hh.trans_eq ?_
  have hp : (‖z‖^(1/3 : ℝ))^3 = ‖z‖ := by
    rw [← Real.rpow_mul_natCast (norm_nonneg z)]
    norm_num
  dsimp only [D]
  rw [mul_pow, hp]
  norm_num
  ring

/-- The complex grid error of a localized smooth cutoff logarithm has
order `‖z‖ / (N*s)`. Centered-cell estimates control both coordinates
of the logarithm on the same Fourier grid. -/
theorem physicalT3_nativeSmoothLog_gridError_le :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ C > 0, ∀ (T : RGTorusShape) {H : ℝ},
      rgTorusShapeNorm T ≤ H → 0 < H → 2 * H < (T.scale : ℝ) →
      ∀ (θ : ℝ × ℝ) (p : FourierTorus) {R s B cstar : ℝ},
        0 ≤ R → 0 < s → 0 < B → 0 < cstar → cstar ≤ (T.scale : ℝ) * s →
      ∀ (χ : FourierTorus → ℂ),
        ContDiff ℝ 3 (χ ∘ rgFourierProjection) →
        (∀ k, ‖χ k‖ ≤ 1) →
        (∀ k, R * s < dist k p → χ k = 0) →
        (∀ (i : ℕ), 1 ≤ i → i ≤ 3 → ∀ x,
          ‖iteratedFDeriv ℝ i (χ ∘ rgFourierProjection) x‖ ≤ (B / s) ^ i) →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      let f k := Complex.log (1 + z * χ k)
      let d := min (Real.pi / (3 * H)) Real.pi
      let L := 2 * Real.pi * H
      ‖(∑ k ∈ rgMomentumGrid T.basis θ, f k) -
        (((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) : ℂ) * ∫ k : FourierTorus, f k‖ ≤
        C * B ^ 3 * (L ^ 3 * ((R + (L+d)/cstar)/d)^2) * (‖z‖ / ((T.scale : ℝ) * s)) := by
  obtain ⟨C, hC, hjet⟩ := nativeComplexSmoothLog_thirdDerivative_le
  refine ⟨2 * C, by positivity, ?_⟩
  intro T H hT hH hN θ p R s B cstar hR hs hB hcstar hstop χ hχ hχ₀ hsupp hχjet z hz fT d L
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f := fT ∘ rgFourierProjection
  let M := C * ‖z‖ * B ^ 3
  obtain ⟨hf, hsize⟩ := hjet (χ ∘ rgFourierProjection) hχ
    (fun x => hχ₀ (rgFourierProjection x)) z hz (B / s) (div_pos hB hs) hχjet
  have hcont : Continuous fT := rgFourierProjection_isQuotientMap.continuous_iff.mpr hf.continuous
  have hint : Integrable fT := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let pref : ℝ := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  let error := (∑ k ∈ rgMomentumGrid T.basis θ, fT k) - (pref : ℂ) * ∫ k : FourierTorus, fT k
  let bound := (L ^ 3 * ((R + (L+d)/cstar)/d)^2) * (M / ((T.scale : ℝ) * s))
  have hproj : Continuous rgFourierProjection := rgFourierProjection_isQuotientMap.continuous
  have herror (coord : ℂ →L[ℝ] ℝ) (hcoord : ‖coord‖ ≤ 1) : |coord error| ≤ bound := by
    have hsize' (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 3 (coord ∘ f) x‖ ≤ M / s^3 := by
      refine (coord.norm_iteratedFDeriv_comp_left hf.contDiffAt (by norm_num)).trans ?_
      calc
        _ ≤ ‖iteratedFDeriv ℝ 3 f x‖ := mul_le_of_le_one_left (norm_nonneg _) hcoord
        _ ≤ C * ‖z‖ * (B / s)^3 := hsize x
        _ = _ := by rw [div_pow, ← mul_div_assoc]
    have hout (x : ℝ × ℝ) (hx : R * s < dist (rgFourierProjection x) p) :
        iteratedFDeriv ℝ 3 (coord ∘ f) x = 0 := by
      let U := {v : ℝ × ℝ | R * s < dist (rgFourierProjection v) p}
      have hU : IsOpen U := isOpen_lt continuous_const (hproj.dist continuous_const)
      have hzero : coord ∘ f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hx] with v hv
        change coord (Complex.log (1 + z * χ (rgFourierProjection v))) = _
        rw [hsupp _ hv, mul_zero, add_zero, Complex.log_one, map_zero]
      rw [(hzero.iteratedFDeriv ℝ 3).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
      rfl
    have hreal := witnessLastMode_localizedPeriodicGridError_le T hT hH hN θ
      (coord ∘ fT) (coord ∘ f) (coord.contDiff.comp hf) (fun _ => rfl)
      p hR hs (by positivity : 0 ≤ M) hcstar hstop hsize' hout
    dsimp only [error]
    rw [map_sub, map_sum, ← Complex.real_smul, map_smul,
      ← coord.integral_comp_comm hint]
    exact hreal
  have hRe : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w => by simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm w)
  have hIm : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w => by simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm w)
  change ‖error‖ ≤ _
  calc
    _ ≤ |Complex.reCLM error| + |Complex.imCLM error| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ bound + bound := add_le_add (herror _ hRe) (herror _ hIm)
    _ = _ := by dsimp only [bound, M]; ring

/-- The smooth complex kinetic logarithms at the outgoing native cutoffs
sum to a uniformly bounded grid error. The cutoff at step `j` has scale
`s_(j+1)`. The two flavours use the actual shifted Fourier grid. -/
theorem physicalT3_nativeSmoothGridLog_sumError_le_of_chartBounds
    (H A I b : ℝ) (hH : 0 < H) (hA : 0 < A) (hI : 0 < I) (hb : 0 < b) :
    ∃ K > 0, ∀ (native : AdaptedInfraredCutoffData),
      let D := physicalNativeShellChart native
      ‖D.A.toContinuousLinearMap‖ ≤ A → ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (T : RGTorusShape) (_ : rgTorusShapeNorm T ≤ H) (_ : 2 * H < (T.scale : ℝ))
      (y : Fin 3 → ℂ) (J : ℕ) (_ : b ≤ (T.scale : ℝ) * infraredScale D.shell J)
      (z : ℕ → ℂ) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1 / 2)
      (_ : ∀ j < J, ‖z (j + 1)‖ ≤ ε),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let smooth j q := Complex.log (1 + z (j + 1) * adaptedInfraredCutoff D (j + 1) q)
      let f j ν k :=
        smooth j (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
      let V : ℝ := rgTorusVolume T
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
         smooth j (finiteVolumeBBFGridMomentum Γ τ a)) -
        (V / (2 * Real.pi)^2 : ℝ) *
          (∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k : FourierTorus, f j ν k)‖ ≤ K * ε := by
  obtain ⟨hProfile, C, B, hC, hB, hProfileJet⟩ := Reference.GMT17Native.unitProfile_gevrey
  obtain ⟨c, hc, hgrid⟩ := physicalT3_nativeSmoothLog_gridError_le
  let d := min (Real.pi / (3 * H)) Real.pi
  let L := 2 * Real.pi * H
  let R := 2 * I
  let E := (1 + C) * 36
  let B' := E * (B * A)
  let K₀ := c * B'^3 * (L^3 * ((R + (L+d)/b)/d)^2)
  have hd : 0 < d := lt_min (div_pos Real.pi_pos (by positivity)) Real.pi_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hE : 1 ≤ E := by dsimp [E]; linarith
  have hB' : 0 < B' := by dsimp [B', E]; positivity
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  refine ⟨4 * K₀ * b⁻¹, by positivity, ?_⟩
  intro native D hA₀ hI₀ T hT hN y J hstop z ε hε hε₁ hz Γ τ smooth f V
  have hχ (i : ℕ) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ i (fun x => (D.shell.chi x : ℂ)) q‖ ≤
      C * B ^ i * (Nat.factorial i : ℝ) ^ 2 := by
    change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ Reference.GMT17NativeShell.unitProfile) q‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hProfile.contDiffAt (by simp)]
    exact hProfileJet i q
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
  let s j := infraredScale D.shell (j + 1)
  let pref : ℝ := V / (2 * Real.pi)^2
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs (j : ℕ) : 0 < s j := by simp [s, infraredScale, D.shell.dStar.property]
  have hstop' (j : ℕ) (hj : j < J) : b ≤ (T.scale : ℝ) * s j := by
    refine hstop.trans (mul_le_mul_of_nonneg_left ?_ hNpos.le)
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj))
  have hone (j : ℕ) (hj : j ∈ Finset.range J) (ν : Fin 2) :
      ‖(∑ k ∈ G, f j ν k) - (pref : ℂ) * ∫ k : FourierTorus, f j ν k‖ ≤
        K₀ * (ε / ((T.scale : ℝ) * s j)) := by
    let p := D.shell.p ν
    let χ (k : FourierTorus) : ℂ :=
      adaptedInfraredCutoff D (j + 1) (lastModeCenteredMomentum (k - rgFourierProjection p))
    have hχeq : χ ∘ rgFourierProjection =
        fun x => (adaptedInfraredCutoff D (j + 1) (physicalTorusChartDifference x p) : ℂ) := by
      funext x
      simp only [Function.comp_apply, χ, lastModeCenteredMomentum_projection_sub]
    obtain ⟨hsm, hjets⟩ := lastMode_periodicAdaptedCutoff_jets D (j + 1) p hC hB hA hA₀ hχ
    rw [← hχeq] at hsm hjets
    have hjet (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) (x : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ i (χ ∘ rgFourierProjection) x‖ ≤ (B' / s j)^i := by
      have hfac : (Nat.factorial i : ℝ)^2 ≤ 36 := by interval_cases i <;> norm_num [Nat.factorial]
      have hCE : C * (Nat.factorial i : ℝ)^2 ≤ E^i := by
        calc
          _ ≤ C * 36 := mul_le_mul_of_nonneg_left hfac hC.le
          _ ≤ E := by dsimp [E]; linarith
          _ = E ^ 1 := (pow_one E).symm
          _ ≤ _ := pow_le_pow_right₀ hE hi
      calc
        _ ≤ C * (B * A / s j)^i * (Nat.factorial i : ℝ)^2 := hjets i x
        _ = (C * (Nat.factorial i : ℝ)^2) * (B * A / s j)^i := by ring
        _ ≤ E^i * (B * A / s j)^i := mul_le_mul_of_nonneg_right hCE (pow_nonneg (div_nonneg (mul_nonneg hB.le hA.le) (hs j).le) i)
        _ = _ := by rw [← mul_pow]; congr 1; dsimp [B']; ring
    have hχnorm (k : FourierTorus) : ‖χ k‖ ≤ 1 := by
      change ‖(↑(adaptedInfraredCutoff D (j + 1) _) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (lastMode_adaptedCutoff_bounds D (j + 1) _).1]
      exact (lastMode_adaptedCutoff_bounds D (j + 1) _).2.1
    have hsupp (k : FourierTorus) (hk : R * s j < dist k (rgFourierProjection p)) : χ k = 0 := by
      change (↑(adaptedInfraredCutoff D (j + 1) _) : ℂ) = 0
      apply Complex.ofReal_eq_zero.mpr
      apply (lastMode_adaptedCutoff_bounds D (j + 1) _).2.2
      rw [lastModeCenteredMomentum_norm_sub]
      exact (show 2 * ‖D.A.symm.toContinuousLinearMap‖ * s j ≤ R * s j by
        dsimp [R]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI₀ (by norm_num)) (hs j).le).trans_lt hk
    have hze := hz j (Finset.mem_range.mp hj)
    have hzc := hze.trans hε₁
    have h := hgrid (rgKasteleynModeTorus T) (by rwa [rgKasteleynModeTorus_shapeNorm])
      hH hN (rgKasteleynModeShift T y) (rgFourierProjection p) hR.le (hs j) hB' hb
      (hstop' j (Finset.mem_range.mp hj)) χ (hsm.of_le (by simp)) hχnorm hsupp hjet (z (j + 1)) hzc
    have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
      rgKasteleynModeBasis_volume T.basis
    rw [hv] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hze (mul_nonneg hNpos.le (hs j).le)) hK₀.le)
  have hgridEq (j : ℕ) :
      (∑ a : FiniteVolumeBBFGrid Γ,
        smooth j (finiteVolumeBBFGridMomentum Γ τ a)) =
      ∑ ν : Fin 2, ∑ k ∈ G, f j ν k :=
    lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T y D.shell.p
      (fun _ => smooth j)
  change ‖_ - (pref : ℂ) * _‖ ≤ _
  simp_rw [hgridEq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ ν : Fin 2, K₀ * (ε / ((T.scale : ℝ) * s j)) :=
      Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hone j hj ν)
    _ = (2 * K₀ * ε) * ∑ j ∈ Finset.range J, ((T.scale : ℝ) * s j)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hmesh (j : ℕ) :
          ((T.scale : ℝ) * s j)⁻¹ = 2 * ((T.scale : ℝ) * infraredScale D.shell j)⁻¹ := by
        dsimp only [s]
        rw [infraredScale_succ, ← mul_div_assoc, inv_div, div_eq_mul_inv]
      simp_rw [hmesh, ← Finset.mul_sum]
      rw [show 4 * K₀ * b⁻¹ * ε = (2 * K₀ * ε) * (2 * b⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (witnessLastMode_invScaledMesh_sum_le _ D.shell.dStar.1 b hNpos
          D.shell.dStar.property hb J hstop) (by norm_num)) (by positivity)

end TiltedIsing.Impl.RG.Packet3
