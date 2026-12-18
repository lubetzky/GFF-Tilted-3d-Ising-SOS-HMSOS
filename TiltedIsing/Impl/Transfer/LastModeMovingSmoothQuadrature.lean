-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingReciprocalGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingGridLog
import TiltedIsing.Impl.Transfer.WitnessLastModeSmoothLogGrid
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import Mathlib.Tactic

/-! # Smooth part of the actual last-mode grid normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The centered reciprocal displacement agrees with the chart used in the
actual stopped shell, including at the seam of the half-open square. -/
theorem lastModeCenteredMomentum_projection_sub (x p : ℝ × ℝ) :
    lastModeCenteredMomentum (rgFourierProjection x - rgFourierProjection p) =
      physicalTorusChartDifference x p := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have coord (t : ℝ) :
      ((AddCircle.equivIco (2 * Real.pi) (-Real.pi)
        (t : AddCircle (2 * Real.pi))).val : ℝ) =
        t - 2 * Real.pi * (⌊(t + Real.pi) / (2 * Real.pi)⌋ : ℤ) := by
    change toIcoMod Real.two_pi_pos (-Real.pi) t = _
    rw [toIcoMod, toIcoDiv_eq_floor, sub_neg_eq_add, zsmul_eq_mul, mul_comm (↑⌊_⌋ : ℝ)]
  apply Prod.ext
  · change ((AddCircle.equivIco _ _ ((x.1 : AddCircle _) - (p.1 : AddCircle _))).val : ℝ) = _
    rw [← AddCircle.coe_sub]
    exact coord _
  · change ((AddCircle.equivIco _ _ ((x.2 : AddCircle _) - (p.2 : AddCircle _))).val : ℝ) = _
    rw [← AddCircle.coe_sub]
    exact coord _

/-- In the product metric the norm of the centered displacement is the
distance on the Fourier torus. -/
theorem lastModeCenteredMomentum_norm_sub (k p : FourierTorus) :
    ‖lastModeCenteredMomentum (k - p)‖ = dist k p := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [dist_eq_norm]
  let q := k - p
  have coord (a : AddCircle (2 * Real.pi)) :
      ‖((AddCircle.equivIco (2 * Real.pi) (-Real.pi) a).val : ℝ)‖ = ‖a‖ := by
    let b := AddCircle.equivIco (2 * Real.pi) (-Real.pi) a
    have hb : ((b.val : ℝ) : AddCircle (2 * Real.pi)) = a :=
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply a
    have habs : |b.val| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, abs_le]
      constructor <;> linarith [b.property.1, b.property.2]
    calc
      ‖b.val‖ = |b.val| := Real.norm_eq_abs _
      _ = ‖(b.val : AddCircle (2 * Real.pi))‖ :=
        ((AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs).symm
      _ = ‖a‖ := congrArg norm hb
  change max ‖((AddCircle.equivIco _ _ q.1).val : ℝ)‖
    ‖((AddCircle.equivIco _ _ q.2).val : ℝ)‖ = max ‖q.1‖ ‖q.2‖
  rw [coord, coord]

/-- The remaining adapted cutoff is nonnegative, bounded by one, and
supported in the ball of radius twice the shell scale times the inverse
chart norm. -/
theorem lastMode_adaptedCutoff_bounds (D : AdaptedInfraredCutoffData) (j : ℕ)
    (q : ℝ × ℝ) :
    0 ≤ adaptedInfraredCutoff D j q ∧ adaptedInfraredCutoff D j q ≤ 1 ∧
      (2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j < ‖q‖ →
        adaptedInfraredCutoff D j q = 0) := by
  let s := infraredScale D.shell j
  let x := D.A (s⁻¹ • q)
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  change 0 ≤ D.shell.chi x ∧ D.shell.chi x ≤ 1 ∧ (_ → D.shell.chi x = 0)
  obtain ⟨hlower, hupper⟩ := infraredCutoff_value_bounds D.shell x
  have hq : q = s • D.A.symm x := by
    simp [x, smul_smul, hs.ne']
  have hsupport (hx : momentumNorm x ≤ 2) :
      ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * s := by
    rw [hq, norm_smul, Real.norm_of_nonneg hs.le]
    calc
      s * ‖D.A.symm x‖ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (D.A.symm.toContinuousLinearMap.le_opNorm x) hs.le
      _ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * 2) := by
        gcongr
        exact (momentumProductNorm_le x).trans hx
      _ = _ := by ring
  exact ⟨hlower, hupper, fun h => D.shell.chi_zero x (le_of_not_ge fun hx => h.not_ge (hsupport hx))⟩

/-- The separation margin puts the adapted cutoff strictly inside a reciprocal chart. -/
theorem lastMode_adaptedCutoff_radius_lt_pi (D : AdaptedInfraredCutoffData) :
    2 * ‖D.A.symm.toContinuousLinearMap‖ * D.shell.dStar.1 < Real.pi := by
  let x := D.shell.p 0
  let p := D.shell.p 1
  let a := physicalTorusChartDifference x p
  have ha : ‖a‖ ≤ Real.pi := by
    change ‖physicalTorusChartDifference x p‖ ≤ Real.pi
    rw [← lastModeCenteredMomentum_projection_sub]
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hb (k : AddCircle (2 * Real.pi)) :
        ‖((AddCircle.equivIco (2 * Real.pi) (-Real.pi) k).val : ℝ)‖ ≤ Real.pi := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(AddCircle.equivIco (2 * Real.pi) (-Real.pi) k).property.1,
        by linarith [(AddCircle.equivIco (2 * Real.pi) (-Real.pi) k).property.2]⟩
    exact max_le (hb (rgFourierProjection x - rgFourierProjection p).1)
      (hb (rgFourierProjection x - rgFourierProjection p).2)
  have hdist : momentumTorusDistance x p ≤ momentumNorm a := by
    apply csInf_le
    · exact ⟨0, fun r ⟨m, n, hr⟩ => hr ▸ momentumNorm_nonneg _⟩
    · exact ⟨⌊(x.1 - p.1 + Real.pi) / (2 * Real.pi)⌋,
        ⌊(x.2 - p.2 + Real.pi) / (2 * Real.pi)⌋, rfl⟩
  have hr : momentumNorm a ≤ Real.sqrt 2 * Real.pi :=
    (momentumNorm_le_sqrt_two_mul_productNorm a).trans
      (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
  have htwo : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith [D.adapted_separation_margin, Real.pi_pos,
    mul_le_mul_of_nonneg_right htwo Real.pi_pos.le]

private theorem lastMode_periodicCutoff_jets
    (f : (ℝ × ℝ) → ℂ) (hsm : ContDiff ℝ ∞ f) (p : ℝ × ℝ)
    {radius : ℝ} (hradius : 0 ≤ radius) (hpi : radius < Real.pi)
    (hzero : ∀ q, radius < ‖q‖ → f q = 0)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjet : ∀ i q, ‖iteratedFDeriv ℝ i f q‖ ≤ B i) :
    let F := fun k => f (physicalTorusChartDifference k p)
    ContDiff ℝ ∞ F ∧ ∀ i k, ‖iteratedFDeriv ℝ i F k‖ ≤ B i := by
  intro F
  suffices h : ∀ k, ContDiffAt ℝ ∞ F k ∧ ∀ i, ‖iteratedFDeriv ℝ i F k‖ ≤ B i from
    ⟨contDiff_iff_contDiffAt.mpr (fun k => (h k).1), fun i k => (h k).2 i⟩
  intro k
  by_cases h₁ : physicalChartFloorCoordinate1 p k = (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p k = (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
  · have hn : ∀ᶠ z in 𝓝 k, radius < ‖physicalTorusChartDifference z p‖ := by
      rcases h₁ with h | h
      · filter_upwards [physicalTorusChartDifference_firstCoord_eventually_outside
          k p radius hradius hpi h] with z hz
        rw [← Real.norm_eq_abs] at hz
        exact hz.trans_le (norm_fst_le _)
      · filter_upwards [physicalTorusChartDifference_secondCoord_eventually_outside
          k p radius hradius hpi h] with z hz
        rw [← Real.norm_eq_abs] at hz
        exact hz.trans_le (norm_snd_le _)
    have he : F =ᶠ[𝓝 k] fun _ => (0 : ℂ) := hn.mono fun z hz => hzero _ hz
    refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq he, fun i => ?_⟩
    rw [(he.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
    simpa using hB i
  · obtain ⟨m, n, _, hwrap⟩ :=
      physicalTorusChartDifference_eventually_affine k p (fun h => h₁ (Or.inl h))
        (fun h => h₁ (Or.inr h))
    let v := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
    have he : F =ᶠ[𝓝 k] fun z => f (z - v) := by
      filter_upwards [hwrap] with z hz
      change f (physicalTorusChartDifference z p) = f (z - v)
      rw [hz, sub_add_eq_sub_sub]
    have hG : ContDiff ℝ ∞ (fun z => f (z - v)) := hsm.comp (by fun_prop)
    refine ⟨hG.contDiffAt.congr_of_eventuallyEq he, fun i => ?_⟩
    rw [(he.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds, iteratedFDeriv_comp_sub]
    exact hjet i _

/-- The actual periodic adapted cutoff has dyadically scaled derivative
bounds. The chart norm and cutoff Gevrey constants can be shared across
dispersions. The separation margin ensures that extension by zero across
the seam preserves the bounds (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_periodicAdaptedCutoff_jets
    (D : AdaptedInfraredCutoffData) (j : ℕ) (p : ℝ × ℝ)
    {C R A : ℝ} (hC : 0 < C) (hR : 0 < R) (hA : 0 < A)
    (hAnorm : ‖D.A.toContinuousLinearMap‖ ≤ A)
    (hχ : ∀ i q, ‖iteratedFDeriv ℝ i (fun x => (D.shell.chi x : ℂ)) q‖ ≤
      C * R ^ i * (Nat.factorial i : ℝ) ^ 2) :
    let F := fun x => (adaptedInfraredCutoff D j (physicalTorusChartDifference x p) : ℂ)
    ContDiff ℝ ∞ F ∧ ∀ i x, ‖iteratedFDeriv ℝ i F x‖ ≤
      C * (R * A / infraredScale D.shell j) ^ i * (Nat.factorial i : ℝ) ^ 2 := by
  intro F
  let s := infraredScale D.shell j
  let L := s⁻¹ • D.A.toContinuousLinearMap
  let χ := fun x => (D.shell.chi x : ℂ)
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hL : ‖L‖ ≤ A / s := by
    rw [show ‖L‖ = s⁻¹ * ‖D.A.toContinuousLinearMap‖ by
      simp [L, norm_smul, Real.norm_of_nonneg hs.le], div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hAnorm (by positivity)
  have hχsm : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp D.shell.chi_gevreyTwo.1
  have hf : (fun q => (adaptedInfraredCutoff D j q : ℂ)) = χ ∘ L := by
    funext q
    simp [χ, L, s, adaptedInfraredCutoff]
  let r := 2 * ‖D.A.symm.toContinuousLinearMap‖ * s
  have hr : r < Real.pi := by
    exact (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j)
      (by positivity)).trans_lt (lastMode_adaptedCutoff_radius_lt_pi D)
  apply lastMode_periodicCutoff_jets _ (hf ▸ (hχsm.comp L.contDiff) :
      ContDiff ℝ ∞ (fun q => (adaptedInfraredCutoff D j q : ℂ))) p
    (show 0 ≤ r by positivity) hr
    (fun q h => Complex.ofReal_eq_zero.mpr ((lastMode_adaptedCutoff_bounds D j q).2.2 h))
    _ (fun _ => by positivity)
  intro i q
  rw [hf, L.iteratedFDeriv_comp_right (hχsm.of_le (by simp) : ContDiff ℝ (i : ℕ∞ω) χ) q le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (C * R ^ i * (Nat.factorial i : ℝ) ^ 2) * (A / s) ^ i := by gcongr; exact hχ i _
    _ = C * (R * A / s) ^ i * (Nat.factorial i : ℝ) ^ 2 := by
      rw [show R * A / s = R * (A / s) by ring, mul_pow]
      ring

/-- The smooth part of the full two-flavour logarithm has a summable grid
error through the actual stopping scale. The output compares the shifted
flavour grid directly with the corresponding bulk integrals. Uniform
bounds on the cutoff jets, chart norms and ratio give a common error
constant (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_smoothGridLog_sumError_le_of_chartBounds
    (H B C A I b : ℝ) (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hA : 0 < A) (hI : 0 < I) (hb : 0 < b) :
    ∃ K > 0, ∀ (D : AdaptedInfraredCutoffData)
      (_ : ‖D.A.toContinuousLinearMap‖ ≤ A)
      (_ : ‖D.A.symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ i q, ‖iteratedFDeriv ℝ i (fun x => (D.shell.chi x : ℂ)) q‖ ≤
        C * B ^ i * (Nat.factorial i : ℝ) ^ 2)
      (T : RGTorusShape) (_ : rgTorusShapeNorm T ≤ H) (_ : 2 * H < (T.scale : ℝ))
      (y : Fin 3 → ℂ) (J : ℕ) (_ : b ≤ (T.scale : ℝ) * infraredScale D.shell J)
      (z : ℕ → ℝ) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1 / 2)
      (_ : ∀ j < J, |z j| ≤ ε),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν k :=
        lastModeGridSmoothLog D (z j) j (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
      let V : ℝ := rgTorusVolume T
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
         lastModeGridSmoothLog D (z j) j (finiteVolumeBBFGridMomentum Γ τ a)) -
        (V / (2 * Real.pi)^2 : ℝ) *
          (∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k : FourierTorus, f j ν k)‖ ≤ K * ε := by
  obtain ⟨c, hc, hgrid⟩ := witnessLastMode_smoothLog_gridError_le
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
  refine ⟨2 * K₀ * b⁻¹, by positivity, ?_⟩
  intro D hA₀ hI₀ hχ T hT hN y J hstop z ε hε hε₁ hz Γ τ f V
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
  let s := infraredScale D.shell
  let pref : ℝ := V / (2 * Real.pi)^2
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs (j : ℕ) : 0 < s j := by simp [s, infraredScale, D.shell.dStar.property]
  have hstop' (j : ℕ) (hj : j < J) : b ≤ (T.scale : ℝ) * s j := by
    refine hstop.trans (mul_le_mul_of_nonneg_left ?_ hNpos.le)
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) hj.le)
  have hone (j : ℕ) (hj : j ∈ Finset.range J) (ν : Fin 2) :
      ‖(∑ k ∈ G, f j ν k) - (pref : ℂ) * ∫ k : FourierTorus, f j ν k‖ ≤
        K₀ * (ε / ((T.scale : ℝ) * s j)) := by
    let p := D.shell.p ν
    let χ (k : FourierTorus) : ℂ :=
      adaptedInfraredCutoff D j (lastModeCenteredMomentum (k - rgFourierProjection p))
    have hχeq : χ ∘ rgFourierProjection =
        fun x => (adaptedInfraredCutoff D j (physicalTorusChartDifference x p) : ℂ) := by
      funext x
      simp only [Function.comp_apply, χ, lastModeCenteredMomentum_projection_sub]
    obtain ⟨hsm, hjets⟩ := lastMode_periodicAdaptedCutoff_jets D j p hC hB hA hA₀ hχ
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
    have hχnonneg (k : FourierTorus) : 0 ≤ (χ k).re :=
      (lastMode_adaptedCutoff_bounds D j _).1
    have hχnorm (k : FourierTorus) : ‖χ k‖ ≤ 1 := by
      change ‖(↑(adaptedInfraredCutoff D j _) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (lastMode_adaptedCutoff_bounds D j _).1]
      exact (lastMode_adaptedCutoff_bounds D j _).2.1
    have hsupp (k : FourierTorus) (hk : R * s j < dist k (rgFourierProjection p)) : χ k = 0 := by
      change (↑(adaptedInfraredCutoff D j _) : ℂ) = 0
      apply Complex.ofReal_eq_zero.mpr
      apply (lastMode_adaptedCutoff_bounds D j _).2.2
      rw [lastModeCenteredMomentum_norm_sub]
      exact (show 2 * ‖D.A.symm.toContinuousLinearMap‖ * s j ≤ R * s j by
        dsimp [R]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI₀ (by norm_num)) (hs j).le).trans_lt hk
    have hze : |z j| ≤ ε := hz j (Finset.mem_range.mp hj)
    have hzc : ‖(z j : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hze.trans hε₁
    have hreal (k : FourierTorus) :
        f j ν k = ((f j ν k).re : ℂ) := by
      have hs₁ : 0 ≤ 1 + z j * (χ k).re := by
        have hχ₁ : (χ k).re ≤ 1 := (lastMode_adaptedCutoff_bounds D j _).2.1
        have hzabs : |z j * (χ k).re| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (hχnonneg k)]
          exact (mul_le_of_le_one_right (abs_nonneg _) hχ₁).trans (hze.trans hε₁)
        linarith [(abs_le.mp hzabs).1]
      have hf : f j ν k = ((Real.log (1 + z j * (χ k).re) : ℝ) : ℂ) := by
        rw [Complex.ofReal_log hs₁]
        push_cast
        rfl
      exact hf.trans (congrArg Complex.ofReal (congrArg Complex.re hf).symm)
    have hsum :
        (∑ k ∈ G, f j ν k) = ((∑ k ∈ G, (f j ν k).re : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => hreal k)
    have hint :
        (∫ k : FourierTorus, f j ν k) = ((∫ k : FourierTorus, (f j ν k).re : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall hreal)
    rw [hsum, hint, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := hgrid (rgKasteleynModeTorus T) (by rwa [rgKasteleynModeTorus_shapeNorm])
      hH hN (rgKasteleynModeShift T y) (rgFourierProjection p) hR.le (hs j) hB' hb
      (hstop' j (Finset.mem_range.mp hj)) χ (hsm.of_le (by simp)) hχnorm hsupp hjet (z j) hzc
    have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
      rgKasteleynModeBasis_volume T.basis
    rw [hv] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_right hze (mul_nonneg hNpos.le (hs j).le)) hK₀.le)
  have hgridEq (j : ℕ) :
      (∑ a : FiniteVolumeBBFGrid Γ,
        lastModeGridSmoothLog D (z j) j (finiteVolumeBBFGridMomentum Γ τ a)) =
      ∑ ν : Fin 2, ∑ k ∈ G, f j ν k :=
    lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T y D.shell.p
      (fun _ => lastModeGridSmoothLog D (z j) j)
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
      rw [show 2 * K₀ * b⁻¹ * ε = (2 * K₀ * ε) * b⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left (witnessLastMode_invScaledMesh_sum_le _
        D.shell.dStar.1 b hNpos D.shell.dStar.property hb J hstop) (by positivity)

end TiltedIsing.Impl.Transfer
