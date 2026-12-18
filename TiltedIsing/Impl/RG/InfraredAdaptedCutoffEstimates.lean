-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.RG.InfraredCovarianceMomentumPowers
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.InfraredCovarianceGram
public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainderBounds
public import TiltedIsing.Impl.RG.InfraredAdaptedOuterCovarianceDecay
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeReconstruction
import Mathlib.Tactic

/-! # Spatial and Gram estimates for adapted infrared shells

The Fourier multipliers are the actual adapted cutoff divided by `D_ω`, as required by
§5.4.1 [`sec:infrared-scales`].
-/

public section
open MeasureTheory
open scoped ContDiff FourierTransform Topology InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Coordinate Gevrey bounds on a fixed ball of any radius. -/
@[expose] def AdaptedBallJets (f : ℝ × ℝ → ℂ) (A B R : ℝ) : Prop :=
  ∀ q, ‖q‖ ≤ R → ∀ a b,
    ‖shellMultiPartial f (a, b) q‖ ≤
      A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2

/-- Products preserve factorial-square coordinate bounds on a common ball. -/
theorem adaptedBallJets_mul {f g : ℝ × ℝ → ℂ} {A B C R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (hfj : AdaptedBallJets f A B S) (hgj : AdaptedBallJets g C R S) :
    AdaptedBallJets (fun q => f q * g q) (A * C) (2 * (B + R)) S := by
  intro q hq a b
  apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn hg.contDiffOn
    q (Set.mem_univ q) A C (B + R) hA.le hC.le (by positivity)
  · intro u v
    exact (hfj q hq u v).trans (by gcongr; linarith)
  · intro u v
    exact (hgj q hq u v).trans (by gcongr; linarith)

/-- A linear coordinate has uniform jets on any fixed ball. -/
theorem adaptedLinearCoordinate_ballJets (l : (ℝ × ℝ) →L[ℝ] ℂ) {R : ℝ}
    (hR : 0 ≤ R) :
    AdaptedBallJets l ((R + 1) * ‖l‖ + 1) 1 R := by
  intro q hq a b
  apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ l.contDiff.contDiffOn
    q (Set.mem_univ q) a b).trans
  generalize h : a + b = n
  cases n with
  | zero =>
      simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one]
      exact (l.le_opNorm q).trans (by
        calc
          ‖l‖ * ‖q‖ ≤ ‖l‖ * R := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
          _ ≤ (R + 1) * ‖l‖ + 1 := by nlinarith [norm_nonneg l, hR])
  | succ n =>
      cases n with
      | zero =>
          rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, l.fderiv]
          norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
          nlinarith [norm_nonneg l,
            mul_nonneg (add_nonneg hR (by norm_num : 0 ≤ (1 : ℝ))) (norm_nonneg l)]
      | succ n =>
          have hz : ‖iteratedFDeriv ℝ (n + 1 + 1) l q‖ = 0 := by
            rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
            rw [show fderiv ℝ (⇑l) = (fun _ => l) by funext y; exact l.fderiv]
            simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          rw [hz]
          positivity

/-- A linear coordinate power has uniform jets on a fixed ball. -/
theorem adaptedLinearPower_ballJets (l : (ℝ × ℝ) →L[ℝ] ℂ) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ AdaptedBallJets (fun q => (l q) ^ n) A B R := by
  induction n with
  | zero =>
      refine ⟨1, 1, by positivity, by positivity, ?_⟩
      intro q hq a b
      apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℂ))).contDiffOn
        q (Set.mem_univ q) a b).trans
      cases h : a + b with
      | zero => simp [h, norm_iteratedFDeriv_zero]
      | succ k => simp [h, iteratedFDeriv_succ_const]
  | succ n ih =>
      obtain ⟨A, B, hA, hB, hj⟩ := ih
      let C := (R + 1) * ‖l‖ + 1
      have hC : 0 < C := by dsimp [C]; nlinarith [hR, norm_nonneg l]
      refine ⟨A * C, 2 * (B + 1), mul_pos hA hC, by positivity, ?_⟩
      have hl : AdaptedBallJets l C 1 R := adaptedLinearCoordinate_ballJets l hR
      simpa only [pow_succ] using adaptedBallJets_mul (l.contDiff.pow n) l.contDiff
        hA hB hC (by positivity) hj hl

/-- The spatial momentum monomial has uniform local jets on a fixed ball. -/
theorem adaptedInfraredMomentumPower_ballJets (a b : ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      AdaptedBallJets (infraredMomentumPower a b) A B R := by
  let lx : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let ly : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨A, B, hA, hB, hx⟩ := adaptedLinearPower_ballJets lx a hR
  obtain ⟨C, S, hC, hS, hy⟩ := adaptedLinearPower_ballJets ly b hR
  exact ⟨A * C, 2 * (B + S), mul_pos hA hC, by positivity,
    adaptedBallJets_mul (lx.contDiff.pow a) (ly.contDiff.pow b)
      hA hB hC hS hx hy⟩

/-- The normalized adapted shell has common compact support, with its radius controlled by
`‖A⁻¹‖`. -/
theorem adaptedRescaledShellMultiplier_support_ball (D : AdaptedInfraredCutoffData) :
    ∀ j flavor, Function.support (adaptedRescaledShellMultiplier D j flavor) ⊆
      Metric.closedBall (0 : ℝ × ℝ) (2 * max ‖D.A.symm.toContinuousLinearMap‖ 1) := by
  intro j flavor q hq
  have hw := adaptedRescaledShellMultiplier_ne_zero_implies_window D j flavor q
    (Function.mem_support.mp hq)
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr
        exact momentumProductNorm_le _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by gcongr; exact hw.2
  have hR : ‖D.A.symm.toContinuousLinearMap‖ * 2 ≤
      2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
    nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1]
  simpa [Metric.mem_closedBall, dist_zero_right] using hqnorm.trans hR

/-- Uniform Fourier decay for every fixed spatial derivative multiplier of the adapted shell.
The constants may depend on `A` and `A⁻¹`, but precede scale and flavor. -/
theorem adaptedRescaledShell_momentumPower_uniform_fourier_decay
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => infraredMomentumPower a b q *
          adaptedRescaledShellMultiplier D j flavor q) w‖ ≤
        C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hj⟩ := adaptedRescaledShellMultiplier_uniform_coordinate_jets D
  let R := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨P, S, hP, hS, hp⟩ := adaptedInfraredMomentumPower_ballJets a b (le_of_lt hR)
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall _ _)
    (P * A) (2 * (S + B)) (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro j flavor w
  let f := adaptedRescaledShellMultiplier D j flavor
  have hf : ContDiff ℝ ∞ f := adaptedRescaledShellMultiplier_contDiff D j flavor
  have hfj : AdaptedBallJets f A B R := by
    intro q _ u v
    exact hj j flavor q u v
  have hprod := adaptedBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hS hA hB hp hfj
  have hsprod : Function.support (fun q => infraredMomentumPower a b q * f q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) R :=
    (Function.support_mul_subset_right _ _).trans
      (adaptedRescaledShellMultiplier_support_ball D j flavor)
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun q => infraredMomentumPower a b q * f q) (u, v) q‖ ≤
        (P * A) * (2 * (S + B)) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ R
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) R := by simpa using hq
      have hz : (fun q => infraredMomentumPower a b q * f q) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall :
          IsClosed (Metric.closedBall (0 : ℝ × ℝ) R)).isOpen_compl.mem_nhds hq'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hsprod h))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul hf) hsprod
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

/-- The continuous interpolation samples to the lattice covariance. -/
theorem adaptedInfraredShellCovarianceInterpolation_at_lattice
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    adaptedInfraredShellCovarianceInterpolation D j flavor ((x.1 : ℝ), (x.2 : ℝ)) =
      adaptedInfraredShellCovariance D j flavor x := by
  simp [adaptedInfraredShellCovarianceInterpolation, adaptedInfraredShellCovariance,
    shellInverseFourierInterpolation, shellInverseFourier, momentumPairing]

/-- Uniform spatial stretched-exponential bound for every fixed mixed derivative of the
adapted interpolation. -/
theorem adaptedInfraredShellCovariance_uniform_bound_multiPartial
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D.shell j ^ (1 + (a + b)) *
          Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    adaptedRescaledShell_momentumPower_uniform_fourier_decay D a b
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  refine ⟨N * C, c / Real.sqrt B, mul_pos (by positivity) hC,
    div_pos hc (Real.sqrt_pos.mpr (by dsimp [B]; positivity)), ?_⟩
  intro j flavor x
  change ‖shellMultiPartial
      (shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor))
      (a, b) x‖ ≤ _
  rw [adaptedInfraredShellCovarianceInterpolation_multiPartial_rescale]
  exact infrared_scaledInverse_bound hC hc (hb j flavor) (infraredScale D.shell j)
    (by simp [infraredScale, D.shell.dStar.property]) (1 + (a + b)) x

/-- The adapted covariance spatial estimate through order `m`, including the corresponding
weighted lattice sum. Constants are uniform in scale and flavor. -/
@[expose] def AdaptedInfraredSpatialEstimates (D : AdaptedInfraredCutoffData)
    (m : ℕ) (C c : ℝ) : Prop :=
  ∀ a b : ℕ, a + b = m → ∀ j flavor,
    (∀ x, ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
      (a, b) x‖ ≤ C * infraredScale D.shell j ^ (1 + m) *
        Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x))) ∧
    (let g := fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
       (infraredScale D.shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
     infraredWeightedL1 (infraredScale D.shell j) c g ≤
       C * infraredScale D.shell j ^ m / infraredScale D.shell j)

/-- Each fixed derivative has both its position-space and weighted-lattice bounds. -/
theorem adaptedInfraredShellCovariance_uniform_weightedL1_multiPartial
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor,
      let g := fun x : ℤ × ℤ => shellMultiPartial
        (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D.shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
      infraredWeightedL1 (infraredScale D.shell j) c g ≤
        C * infraredScale D.shell j ^ (a + b) / infraredScale D.shell j := by
  obtain ⟨A, c, hA, hc, hb⟩ :=
    adaptedInfraredShellCovariance_uniform_bound_multiPartial D a b
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.shell.dStar.1 hc
    D.shell.dStar.property
  refine ⟨K * A, c, mul_pos hK hA, hc, ?_⟩
  intro j flavor
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsS : s ≤ D.shell.dStar.1 := infraredScale_le_dStar D.shell j
  have hpoint (x : ℤ × ℤ) :
      ‖(fun x : ℤ × ℤ => shellMultiPartial
        (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)) x‖ ≤
        (A * s ^ (1 + (a + b))) *
          Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    simpa [s] using hb j flavor (x.1, x.2)
  have h := hw s (A * s ^ (1 + (a + b)) ) hs hsS (by positivity)
    (fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)) hpoint
  refine ⟨h.1, h.2.trans ?_⟩
  have hpow : s ^ (1 + (a + b)) = s * s ^ (a + b) := by
    rw [pow_add]
    simp
  rw [hpow]
  dsimp [infraredWeightedL1] at h ⊢
  calc
    _ ≤ K * (A * (s * s ^ (a + b))) / s ^ 2 := by
      simpa [hpow, mul_assoc] using h.2
    _ = (K * A) * s ^ (a + b) / s := by field_simp [ne_of_gt hs]

/-- Rescaling changes the L¹ norm of the adapted multiplier by exactly its shell scale. -/
theorem adaptedInfraredShellMultiplier_integral_norm_rescale
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ =
      infraredScale D.shell j *
        ∫ q, ‖adaptedRescaledShellMultiplier D j flavor q‖ := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have he : (fun q => ‖adaptedRescaledShellMultiplier D j flavor q‖) =
      fun q => s * ‖adaptedInfraredShellMultiplier D j flavor (s • q)‖ := by
    funext q
    change ‖(s : ℂ) * adaptedInfraredShellMultiplier D j flavor (s * q.1, s * q.2)‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rfl
  rw [he, integral_const_mul]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖adaptedInfraredShellMultiplier D j flavor q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  rw [hscale]
  change _ = s * (s * ((s ^ 2)⁻¹ * _))
  field_simp

/-- A scale-uniform L¹ bound for the actual adapted shell multiplier. -/
theorem adaptedInfraredShellMultiplier_uniform_integral_norm
    (D : AdaptedInfraredCutoffData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ ≤
        C * infraredScale D.shell j := by
  obtain ⟨A, R, hA, hR, hj⟩ :=
    adaptedRescaledShellMultiplier_uniform_coordinate_jets D
  let radius := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  let K := Metric.closedBall (0 : ℝ × ℝ) radius
  let C := A * ((volume K).toReal + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D.shell j := by
    simp [infraredScale, D.shell.dStar.property]
  have hsm : ContDiff ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) :=
    adaptedRescaledShellMultiplier_contDiff D j flavor
  have hsup : Function.support (adaptedRescaledShellMultiplier D j flavor) ⊆ K := by
    simpa [K, radius] using adaptedRescaledShellMultiplier_support_ball D j flavor
  have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
    (isCompact_closedBall (0 : ℝ × ℝ) radius) hsup A hA.le (fun q => by
      simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
        shellPartialYIterate] using hj j flavor q 0 0)
  change (∫ q, ‖adaptedRescaledShellMultiplier D j flavor q‖) ≤
    A * (volume K).toReal at hbound
  rw [adaptedInfraredShellMultiplier_integral_norm_rescale]
  calc
    _ ≤ infraredScale D.shell j * (A * (volume K).toReal) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt hs)
    _ ≤ C * infraredScale D.shell j := by
      dsimp [C]
      nlinarith [mul_nonneg (le_of_lt hs) (by positivity : 0 ≤ A)]

/-- Any integrable multiplier supported on the adapted annulus has the source's concrete
plane-wave Gram factorization, with its L¹ norm controlling both vector norms. -/
theorem adaptedInfrared_hasGram_of_integral_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m) (hsupp : ∀ q, q ∉ adaptedInfraredMomentumAnnulus D j → m q = 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∫ q, ‖m q‖ ≤ B) :
    HasAdaptedInfraredGramRepresentation D j (shellInverseFourier m)
      (Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hmi : Integrable (fun q => (N : ℂ) * m q) μ :=
    (hm.const_mul (N : ℂ)).restrict
  obtain ⟨A, B', hinner, hA, hB'⟩ := infraredGram_representation hmi
  have hmass : (∫ q, ‖(N : ℂ) * m q‖ ∂μ) ≤ N * B := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [integral_const_mul]
    have he : (∫ q, ‖m q‖ ∂μ) = ∫ q, ‖m q‖ := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq, norm_zero])
    rw [he]
    exact mul_le_mul_of_nonneg_left hbound hN.le
  refine ⟨fun x => A ((x.1 : ℝ), (x.2 : ℝ)),
    fun y => B' ((y.1 : ℝ), (y.2 : ℝ)), ?_, ?_, ?_⟩
  · intro x y
    rw [← hinner]
    have he : (∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) -
          ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) ∂μ) =
        ∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) -
          ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq]; simp)
    rw [he]
    simp [shellInverseFourier, momentumPairing, N, Measure.volume_eq_prod,
      RCLike.real_smul_eq_coe_mul, ← integral_const_mul, mul_assoc]
  · intro x
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hA _).trans_le hmass
  · intro y
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hB' _).trans_le hmass

/-- Uniform annular Gram vectors for the actual adapted shell covariance, bounded by a constant
times `√s_j`. -/
theorem adaptedInfraredShellCovariance_uniform_gram
    (D : AdaptedInfraredCutoffData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasAdaptedInfraredGramRepresentation D j (adaptedInfraredShellCovariance D j flavor)
        (C * Real.sqrt (infraredScale D.shell j)) := by
  obtain ⟨B, hB, hbound⟩ := adaptedInfraredShellMultiplier_uniform_integral_norm D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let C := Real.sqrt (N * B)
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; exact Real.sqrt_pos.mpr (mul_pos hN hB)
  refine ⟨C, hC, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D.shell j := by simp [infraredScale, D.shell.dStar.property]
  have hm : Integrable (adaptedInfraredShellMultiplier D j flavor) :=
    (adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor)
  have hsupp (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      adaptedInfraredShellMultiplier D j flavor q = 0 :=
    adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq
  have hgram := adaptedInfrared_hasGram_of_integral_norm_le D j
    (adaptedInfraredShellMultiplier D j flavor) hm hsupp (B * infraredScale D.shell j)
    (mul_nonneg hB.le hs.le) (hbound j flavor)
  have hnorm : Real.sqrt (N * (B * infraredScale D.shell j)) =
      C * Real.sqrt (infraredScale D.shell j) := by
    rw [show N * (B * infraredScale D.shell j) = (N * B) * infraredScale D.shell j by ring,
      Real.sqrt_mul (mul_nonneg hN.le hB.le)]
  rw [hnorm] at hgram
  change HasAdaptedInfraredGramRepresentation D j
    (shellInverseFourier (adaptedInfraredShellMultiplier D j flavor))
    (C * Real.sqrt (infraredScale D.shell j))
  exact hgram

/-- All spatial derivative orders of the adapted covariance, with constants uniform over scales,
flavors, and multi-indices of each fixed total order. -/
theorem adaptedInfraredShellCovariance_uniform_spatial_order
    (D : AdaptedInfraredCutoffData) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ AdaptedInfraredSpatialEstimates D m C c := by
  classical
  choose A c hA hc hb using fun i : Fin (m + 1) =>
    adaptedInfraredShellCovariance_uniform_bound_multiPartial D i.val (m - i.val)
  let C₀ := 1 + ∑ i : Fin (m + 1), A i
  let c₀ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) => c i)
  have hC₀ : 0 < C₀ := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hA i).le)
    dsimp [C₀]
    linarith
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hc i
  have hci (i : Fin (m + 1)) : c₀ ≤ c i :=
    Finset.inf'_le (fun i : Fin (m + 1) => c i) (Finset.mem_univ i)
  have hAi (i : Fin (m + 1)) : A i ≤ C₀ := by
    have h := Finset.single_le_sum (f := fun i : Fin (m + 1) => A i)
      (fun i _ => (hA i).le) (Finset.mem_univ i)
    dsimp [C₀]
    linarith
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c₀ D.shell.dStar.1
    hc₀ D.shell.dStar.property
  let C := (K + 1) * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro a b hab j flavor
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hindex : m - i.val = b := by dsimp [i]; omega
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hdecay (x : ℝ × ℝ) :
      ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
        (a, b) x‖ ≤ C₀ * s ^ (1 + m) *
          Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
    have h := hb i j flavor x
    have hab' : i.val + b = m := by dsimp [i]; omega
    have h' :
        ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
          (a, b) x‖ ≤ A i * s ^ (1 + m) *
          Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := by
      simpa [i, hindex, hab, hab'] using h
    have hrate : Real.exp (-c i * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hr := Real.sqrt_nonneg (s * momentumNorm x)
      have hcdiff : 0 ≤ c i - c₀ := sub_nonneg.mpr (hci i)
      nlinarith [mul_nonneg hcdiff hr]
    calc
      _ ≤ A i * s ^ (1 + m) * Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := h'
      _ ≤ A i * s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_left hrate
          (mul_nonneg (hA i).le (pow_nonneg hs.le _))
      _ ≤ C₀ * s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        have hcoef : A i * s ^ (1 + m) ≤ C₀ * s ^ (1 + m) :=
          mul_le_mul_of_nonneg_right (hAi i) (by positivity)
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  let g : ℤ × ℤ → ℂ := fun x => shellMultiPartial
    (adaptedInfraredShellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
  have hdecayLattice (x : ℤ × ℤ) :
      ‖g x‖ ≤ C₀ * s ^ (1 + m) *
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    change ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
      (a, b) (x.1, x.2)‖ ≤ _
    exact hdecay (x.1, x.2)
  have hweighted := hw s (C₀ * s ^ (1 + m)) hs
    (infraredScale_le_dStar D.shell j) (by positivity) g hdecayLattice
  refine ⟨?_, ?_⟩
  · intro x
    have h := hdecay x
    have hfactor : C₀ ≤ (K + 1) * C₀ := by nlinarith [hK, hC₀]
    change ‖shellMultiPartial (adaptedInfraredShellCovarianceInterpolation D j flavor)
        (a, b) x‖ ≤ (K + 1) * C₀ * s ^ (1 + m) *
          Real.exp (-c₀ * Real.sqrt (s * momentumNorm x))
    calc
      _ ≤ C₀ * (s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x))) := by
        simpa [mul_assoc] using h
      _ ≤ ((K + 1) * C₀) *
          (s ^ (1 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x))) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := by ring
  · have hsum : Summable (fun x : ℤ × ℤ => Real.exp
        ((c₀ / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖) := hweighted.1
    have hpow : s ^ (1 + m) = s * s ^ m := by rw [pow_add]; simp
    have hL1 : infraredWeightedL1 s c₀ g ≤ K * C₀ * s ^ m / s := by
      calc
        _ ≤ K * (C₀ * s ^ (1 + m)) / s ^ 2 := hweighted.2
        _ = K * C₀ * s ^ m / s := by rw [hpow]; field_simp [ne_of_gt hs]
    have hfactor : K ≤ K + 1 := by linarith
    have hnonneg : 0 ≤ C₀ * s ^ m / s := by positivity
    have hL1' : infraredWeightedL1 s c₀ g ≤ (K + 1) * C₀ * s ^ m / s := by
      calc
        _ ≤ K * C₀ * s ^ m / s := hL1
        _ = K * (C₀ * s ^ m / s) := by ring
        _ ≤ (K + 1) * (C₀ * s ^ m / s) :=
          mul_le_mul_of_nonneg_right hfactor hnonneg
        _ = (K + 1) * C₀ * s ^ m / s := by ring
    refine ⟨?_, ?_⟩
    · simpa [g, s] using hsum
    · simpa [g, s, C] using hL1'

/-- The adapted linear shell multiplier is odd, since its numerator is even and its
linearized dispersion is odd. -/
theorem adaptedLinearInfraredShellMultiplier_neg
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    adaptedLinearInfraredShellMultiplier D j flavor (-q) =
      -adaptedLinearInfraredShellMultiplier D j flavor q := by
  have hcut : ∀ z, adaptedInfraredShellCutoff D j (-z) =
      adaptedInfraredShellCutoff D j z := by
    intro z
    simp only [adaptedInfraredShellCutoff, adaptedInfraredCutoff_even]
  by_cases hq : linearDispersion D.shell flavor q = 0
  · have hneg : linearDispersion D.shell flavor (-q) = 0 := by
      rw [linearDispersion_neg]
      simp [hq]
    simp [adaptedLinearInfraredShellMultiplier, hq, hneg]
  · have hneg : linearDispersion D.shell flavor (-q) ≠ 0 := by
      rw [linearDispersion_neg]
      exact neg_ne_zero.mpr hq
    simp [adaptedLinearInfraredShellMultiplier, hq, hneg, hcut,
      linearDispersion_neg, div_neg]

/-- The continuous interpolation of the adapted linear covariance is odd. -/
theorem adaptedLinearInfraredShellCovarianceInterpolation_neg
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) :
    adaptedLinearInfraredShellCovarianceInterpolation D j flavor (-x) =
      -adaptedLinearInfraredShellCovarianceInterpolation D j flavor x :=
  shellInverseFourierInterpolation_odd_of_odd
    (adaptedLinearInfraredShellMultiplier D j flavor)
    (adaptedLinearInfraredShellMultiplier_neg D j flavor) x

/-- The adapted linear covariance sampled on `ℤ²` is odd. -/
theorem adaptedLinearInfraredShellCovariance_neg
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    adaptedLinearInfraredShellCovariance D j flavor (-x) =
      -adaptedLinearInfraredShellCovariance D j flavor x := by
  have hat (y : ℤ × ℤ) :
      adaptedLinearInfraredShellCovarianceInterpolation D j flavor
        ((y.1 : ℝ), (y.2 : ℝ)) = adaptedLinearInfraredShellCovariance D j flavor y := by
    simp [adaptedLinearInfraredShellCovarianceInterpolation,
      adaptedLinearInfraredShellCovariance, shellInverseFourierInterpolation,
      shellInverseFourier, momentumPairing]
  rw [← hat (-x), ← hat x]
  simpa [Prod.neg_mk] using
    adaptedLinearInfraredShellCovarianceInterpolation_neg D j flavor
      ((x.1 : ℝ), (x.2 : ℝ))

/-- A unit-chart boundary point has zero actual adapted shell multiplier; the support lies
strictly inside the chart radius guaranteed. -/
theorem adaptedInfraredShellMultiplier_unitChart_boundary_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (adaptedInfraredShellMultiplier D j flavor) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hcomponent : |q.1| ≤ momentumNorm q ∧ |q.2| ≤ momentumNorm q := by
    constructor
    · exact (le_max_left |q.1| |q.2|).trans (momentumProductNorm_le q)
    · exact (le_max_right |q.1| |q.2|).trans (momentumProductNorm_le q)
  have hcoord : (i = 0 ∨ i = 1) := by fin_cases i <;> simp
  have hlarge : Real.pi ≤ momentumNorm q := by
    rcases hcoord with rfl | rfl
    · have h := hcomponent.1
      dsimp [q] at h
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
      nlinarith [Real.pi_pos]
    · have h := hcomponent.2
      dsimp [q] at h
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
      nlinarith [Real.pi_pos]
  have hsmallRadius (k : Fin 2) : shellLocalRadius D.shell.toShellDispersionData k ≤ 1 := by
    let S := shellLocalRadiusSet D.shell.toShellDispersionData k
    have hbounded : BddAbove S := ⟨1, fun r hr => hr.2⟩
    obtain ⟨r, c, hr, hc, hbound⟩ :=
      shellLocalLowerBounds_exists D.shell.toShellDispersionData k
    let r' := min r 1
    have hr' : 0 < r' := lt_min hr (by norm_num)
    have hrmem : r' ∈ S := by
      refine ⟨⟨hr', c, hc, ?_⟩, min_le_right _ _⟩
      intro p hp
      exact hbound p (Metric.ball_subset_ball (min_le_left _ _) hp)
    have hsupUpper : sSup S ≤ 1 := csSup_le ⟨r', hrmem⟩ (by
      intro t ht
      exact ht.2)
    have hsupLower : 0 ≤ sSup S := by
      have hrle : r' ≤ sSup S := le_csSup hbounded hrmem
      exact le_trans (le_of_lt hr') hrle
    unfold shellLocalRadius
    dsimp [S] at hsupUpper hsupLower ⊢
    linarith
  have hbound : 2 * infraredScale D.shell j *
      ‖D.A.symm.toContinuousLinearMap‖ < 1 := by
    have hs : infraredScale D.shell j ≤ D.shell.dStar.1 :=
      infraredScale_le_dStar D.shell j
    have hchart := D.adapted_chart_margin
    have hmin : min (shellLocalRadius D.shell.toShellDispersionData 0)
        (shellLocalRadius D.shell.toShellDispersionData 1) ≤ 1 :=
      (min_le_left _ _).trans (hsmallRadius 0)
    nlinarith [mul_le_mul_of_nonneg_right hs
      (norm_nonneg D.A.symm.toContinuousLinearMap)]
  have hnot : q ∉ adaptedInfraredMomentumAnnulus D j := by
    intro hmem
    change infraredScale D.shell j / 2 ≤ momentumNorm (D.A q) ∧
      momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j at hmem
    have hqnorm : ‖q‖ ≤ 2 * infraredScale D.shell j *
        ‖D.A.symm.toContinuousLinearMap‖ := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
          gcongr
          exact momentumProductNorm_le _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ *
            (2 * infraredScale D.shell j) :=
          mul_le_mul_of_nonneg_left hmem.2 (norm_nonneg _)
        _ = 2 * infraredScale D.shell j *
            ‖D.A.symm.toContinuousLinearMap‖ := by ring
    have hnorm : momentumNorm q ≤ Real.sqrt 2 * ‖q‖ :=
      momentumNorm_le_sqrt_two_mul_productNorm q
    have hsqrt : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hqsmall : ‖q‖ < 1 := lt_of_le_of_lt hqnorm hbound
    have hprod : Real.sqrt 2 * ‖q‖ < Real.sqrt 2 :=
      by simpa using mul_lt_mul_of_pos_left hqsmall hsqrtPos
    have hcontr : momentumNorm q < Real.pi := by
      calc
        momentumNorm q ≤ Real.sqrt 2 * ‖q‖ := hnorm
        _ < 2 := lt_of_lt_of_le hprod hsqrt
        _ < Real.pi := hpi
    linarith
  have hz := adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hnot
  simpa [infraredUnitChart, q] using hz

/-- Absolute summability of the adapted lattice covariance. -/
theorem adaptedInfraredShellCovariance_summable
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    Summable (adaptedInfraredShellCovariance D j flavor) := by
  obtain ⟨C, c, hC, hc, hweighted⟩ :=
    adaptedInfraredShellCovariance_uniform_weightedL1_multiPartial D 0 0
  have hs : Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
      (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
        ‖adaptedInfraredShellCovariance D j flavor x‖) := by
    simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      adaptedInfraredShellCovarianceInterpolation_at_lattice]
      using (hweighted j flavor).1
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have he : 1 ≤ Real.exp ((c / 2) * Real.sqrt
      (infraredScale D.shell j * momentumNorm (x.1, x.2))) :=
    Real.one_le_exp (by positivity)
  exact le_mul_of_one_le_left (norm_nonneg _) he

/-- Fourier reconstruction on the unit chart proves the unphased adapted shell has zero sum. -/
theorem adaptedInfraredShellCovariance_tsum_eq_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ∑' x : ℤ × ℤ, adaptedInfraredShellCovariance D j flavor x = 0 := by
  let f := infraredUnitChart (adaptedInfraredShellMultiplier D j flavor)
  have hf : Continuous f := (adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.comp
    (by fun_prop)
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → f x = 0 :=
    adaptedInfraredShellMultiplier_unitChart_boundary_zero D j flavor
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have heq (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) n =
        adaptedInfraredShellCovariance D j flavor (e n) := by
    rw [infraredUnitChart_fourierCoeff _ hz]
    have h := adaptedInfraredShellCovarianceInterpolation_at_lattice D j flavor (e n)
    convert h using 1
    simp [e, finTwoArrowEquiv, adaptedInfraredShellCovarianceInterpolation]
  have hcoeff : Summable
      (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift
        (infraredUnitChart (adaptedInfraredShellMultiplier D j flavor)))) := by
    have hh : UnitAddTorus.mFourierCoeff (infraredCentralTorusLift
        (infraredUnitChart (adaptedInfraredShellMultiplier D j flavor))) =
        fun n => adaptedInfraredShellCovariance D j flavor (e n) := funext heq
    rw [hh]
    exact (e.summable_iff).2 (adaptedInfraredShellCovariance_summable D j flavor)
  have hFourier := infraredCentralTorusLift_tsum hf hz hcoeff
  have hzero : f 0 = 0 := by
    change adaptedInfraredShellMultiplier D j flavor
      (2 * Real.pi * (0 : ℝ), 2 * Real.pi * (0 : ℝ)) = 0
    have harg : (2 * Real.pi * (0 : ℝ), 2 * Real.pi * (0 : ℝ)) = (0, 0) := by simp
    rw [harg]
    have hdisp : localDispersion D.shell flavor (0, 0) = 0 := by
      change D.shell.D (D.shell.p flavor + (0, 0)) = 0
      have hadd : D.shell.p flavor + (0, 0) = D.shell.p flavor := by
        ext <;> simp
      rw [hadd]
      exact D.shell.zero flavor
    simp [adaptedInfraredShellMultiplier, hdisp]
  simp_rw [heq] at hFourier
  rw [e.tsum_eq] at hFourier
  exact hFourier.trans hzero

/-- Complete adapted-cutoff covariance conclusion at §5.4.1 [`sec:infrared-scales`]: the actual `f_j/D_ω`
shells, their linear comparison and quadratic remainder, and the fixed-scale correction. -/
theorem secInfraredCancellation_adaptedCutoffCovariance
    (D : AdaptedInfraredCutoffData) :
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      AdaptedInfraredSpatialEstimates D m C c) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasAdaptedInfraredGramRepresentation D j
        (adaptedInfraredShellCovariance D j flavor)
        (C * Real.sqrt (infraredScale D.shell j))) ∧
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      AdaptedInfraredRemainderSpatialEstimates D m C c) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasAdaptedInfraredGramRepresentation D j
        (adaptedInfraredShellRemainder D j flavor)
        (C * infraredScale D.shell j)) ∧
    (∀ j flavor, adaptedInfraredShellRemainder D j flavor = fun x =>
      adaptedInfraredShellCovariance D j flavor x -
        adaptedLinearInfraredShellCovariance D j flavor x) ∧
    (∀ j flavor x, adaptedLinearInfraredShellCovariance D j flavor (-x) =
      -adaptedLinearInfraredShellCovariance D j flavor x) ∧
    (∀ j flavor, Summable (adaptedInfraredShellCovariance D j flavor) ∧
      ∑' x : ℤ × ℤ, adaptedInfraredShellCovariance D j flavor x = 0) ∧
    ((∀ j, IsGevreyTwo (adaptedInfraredCutoff D j)) ∧
      (∀ j q, adaptedInfraredCutoff D j (-q) = adaptedInfraredCutoff D j q) ∧
      (∀ q, ‖linearDispersion D.shell 1 q‖ = ‖linearDispersion D.shell 0 q‖) ∧
      (∀ j, IsGevreyTwo (adaptedInfraredShellCutoff D j)) ∧
      (∀ j q, adaptedInfraredShellCutoff D j (-q) = adaptedInfraredShellCutoff D j q) ∧
      (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f → IsGevreyTwo (fun x => f (D.A x))) ∧
      (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f → IsGevreyTwo (fun x => f (D.A.symm x))) ∧
      (∀ flavor, ContDiff ℝ ∞ (adaptedOuterCutoffCovariance D flavor))) ∧
    (∀ flavor n, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × ℝ,
      ‖adaptedOuterCutoffCovariance D flavor x‖ ≤ C / (1 + ‖x‖) ^ n) := by
  exact ⟨adaptedInfraredShellCovariance_uniform_spatial_order D,
    adaptedInfraredShellCovariance_uniform_gram D,
    adaptedInfraredShellRemainder_uniform_spatial_order D,
    adaptedInfraredShellRemainder_uniform_gram D,
    adaptedInfraredShellRemainder_eq_covariance_sub D,
    adaptedLinearInfraredShellCovariance_neg D,
    fun j flavor => ⟨adaptedInfraredShellCovariance_summable D j flavor,
      adaptedInfraredShellCovariance_tsum_eq_zero D j flavor⟩,
    secInfraredCancellation_adaptedCutoffCovariance_profileAndOuter D,
    fun flavor n => adaptedOuterCutoffCovariance_rapidPolynomialDecay D flavor n⟩

/-!
## `sec:critical-flow#adapted-cutoff-covariance`

Lean statement (verbatim):

```lean
theorem secInfraredCancellation_adaptedCutoffCovariance
 (D: AdaptedInfraredCutoffData):
 (∀ m: ℕ, ∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 AdaptedInfraredSpatialEstimates D m C c) ∧
 (∃ C: ℝ, 0 < C ∧ ∀ j flavor,
 HasAdaptedInfraredGramRepresentation D j
 (adaptedInfraredShellCovariance D j flavor)
 (C * Real.sqrt (infraredScale D.shell j))) ∧
 (∀ m: ℕ, ∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 AdaptedInfraredRemainderSpatialEstimates D m C c) ∧
 (∃ C: ℝ, 0 < C ∧ ∀ j flavor,
 HasAdaptedInfraredGramRepresentation D j
 (adaptedInfraredShellRemainder D j flavor)
 (C * infraredScale D.shell j)) ∧
 (∀ j flavor, adaptedInfraredShellRemainder D j flavor = fun x =>
 adaptedInfraredShellCovariance D j flavor x -
 adaptedLinearInfraredShellCovariance D j flavor x) ∧
 (∀ j flavor x, adaptedLinearInfraredShellCovariance D j flavor (-x) =
 -adaptedLinearInfraredShellCovariance D j flavor x) ∧
 (∀ j flavor, Summable (adaptedInfraredShellCovariance D j flavor) ∧
 ∑' x: ℤ × ℤ, adaptedInfraredShellCovariance D j flavor x = 0) ∧
 ((∀ j, IsGevreyTwo (adaptedInfraredCutoff D j)) ∧
 (∀ j q, adaptedInfraredCutoff D j (-q) = adaptedInfraredCutoff D j q) ∧
 (∀ q, ‖linearDispersion D.shell 1 q‖ = ‖linearDispersion D.shell 0 q‖) ∧
 (∀ j, IsGevreyTwo (adaptedInfraredShellCutoff D j)) ∧
 (∀ j q, adaptedInfraredShellCutoff D j (-q) = adaptedInfraredShellCutoff D j q) ∧
 (∀ f: ℝ × ℝ → ℂ, IsGevreyTwo f → IsGevreyTwo (fun x => f (D.A x))) ∧
 (∀ f: ℝ × ℝ → ℂ, IsGevreyTwo f → IsGevreyTwo (fun x => f (D.A.symm x))) ∧
 (∀ flavor, ContDiff ℝ ∞ (adaptedOuterCutoffCovariance D flavor))) ∧
 (∀ flavor n, ∃ C: ℝ, 0 < C ∧ ∀ x: ℝ × ℝ,
 ‖adaptedOuterCutoffCovariance D flavor x‖ ≤ C / (1 + ‖x‖) ^ n)
```

- Reflection, opposite roots, the linearized relation, invertible `A`, and `|L_+(q)|=|Aq|`:
 the fields of `AdaptedInfraredCutoffData`; its two strict scale margins encode the
 smallness of the initial scale `s₀` (§5.4.1 [`sec:infrared-scales`]).
- Scale, derivative order, and flavor quantifiers: `m`, `j`, and `flavor` occur in the two
 spatial estimates, the two Gram clauses, the remainder identity, oddness, and zero-sum clauses.
- Transferred shell spatial decay and annular Gram vectors: the first two major conjuncts, with
 `adaptedInfraredMomentumAnnulus D j` in the Gram representation.
- Quadratic remainder spatial decay, its annular Gram representation, and its defining difference
 from the linear comparison: the third through fifth major conjuncts.
- Antisymmetry of the linear comparison and absolute summability with zero total mass: the sixth
 and seventh major conjuncts.
- Even cutoffs, equal radial norms, Gevrey coordinate transport, and smoothness of the fixed-scale
 outer covariance: the eighth major conjunct, proved by the profile-and-outer ingredient.
- Rapid polynomial spatial decay of the fixed-scale outer correction: the final conjunct, proved
 from compact momentum support and repeated directional integration by parts.
- Source: §5.4.1 [`sec:infrared-scales`]; graph node
 `sec:critical-flow#adapted-cutoff-covariance`.

-/

/-- The honeycomb differential, expressed in Euclidean real coordinates, is invertible. -/
noncomputable def honeycombAdaptedCoordinateMap : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    Complex.equivRealProdCLM.toContinuousLinearMap.comp
      (honeycombShellDifferentialAt (honeycombShellPoint 0))
  have hbij : Function.Bijective L := by
    constructor
    · intro x y hxy
      apply (honeycombShellDifferential_bijective 0).1
      apply Complex.equivRealProdCLM.injective
      exact hxy
    · intro y
      obtain ⟨z, hz⟩ := Complex.equivRealProdCLM.surjective y
      obtain ⟨x, hx⟩ := (honeycombShellDifferential_bijective 0).2 z
      refine ⟨x, ?_⟩
      change Complex.equivRealProdCLM (honeycombShellDifferentialAt
        (honeycombShellPoint 0) x) = y
      rw [hx, hz]
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- The chosen chart scale after applying the honeycomb linearization, as required. -/
noncomputable def honeycombAdaptedCutoffScale : ℝ :=
  min honeycombInfraredShellData.dStar.1
    (min
      (min (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 0)
        (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 1) /
          (4 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1))
      (momentumTorusDistance (honeycombInfraredShellData.p 0)
        (honeycombInfraredShellData.p 1) /
          (32 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1)))

/-- The post-linearization honeycomb scale is positive and satisfies the chart and separation
margins. -/
theorem honeycombAdaptedCutoffScale_spec :
    0 < honeycombAdaptedCutoffScale ∧
    honeycombAdaptedCutoffScale ≤ honeycombInfraredShellData.dStar.1 ∧
    2 * honeycombAdaptedCutoffScale *
        ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ <
      min (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 0)
        (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 1) ∧
    2 * honeycombAdaptedCutoffScale *
        ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ <
      momentumTorusDistance (honeycombInfraredShellData.p 0)
        (honeycombInfraredShellData.p 1) / 8 := by
  let M := max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1
  let r := min (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 0)
    (shellLocalRadius honeycombInfraredShellData.toShellDispersionData 1)
  let δ := momentumTorusDistance (honeycombInfraredShellData.p 0)
    (honeycombInfraredShellData.p 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hnorm : ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ ≤ M :=
    le_max_left _ _
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (shellLocalRadius_pos honeycombInfraredShellData.toShellDispersionData 0)
      (shellLocalRadius_pos honeycombInfraredShellData.toShellDispersionData 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    have h := honeycombInfraredShellData.zero_separation
    exact lt_trans
      (mul_pos (by norm_num : (0 : ℝ) < 8)
        honeycombInfraredShellData.dStar.property) h
  have hs : 0 < honeycombAdaptedCutoffScale := by
    have hdenR : 0 < 4 * M := by positivity
    have hdenδ : 0 < 32 * M := by positivity
    have hrFrac : 0 < r / (4 * M) := div_pos hr hdenR
    have hδFrac : 0 < δ / (32 * M) := div_pos hδ hdenδ
    dsimp [honeycombAdaptedCutoffScale, r, δ, M]
    exact lt_min honeycombInfraredShellData.dStar.property
      (lt_min hrFrac hδFrac)
  have hsr : honeycombAdaptedCutoffScale ≤ r / (4 * M) := by
    dsimp [honeycombAdaptedCutoffScale, r, δ, M]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hsδ : honeycombAdaptedCutoffScale ≤ δ / (32 * M) := by
    dsimp [honeycombAdaptedCutoffScale, r, δ, M]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hs, ?_, ?_, ?_⟩
  · exact min_le_left _ _
  · change 2 * honeycombAdaptedCutoffScale *
      ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ < r
    have hprod : honeycombAdaptedCutoffScale *
        ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ ≤ r / 4 := by
      calc
        _ ≤ (r / (4 * M)) * M :=
          mul_le_mul hsr hnorm (norm_nonneg _) (by positivity)
        _ = r / 4 := by field_simp [ne_of_gt hM]
    nlinarith [hr]
  · change 2 * honeycombAdaptedCutoffScale *
      ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ < δ / 8
    have hprod : honeycombAdaptedCutoffScale *
        ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ ≤ δ / 32 := by
      calc
        _ ≤ (δ / (32 * M)) * M :=
          mul_le_mul hsδ hnorm (norm_nonneg _) (by positivity)
        _ = δ / 32 := by field_simp [ne_of_gt hM]
    nlinarith [hδ]

/-- The honeycomb shell with the scale reduced after selecting its invertible adapted chart. -/
@[expose] noncomputable def honeycombAdaptedInfraredShellData : InfraredShellData :=
  { honeycombInfraredShellData with
    dStar := ⟨honeycombAdaptedCutoffScale, honeycombAdaptedCutoffScale_spec.1⟩
    chart_radius := by
      have hs := honeycombAdaptedCutoffScale_spec.2.1
      exact lt_of_le_of_lt (by nlinarith [hs]) honeycombInfraredShellData.chart_radius
    dStar_small := by
      intro flavor
      have hs := honeycombAdaptedCutoffScale_spec.2.1
      exact lt_of_le_of_lt (by nlinarith [hs])
        (honeycombInfraredShellData.dStar_small flavor)
    zero_separation := by
      have hδ : 0 < momentumTorusDistance (honeycombInfraredShellData.p 0)
          (honeycombInfraredShellData.p 1) := by
        have h := honeycombInfraredShellData.zero_separation
        linarith [honeycombInfraredShellData.dStar.property]
      have hsδ : honeycombAdaptedCutoffScale ≤
          momentumTorusDistance (honeycombInfraredShellData.p 0)
            (honeycombInfraredShellData.p 1) /
              (32 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1) := by
        dsimp [honeycombAdaptedCutoffScale]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hMpos : 0 < max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1 :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hM : 1 ≤ max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1 :=
        le_max_right _ _
      have hs8 : 8 * honeycombAdaptedCutoffScale ≤
          8 * (momentumTorusDistance (honeycombInfraredShellData.p 0)
            (honeycombInfraredShellData.p 1) /
              (32 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1)) :=
        mul_le_mul_of_nonneg_left hsδ (by norm_num)
      calc
        8 * honeycombAdaptedCutoffScale ≤
            8 * (momentumTorusDistance (honeycombInfraredShellData.p 0)
              (honeycombInfraredShellData.p 1) /
                (32 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1)) := hs8
        _ = momentumTorusDistance (honeycombInfraredShellData.p 0)
              (honeycombInfraredShellData.p 1) /
                (4 * max ‖honeycombAdaptedCoordinateMap.symm.toContinuousLinearMap‖ 1) := by
          field_simp [ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 4) hMpos)]; ring
        _ ≤ momentumTorusDistance (honeycombInfraredShellData.p 0)
              (honeycombInfraredShellData.p 1) / 4 := by
          apply div_le_div_of_nonneg_left (le_of_lt hδ) (by norm_num : (0 : ℝ) < 4)
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hM)]
        _ < momentumTorusDistance (honeycombInfraredShellData.p 0)
              (honeycombInfraredShellData.p 1) := by linarith
  }

/-- The concrete honeycomb dispersion and its adapted linearizing equivalence form valid 
cutoff data. -/
@[expose] noncomputable def honeycombAdaptedInfraredCutoffData : AdaptedInfraredCutoffData where
  shell := honeycombAdaptedInfraredShellData
  dispersion_reflection := by
    intro k
    change honeycombShellSymbol (-k) = star (honeycombShellSymbol k)
    have hExp (x : ℝ) : Complex.exp (-(Complex.I * (x : ℂ))) =
        star (Complex.exp (Complex.I * (x : ℂ))) := by
      rw [Complex.star_def]
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    simp [honeycombShellSymbol, hExp]
  opposite_zeros := by
    change honeycombShellPoint 1 = -honeycombShellPoint 0
    simp [honeycombShellPoint]
  linear_minus_reflection := by
    intro q
    change honeycombShellDifferentialAt (honeycombShellPoint 1) q =
      -star (honeycombShellDifferentialAt (honeycombShellPoint 0) q)
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      rw [(honeycombShellDifferential_components 1 q).1,
        (honeycombShellDifferential_components 0 q).1]
      simp
    · simp only [Complex.neg_im, Complex.star_def, Complex.conj_im]
      rw [(honeycombShellDifferential_components 1 q).2,
        (honeycombShellDifferential_components 0 q).2]
      simp
  A := honeycombAdaptedCoordinateMap
  adapted_chart_margin := by
    exact honeycombAdaptedCutoffScale_spec.2.2.1
  adapted_separation_margin := by
    exact honeycombAdaptedCutoffScale_spec.2.2.2
  linear_plus_coordinates := by
    intro q
    have hA : honeycombAdaptedCoordinateMap q = Complex.equivRealProdCLM
        (honeycombShellDifferentialAt (honeycombShellPoint 0) q) := rfl
    change honeycombShellDifferentialAt (honeycombShellPoint 0) q =
      ((honeycombAdaptedCoordinateMap q).1 : ℂ) + Complex.I *
        (honeycombAdaptedCoordinateMap q).2
    have hs : Complex.equivRealProdCLM.symm (honeycombAdaptedCoordinateMap q) =
        honeycombShellDifferentialAt (honeycombShellPoint 0) q := by
      rw [hA]
      exact Complex.equivRealProdCLM.symm_apply_apply _
    rw [← hs, Complex.equivRealProdCLM_symm_apply]
    ring
  linear_plus_norm := by
    intro q
    change ‖honeycombShellDifferentialAt (honeycombShellPoint 0) q‖ =
      momentumNorm (Complex.equivRealProdCLM
        (honeycombShellDifferentialAt (honeycombShellPoint 0) q))
    change ‖honeycombShellDifferentialAt (honeycombShellPoint 0) q‖ =
      momentumNorm (Complex.equivRealProd
        (honeycombShellDifferentialAt (honeycombShellPoint 0) q))
    have hn (z : ℂ) : momentumNorm (Complex.equivRealProd z) = ‖z‖ := by
      simp [momentumNorm, Complex.equivRealProd, Complex.norm_def, Complex.normSq]
      congr 1; ring
    exact (hn _).symm

/-- The adapted chart preserves the original honeycomb shell symbol. -/
theorem honeycombAdaptedInfraredCutoffData_symbol :
    honeycombAdaptedInfraredCutoffData.shell.D = honeycombInfraredShellData.D := by
  simp [honeycombAdaptedInfraredCutoffData, honeycombAdaptedInfraredShellData]

#check secInfraredCancellation_adaptedCutoffCovariance honeycombAdaptedInfraredCutoffData

end TiltedIsing.Impl.RG

end
