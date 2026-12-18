-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothDensity
public import TiltedIsing.Impl.Transfer.LastModeMovingResidualCell
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualDensity
import Mathlib.Tactic

/-! # The torus-independent normalization density of a sampled history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory

/-- The quadratic density after the bare annulus, in the normalization of
the Fourier-torus Haar measure (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_sampledQuadraticDensity
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
      (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let residual j := ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
  ((∑' j, smooth j) + (∑' j, residual j)) / ((2 * Real.pi)^2 : ℝ)

/-- The zero-source bulk scalar is the sum of the ultraviolet vacuum,
all sampled planar shell vacua and the quadratic density. Its data are
fixed before the torus, character or finite source support
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_sampledBulkScalar
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (ρ cGram : ℝ) (Δuv : ℂ) : ℂ :=
  letI := jetF54SamplingKernel D
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
  let G := sourceRGIntegration D g
  let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ
    (infraredScale D.shell j) cGram r (G.flowInput D.shell A V j)
  Δuv + Δvac + lastMode_sampledQuadraticDensity D H

private theorem sampledDensity_tsum_le_of_geometric (f : ℕ → ℂ) (K : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ K * (1 / 4 : ℝ)^j) :
    Summable (fun j => ‖f j‖) ∧ ‖∑' j, f j‖ ≤ K * (4 / 3) := by
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hg := hgeo.mul_left K
  have h := hg.of_nonneg_of_le (fun j => norm_nonneg (f j)) hf
  refine ⟨h, (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum hf hg).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- Uniform bound for the sampled quadratic density from the residual
logarithm's first-order zero and the reference ratios. Both series
are absolutely summable at the successor cutoff (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledQuadraticDensity_le_of_pointwiseResidual
    (I sMax b : ℝ) (hI : 0 ≤ I) (hsMax : 0 ≤ sMax) (hb : 0 ≤ b)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (η : ℝ)
    (hη : 0 ≤ η) (hηmax : η ≤ 1 / 4)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ I) (hScale : D.shell.dStar.1 ≤ sMax) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, |R.z (j + 1)| ≤ η) →
    (∀ j ν k, ‖lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k‖ ≤
      b * |R.z (j + 1)| * (R.Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) →
    ‖lastMode_sampledQuadraticDensity D H‖ ≤
      ((16 * I^2 * sMax^2 + 8 * b * I^3 * sMax^3) * (4 / 3) / (2 * Real.pi)^2) * η := by
  intro _ R hratio hResidual
  let s := infraredScale D.shell
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hZ (j : ℕ) : (3 / 4 : ℝ)^j ≤ R.Z j := by
    induction j with
    | zero => rw [pow_zero, R.Z_zero]
    | succ j ih =>
      rw [pow_succ, (R.step j).2]
      have h := (abs_le.mp ((hratio j).trans hηmax)).1
      exact mul_le_mul ih (by linarith) (by norm_num) ((pow_nonneg (by norm_num) j).trans ih)
  have hZpos (j : ℕ) : 0 < R.Z j := (pow_pos (by norm_num) j).trans_le (hZ j)
  have hsInv (j : ℕ) : (R.Z j)⁻¹ * s (j + 1) ≤ sMax := by
    refine (mul_le_mul (inv_anti₀ (pow_pos (by norm_num) j) (hZ j))
      (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ j)) (hs (j + 1)) (by positivity)).trans ?_
    change ((3 / 4 : ℝ)^j)⁻¹ * (D.shell.dStar.1 / (2 : ℝ)^j) ≤ sMax
    rw [div_eq_mul_inv D.shell.dStar.1, ← inv_pow (3 / 4 : ℝ) j, ← inv_pow (2 : ℝ) j,
      mul_left_comm, ← mul_pow]
    norm_num
    exact (mul_le_of_le_one_right D.shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hScale
  have hsSq (j : ℕ) : (s (j + 1))^2 ≤ sMax^2 * (1 / 4 : ℝ)^j := by
    calc
      _ ≤ (s j)^2 :=
        pow_le_pow_left₀ (hs (j + 1)) (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ j)) 2
      _ ≤ (sMax / (2 : ℝ)^j)^2 := pow_le_pow_left₀ (hs j)
        (div_le_div_of_nonneg_right hScale (by positivity)) 2
      _ = _ := by
        rw [div_pow, div_eq_mul_inv, ← pow_mul, mul_comm j 2, pow_mul, ← inv_pow]
        norm_num
  let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
      (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let residual j := ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
  have hSmooth (j : ℕ) : ‖smooth j‖ ≤ (16 * I^2 * sMax^2 * η) * (1 / 4 : ℝ)^j := by
    have hSingle (ν : Fin 2) : ‖∫ k : FourierTorus,
        lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
          (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))‖ ≤
        8 * η * (I * s (j + 1))^2 := by
      apply (lastMode_smoothGridLog_integral_le D (j + 1) _ ((hratio j).trans
        (hηmax.trans (by norm_num))) _).trans
      have hrad : 0 ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * s (j + 1) :=
        mul_nonneg (by positivity) (hs (j + 1))
      have hrad' := pow_le_pow_left₀ hrad (mul_le_mul_of_nonneg_right hInv (hs (j + 1))) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hratio j) (by norm_num)) hrad'
        (sq_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _ν : Fin 2, 8 * η * (I * s (j + 1))^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hSingle ν)
      _ = (16 * I^2 * η) * (s (j + 1))^2 := by rw [Fin.sum_univ_two]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsSq j) (by positivity)).trans_eq (by ring)
  have hRes (j : ℕ) : ‖residual j‖ ≤ (8 * b * I^3 * sMax^3 * η) * (1 / 4 : ℝ)^j := by
    have hSingle (ν : Fin 2) : ‖∫ k, lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1))
        (j + 1) ν k‖ ≤ 4 * b * I^3 * sMax * η * (s (j + 1))^2 := by
      refine (lastMode_residual_integral_le D _ _ _ ν hb (hZpos j) (hResidual j ν)).trans ?_
      calc
        _ ≤ 4 * b * |R.z (j + 1)| * (R.Z j)⁻¹ * (I * s (j + 1))^3 := by
          have hs₀ := hs (j + 1)
          have hz₀ := hZpos j
          gcongr
        _ = (4 * b * I^3 * (s (j + 1))^2) * (|R.z (j + 1)| * ((R.Z j)⁻¹ * s (j + 1))) := by ring
        _ ≤ (4 * b * I^3 * (s (j + 1))^2) * (η * sMax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hratio j) (hsInv j)
            (mul_nonneg (inv_nonneg.mpr (hZpos j).le) (hs (j + 1))) hη) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ _ν : Fin 2, 4 * b * I^3 * sMax * η * (s (j + 1))^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hSingle ν)
      _ = (8 * b * I^3 * sMax * η) * (s (j + 1))^2 := by rw [Fin.sum_univ_two]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsSq j) (by positivity)).trans_eq (by ring)
  have hsm := (sampledDensity_tsum_le_of_geometric smooth _ hSmooth).2
  have hres := (sampledDensity_tsum_le_of_geometric residual _ hRes).2
  change ‖((∑' j, smooth j) + (∑' j, residual j)) / ((2 * Real.pi)^2 : ℝ)‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add hsm hres)) (sq_nonneg _)).trans_eq (by ring)

/-- Common bounds for the three density terms give the zero-source bound
on the sampled bulk scalar. The planar bounds refer to the same
compensated input used for the finite vacuum comparison
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledBulkScalar_le_of_vacuumBounds
    (Cuv Cv I sMax b E : ℝ)
    (hI : 0 ≤ I) (hsMax : 0 ≤ sMax) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (ρ cGram δ : ℝ) (Δuv : ℂ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ I) (hScale : D.shell.dStar.1 ≤ sMax)
    (hSmall : E * δ^2 ≤ 1 / 4) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    letI := jetF54SamplingKernel D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let G := sourceRGIntegration D g
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ
      (infraredScale D.shell j) cGram r (G.flowInput D.shell A V j)
    let Cquad := (16 * I^2 * sMax^2 + 8 * b * I^3 * sMax^3) * (4 / 3) / (2 * Real.pi)^2
    (∀ j, |R.z (j + 1)| ≤ E * δ^2) →
    (∀ j ν k, ‖lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k‖ ≤
      b * |R.z (j + 1)| * (R.Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) →
    ‖Δuv‖ ≤ Cuv * δ → ‖Δvac‖ ≤ Cv * δ →
    ‖lastMode_sampledBulkScalar D V H ρ cGram Δuv‖ ≤ (Cuv + Cv + Cquad * E) * δ := by
  intro _ R Dh g A G Δvac Cquad hratios hResidual hUV hVac
  have hquad := lastMode_sampledQuadraticDensity_le_of_pointwiseResidual I sMax b hI hsMax hb
    D H (E * δ^2) (by positivity) hSmall hInv hScale hratios hResidual
  have hsq : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hCquad : 0 ≤ Cquad := by dsimp only [Cquad]; positivity
  change ‖Δuv + Δvac + lastMode_sampledQuadraticDensity D H‖ ≤ _
  calc
    _ ≤ Cuv * δ + Cv * δ + Cquad * (E * δ^2) :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hUV hVac)) hquad)
    _ = (Cuv + Cv) * δ + (Cquad * E) * δ^2 := by ring
    _ ≤ (Cuv + Cv) * δ + (Cquad * E) * δ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (mul_nonneg hCquad hE))
    _ = _ := by ring

/-- The two smooth deleted-mode factors cancel the terminal Berezin
Jacobian on the sampled reference normalization. This uses the actual
`Z₀ = 1` recursion and the successor cutoff (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledDeletedLogs_cancel_jacobian
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (J : ℕ) (N : ℂ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j ≤ J, 0 < R.Z j) →
    Complex.exp (-(2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ)))) *
      ((R.Z J : ℂ) / N) ^ 2 = (N ^ 2)⁻¹ := by
  intro R hZ
  have hratio (j : ℕ) (hj : j < J) : 1 + (R.z (j + 1) : ℂ) ≠ 0 := by
    intro hz
    have he : (R.Z (j + 1) : ℂ) = (R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ)) := by
      exact_mod_cast (R.step j).2
    rw [hz, mul_zero] at he
    exact (Complex.ofReal_ne_zero.mpr (hZ (j + 1) hj).ne') he
  have hprod (l : ℕ) :
      (∏ j ∈ Finset.range l, (1 + (R.z (j + 1) : ℂ))) = (R.Z l : ℂ) := by
    induction l with
    | zero => simp [R.Z_zero]
    | succ l ih =>
      rw [Finset.prod_range_succ, ih]
      exact_mod_cast (R.step l).2.symm
  have hlogs :
      Complex.exp (-(2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ)))) =
        (∏ j ∈ Finset.range J, ((1 + (R.z (j + 1) : ℂ)) ^ 2))⁻¹ := by
    rw [Complex.exp_neg, Finset.mul_sum, Complex.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [two_mul, Complex.exp_add, Complex.exp_log (hratio j (Finset.mem_range.mp hj)), pow_two]
  rw [hlogs, Finset.prod_pow, hprod, div_pow, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hZ J le_rfl).ne')), one_mul]

end TiltedIsing.Impl.Transfer
