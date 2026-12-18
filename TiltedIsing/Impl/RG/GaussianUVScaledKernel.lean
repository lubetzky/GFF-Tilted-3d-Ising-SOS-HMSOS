-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVFiniteModeCarrier
public import TiltedIsing.Impl.RG.GaussianUVInputRevised
public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # Unit multiplier and the signed adapted kernel -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open scoped FourierTransform

private theorem packet8UVP180_sigma_pos (D : AdaptedInfraredCutoffData) :
    0 < packet8UVLengthUnit D := by
  unfold packet8UVLengthUnit
  exact div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))

private theorem packet8UVP180_mode_ne (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) : adaptedMode L n ≠ 0 :=
  adaptedMode_ne_zero hL n

private theorem packet8UVP180_scaled_momentumNorm
    (D : AdaptedInfraredCutoffData) {L : ℝ} (n : ℤ × ℤ) :
    momentumNorm ((adaptedMode L n).1 / packet8UVLengthUnit D,
      (adaptedMode L n).2 / packet8UVLengthUnit D) =
      (packet8UVLengthUnit D)⁻¹ * momentumNorm (adaptedMode L n) := by
  have hσ : 0 < packet8UVLengthUnit D := packet8UVP180_sigma_pos D
  simpa [div_eq_mul_inv, mul_comm] using
    momentumNorm_scale (adaptedMode L n) (packet8UVLengthUnit D)⁻¹
      (inv_pos.mpr hσ)

private theorem packet8UVP180_planeNorm_scaled
    (D : AdaptedInfraredCutoffData) {L : ℝ} (n : ℤ × ℤ) :
    planeNorm (adaptedMode L n) = packet8UVLengthUnit D *
      momentumNorm ((adaptedMode L n).1 / packet8UVLengthUnit D,
        (adaptedMode L n).2 / packet8UVLengthUnit D) := by
  have hσ : 0 < packet8UVLengthUnit D := packet8UVP180_sigma_pos D
  rw [show planeNorm (adaptedMode L n) = momentumNorm (adaptedMode L n) by rfl,
    packet8UVP180_scaled_momentumNorm]
  field_simp [ne_of_gt hσ]

private theorem packet8UVP180_radius_formula (N : ℤ) :
    gmt20NativeUVRadius N = 2 * (2 : ℝ)^N := by
  unfold gmt20NativeUVRadius
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private theorem packet8UVP180_initialRadius_eq (D : AdaptedInfraredCutoffData) :
    packet7InitialRadius D = 2 * packet8UVLengthUnit D := by
  unfold packet7InitialRadius packet8UVLengthUnit
  ring

private theorem packet8UVP180_scale_pow
    (D : AdaptedInfraredCutoffData) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    (2 : ℝ)^N = packet8UVLengthUnit D * Real.rpow 2 ((j : ℝ) + θ) := by
  have hσ : 0 < packet8UVLengthUnit D := packet8UVP180_sigma_pos D
  have hlog : Real.rpow 2 (Real.logb 2 (packet8UVLengthUnit D)) =
      packet8UVLengthUnit D :=
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hσ
  have hN : (N : ℝ) = (j : ℝ) + θ +
      Real.logb 2 (packet8UVLengthUnit D) := by linarith
  calc
    (2 : ℝ)^N = Real.rpow 2 (N : ℝ) := (Real.rpow_intCast 2 N).symm
    _ = Real.rpow 2 ((j : ℝ) + θ + Real.logb 2 (packet8UVLengthUnit D)) := by
      rw [hN]
    _ = Real.rpow 2 ((j : ℝ) + θ) *
        Real.rpow 2 (Real.logb 2 (packet8UVLengthUnit D)) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    _ = packet8UVLengthUnit D * Real.rpow 2 ((j : ℝ) + θ) := by
      rw [hlog]
      ring

private theorem packet8UVP180_nat_rpow (j : ℕ) :
    Real.rpow 2 (j : ℝ) = (2 : ℝ)^j := by
  exact Real.rpow_natCast 2 j

private theorem packet8UVP180_radius_at_scale
    (D : AdaptedInfraredCutoffData) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    gmt20NativeUVRadius N =
      (packet7InitialRadius D * (2 : ℝ)^j) * Real.rpow 2 θ := by
  have hpow := packet8UVP180_scale_pow D N j hscale
  calc
    gmt20NativeUVRadius N = 2 * (2 : ℝ)^N :=
      packet8UVP180_radius_formula N
    _ = 2 * (packet8UVLengthUnit D * Real.rpow 2 ((j : ℝ) + θ)) := by rw [hpow]
    _ = 2 * (packet8UVLengthUnit D *
        (Real.rpow 2 (j : ℝ) * Real.rpow 2 θ)) := by
      exact congrArg (fun r : ℝ => 2 * (packet8UVLengthUnit D * r))
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _)
    _ = (packet7InitialRadius D * (2 : ℝ)^j) * Real.rpow 2 θ := by
      rw [packet8UVP180_initialRadius_eq, packet8UVP180_nat_rpow]
      ring

private theorem packet8UVP180_cutRadius_eq
    (D : AdaptedInfraredCutoffData) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N) =
      packet7InitialRadius D * (2 : ℝ)^j := by
  have htheta : 1 ≤ Real.rpow 2 θ := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : 1 ≤ (2 : ℝ)) hθ
    simpa using h
  rw [packet8UVP180_radius_at_scale D N j hscale]
  apply min_eq_left
  have hbase : 0 ≤ packet7InitialRadius D * (2 : ℝ)^j := by
    have hσ := packet8UVP180_sigma_pos D
    rw [packet8UVP180_initialRadius_eq]
    positivity
  calc
    packet7InitialRadius D * (2 : ℝ)^j =
        (packet7InitialRadius D * (2 : ℝ)^j) * 1 := by ring
    _ ≤ (packet7InitialRadius D * (2 : ℝ)^j) * Real.rpow 2 θ :=
      mul_le_mul_of_nonneg_left htheta hbase

private theorem packet8UVP180_cutoff_identity
    (D : AdaptedInfraredCutoffData) {L : ℝ} (N : ℤ)
    (j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) (n : ℤ × ℤ) :
    packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
      (packet7C3Parameters D).irCutoff
        (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
        0 (adaptedMode L n) =
      packet8GaussianPartialShellCutoff D j θ
        ((adaptedMode L n).1 / packet8UVLengthUnit D,
          (adaptedMode L n).2 / packet8UVLengthUnit D) := by
  let P := packet7C3Parameters D
  let σ := packet8UVLengthUnit D
  have hσ : 0 < σ := packet8UVP180_sigma_pos D
  have hscalePow := packet8UVP180_scale_pow D N j hscale
  have hN : (N : ℝ) = (j : ℝ) + θ + Real.logb 2 σ := by
    change (N : ℝ) = (j : ℝ) + θ + Real.logb 2 (packet8UVLengthUnit D)
    linarith
  have hcutRadius := packet8UVP180_cutRadius_eq D N j hθ hscale
  have hupper : packet7C3UVProfile.cutoff P L N n =
      P.chi (Real.rpow 2 (-(j : ℝ) - θ) *
        momentumNorm ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ)) := by
    rw [packet7C3_uvCutoff_eq, P.uvCutoff_eq]
    have hmodeNorm := packet8UVP180_planeNorm_scaled D (L := L) n
    have hpowInv : (2 : ℝ)^(-N) * σ = Real.rpow 2 (-(j : ℝ) - θ) := by
      have hlog : Real.rpow 2 (Real.logb 2 σ) = σ :=
        Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hσ
      have hneglog : Real.rpow 2 (-Real.logb 2 σ) = σ⁻¹ := by
        calc
          Real.rpow 2 (-Real.logb 2 σ) =
              (Real.rpow 2 (Real.logb 2 σ))⁻¹ :=
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
          _ = σ⁻¹ := by rw [hlog]
      have hcast : (2 : ℝ)^(-N) = Real.rpow 2 (-(N : ℝ)) := by
        simpa using (Real.rpow_intCast 2 (-N)).symm
      calc
        (2 : ℝ)^(-N) * σ = Real.rpow 2 (-(N : ℝ)) * σ := by rw [hcast]
        _ = Real.rpow 2 (-((j : ℝ) + θ + Real.logb 2 σ)) * σ := by rw [hN]
        _ = (Real.rpow 2 (-((j : ℝ) + θ)) *
            Real.rpow 2 (-Real.logb 2 σ)) * σ := by
          rw [show -((j : ℝ) + θ + Real.logb 2 σ) =
            -((j : ℝ) + θ) + -Real.logb 2 σ by ring]
          exact congrArg (fun r : ℝ => r * σ)
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _)
        _ = Real.rpow 2 (-((j : ℝ) + θ)) := by
          rw [hneglog]
          field_simp [ne_of_gt hσ]
        _ = Real.rpow 2 (-(j : ℝ) - θ) := by congr 1 <;> ring
    have harg : (2 : ℝ)^(-N) * planeNorm (adaptedMode L n) =
        Real.rpow 2 (-(j : ℝ) - θ) *
          momentumNorm ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) := by
      rw [hmodeNorm, ← hpowInv]
      ring
    rw [harg]
  have hlower : P.irCutoff
        (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
        0 (adaptedMode L n) =
      P.chi (Real.rpow 2 (-(j : ℝ)) *
        momentumNorm ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ)) := by
    rw [hcutRadius]
    unfold GMT20Parameters.irCutoff GMT20Parameters.irProfile
    simp only [pow_zero, one_mul]
    rw [packet8UVP180_initialRadius_eq]
    change P.chi (2 * planeNorm (adaptedMode L n) /
      (2 * σ * (2 : ℝ)^j)) = _
    have hmodeNorm : planeNorm (adaptedMode L n) = σ *
        momentumNorm ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) := by
      simpa [σ] using packet8UVP180_planeNorm_scaled D (L := L) n
    rw [hmodeNorm]
    have hjpos : 0 < (2 : ℝ)^j := by positivity
    have hrpow : Real.rpow 2 (-(j : ℝ)) = ((2 : ℝ)^j)⁻¹ := by
      calc
        Real.rpow 2 (-(j : ℝ)) = (Real.rpow 2 (j : ℝ))⁻¹ :=
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
        _ = ((2 : ℝ)^j)⁻¹ := by rw [packet8UVP180_nat_rpow]
    rw [hrpow]
    congr 1
    field_simp [ne_of_gt hσ, ne_of_gt hjpos]
  rw [hupper, hlower]
  rfl

/-! The finite-mode multiplier identity and its scaled-kernel Fourier sum. -/

/-- On the carrier, stripping the Wick `L²` factor from `unitWeightV2` leaves
`σ⁻¹` times the real-offset partial-shell multiplier at the scaled momentum. -/
theorem packet8UVUnitMultiplier_eq_scaledPartialShell_on_P180Carrier
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (j : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (_hθ₁ : θ ≤ 1)
    (chirality : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) (n : ℤ × ℤ) :
    (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
      (packet7C3Parameters D).irCutoff
        (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
        0 (adaptedMode L n) : ℝ) : ℂ) /
        referenceDensityShellDispersion chirality (adaptedMode L n)) =
      (packet8UVLengthUnit D : ℂ)⁻¹ *
        packet8GaussianPartialShellMultiplier D j θ chirality
          ((adaptedMode L n).1 / packet8UVLengthUnit D,
            (adaptedMode L n).2 / packet8UVLengthUnit D) := by
  have hcut := packet8UVP180_cutoff_identity D (L := L) N j hθ₀ hscale n
  let σ := packet8UVLengthUnit D
  have hσ : 0 < σ := packet8UVP180_sigma_pos D
  have hdisp : referenceDensityShellDispersion chirality
      ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) =
      (σ⁻¹ : ℂ) * referenceDensityShellDispersion chirality (adaptedMode L n) := by
    have hq : ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) =
        σ⁻¹ • adaptedMode L n := by
      ext <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring
    rw [hq, referenceDensityShellDispersion_smul]
    push_cast
    rfl
  have hdispne : referenceDensityShellDispersion chirality (adaptedMode L n) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [referenceDensityShellDispersion_norm]
    have hn := packet8UVP180_mode_ne D hL n
    have hn0 : momentumNorm (adaptedMode L n) ≠ 0 := by
      intro hz
      apply hn
      have hs : momentumNorm (adaptedMode L n)^2 =
          (adaptedMode L n).1^2 + (adaptedMode L n).2^2 := by
        unfold momentumNorm
        exact Real.sq_sqrt (by positivity)
      have hx : (adaptedMode L n).1 = 0 := by nlinarith [sq_nonneg (adaptedMode L n).1]
      have hy : (adaptedMode L n).2 = 0 := by nlinarith [sq_nonneg (adaptedMode L n).2]
      exact Prod.ext hx hy
    exact ne_of_gt (lt_of_le_of_ne (momentumNorm_nonneg _) (Ne.symm hn0))
  have hσne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hcutC : (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
      (packet7C3Parameters D).irCutoff
        (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
        0 (adaptedMode L n) : ℝ) : ℂ) =
      (packet8GaussianPartialShellCutoff D j θ
        ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) : ℂ)) := by
    simpa [σ] using congrArg (fun x : ℝ => (x : ℂ)) hcut
  rw [hcutC]
  dsimp [packet8GaussianPartialShellMultiplier]
  rw [hdisp]
  rw [div_eq_mul_inv]
  rw [div_eq_mul_inv]
  field_simp [hdispne, hσne, σ] <;> ring

/-- The `L⁻²`-normalized Fourier sum of the stripped unit multipliers on the finite carrier
is `σ` times the signed periodization evaluated at the adapted displacement `σ z`. -/
theorem packet8UVUnitFourierSum_eq_scaled_signedPeriodization
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) (z : ℝ × ℝ)
    (hz : packet8UVLengthUnit D • z ∈ packet8GaussianUVCenteredCell
      (packet8UVTorusSize D L) (by positivity)) :
    ((L : ℂ)^2)⁻¹ *
      ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
        (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
          (packet7C3Parameters D).irCutoff
            (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
            0 (adaptedMode L n) : ℝ) : ℂ) /
            referenceDensityShellDispersion chirality (adaptedMode L n)) *
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) z : ℂ)) =
      (packet8UVLengthUnit D : ℂ) *
        packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
          (packet8UVLengthUnit D • z) := by
  let σ := packet8UVLengthUnit D
  let T := packet8UVTorusSize D L
  have hσ : 0 < σ := packet8UVP180_sigma_pos D
  have hT : 0 < T := by
    dsimp [T, packet8UVTorusSize]
    exact mul_pos hσ hL
  have hx : σ • z ∈ packet8GaussianUVCenteredCell T hT := by
    simpa [σ, T] using hz
  obtain ⟨_, _, hfinite⟩ :=
    packet8GaussianPartialShellMultiplier_P180_finite_mode_carrier
      D hL N j hθ₀ hθ₁ chirality hscale
  have hpoisson := packet8GaussianUVAdaptedSignedPeriodization_shifted_poisson
    D hL hsize hT j θ hθ₀ hθ₁ chirality (σ • z) hx N hscale
  have hTσ : T = σ * L := by rfl
  have hphase (n : ℤ × ℤ) :
      momentumPairing
          ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) =
        momentumPairing (adaptedMode L n) z := by
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, div_eq_mul_inv]
    field_simp [ne_of_gt hσ]
    ring
  have hsum :
      ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
        (((packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n -
          (packet7C3Parameters D).irCutoff
            (min (packet7InitialRadius D * (2 : ℝ)^j) (gmt20NativeUVRadius N))
            0 (adaptedMode L n) : ℝ) : ℂ) /
            referenceDensityShellDispersion chirality (adaptedMode L n)) *
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) z : ℂ)) =
      (σ : ℂ)⁻¹ *
        ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
          packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
            Complex.exp (Complex.I * (momentumPairing
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ)) := by
    calc
      _ = ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
          (σ : ℂ)⁻¹ *
            (packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
              Complex.exp (Complex.I * (momentumPairing
                ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [packet8UVUnitMultiplier_eq_scaledPartialShell_on_P180Carrier
          D hL N j hθ₀ hθ₁ chirality hscale n, hphase]
        ring
      _ = (σ : ℂ)⁻¹ *
          ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
            packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
              Complex.exp (Complex.I * (momentumPairing
                ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ)) := by
        rw [Finset.mul_sum]
  have hfinite' :
      ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
        packet8GaussianPartialShellMultiplier D j θ chirality
          ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
          Complex.exp (Complex.I * (momentumPairing
            ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ)) =
      ∑' n : ℤ × ℤ,
        packet8GaussianPartialShellMultiplier D j θ chirality
          ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
          Complex.exp (Complex.I * (momentumPairing
            ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ)) := by
    symm
    exact hfinite (σ • z)
  have hpoissonSum :
      (∑' n : ℤ × ℤ,
        packet8GaussianPartialShellMultiplier D j θ chirality
          ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
          Complex.exp (Complex.I * (momentumPairing
            ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ))) =
        (T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
          (σ • z) := by
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hpoisson' := hpoisson
    simpa [T] using (calc
      (∑' n : ℤ × ℤ,
          packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
            Complex.exp (Complex.I * (momentumPairing
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ))) =
        ((T : ℂ)^2) * (((T : ℂ)^2)⁻¹ *
          ∑' n : ℤ × ℤ,
            packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
              Complex.exp (Complex.I * (momentumPairing
                ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ))) := by
          field_simp [hTne]
      _ = (T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
          (σ • z) := by rw [← hpoisson'])
  have hfactor : ((L : ℂ)^2)⁻¹ * ((σ : ℂ)⁻¹ * (T : ℂ)^2) = (σ : ℂ) := by
    rw [hTσ]
    have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hσne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    field_simp [hLne, hσne]
    push_cast
    ring_nf
  calc
    _ = ((L : ℂ)^2)⁻¹ *
        ((σ : ℂ)⁻¹ *
          ∑ n ∈ irModes (gmt20NativeUVRadius N) L,
            packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) *
              Complex.exp (Complex.I * (momentumPairing
                ((adaptedMode L n).1 / σ, (adaptedMode L n).2 / σ) (σ • z) : ℂ))) := by
      rw [hsum]
    _ = ((L : ℂ)^2)⁻¹ * ((σ : ℂ)⁻¹ *
        ((T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
          (σ • z))) := by
      rw [hfinite', hpoissonSum]
    _ = (σ : ℂ) * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
        (σ • z) := by
      calc
        ((L : ℂ)^2)⁻¹ * ((σ : ℂ)⁻¹ *
            ((T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
              (σ • z))) =
          (((L : ℂ)^2)⁻¹ * ((σ : ℂ)⁻¹ * (T : ℂ)^2)) *
            packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality (σ • z) := by ring
        _ = (σ : ℂ) * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality
            (σ • z) := by rw [hfactor]

end TiltedIsing.Impl.RG.Weak51

end
