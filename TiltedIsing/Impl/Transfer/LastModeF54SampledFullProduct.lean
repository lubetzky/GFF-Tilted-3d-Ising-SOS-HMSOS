-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledStopping
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import TiltedIsing.Impl.Transfer.LastModeFourierPhase
import TiltedIsing.Impl.Transfer.WitnessLastModeBerezin
import all TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
import Mathlib.Tactic

/-! # Restoring the full determinant at the sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- The restored sampled quadratic coefficient differs from the scaled
symbol at its selected mode by order `n⁻¹ᐟ²`. The estimate uses the
quadratic Taylor remainder and the causal field normalization at the
very same stop (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem lastMode_sampledBare_sub_scaledSymbol_le
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (P : PhysicalDispersionSetup) (ν : Fin 2) (lo s B A : ℝ)
    (hlo : 0 < lo) (hs : D.shell.dStar.val ≤ s) (hA : 0 ≤ A)
    (hstop : lo ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1))
    (hq : ‖S.q ν‖ ≤ B / (T.scale : ℝ))
    (hTaylor : ‖localDispersion D.shell ν (S.q ν) - linearDispersion D.shell ν (S.q ν)‖ ≤
      A * ‖S.q ν‖ ^ 2)
    (hD : D.shell.D = physicalDressedDispersion P)
    (hmode : rgFourierProjection (D.shell.p ν + S.q ν) = S.mode ν) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, 0 < R.Z j) → (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
    let L := linearDispersion D.shell ν (S.q ν)
    let a := (T.scale : ℂ) * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    ‖a - (T.scale : ℂ) * rgDressedFourierDispersion P (S.mode ν)‖ ≤
      (A * B ^ 2 * (Real.sqrt (s / lo) + 1)) * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ) := by
  intro R hZ hz L a
  let N : ℝ := T.scale
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
  let Q : FiniteTorusPrescribedHistory :=
    { nu := fun _ _ => 0
      z := fun j => R.z j
      lambda := fun j => H.lambda j
      Z := fun j => R.Z j
      fieldScale := fun j => Real.sqrt (R.Z j / R.Z (j + 1))
      Z_zero := by exact_mod_cast R.Z_zero
      Z_ne_zero := fun j => Complex.ofReal_ne_zero.mpr (hZ j).ne'
      z_recursion := fun j => by exact_mod_cast (R.step j).2
      fieldScale_sq := fun j => by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ (j + 1)).le),
          ← Complex.ofReal_mul, div_mul_cancel₀ _ (hZ (j + 1)).ne'] }
  have hstop' : lo ≤ N * (D.shell.dStar.val / (2 : ℝ) ^ S.J) :=
    hstop.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) (zero_le_one.trans hN))
  have hinv := witnessLastMode_waveFunction_bound_of_ratio Q S.J N D.shell.dStar.val lo hN hlo hstop'
    (fun j _ => by simpa only [Q, Complex.norm_real, Real.norm_eq_abs] using hz j)
  have hinv' : ‖(R.Z S.J : ℂ)⁻¹ - 1‖ ≤ (Real.sqrt (s / lo) + 1) * N ^ (1 / 2 : ℝ) :=
    hinv.trans (mul_le_mul_of_nonneg_right (add_le_add
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs hlo.le)) le_rfl) (by positivity))
  have hsymbol : rgDressedFourierDispersion P (S.mode ν) = localDispersion D.shell ν (S.q ν) := by
    rw [← hmode, rgDressedFourierDispersion_projection, localDispersion, hD]
  rw [show a - (T.scale : ℂ) * rgDressedFourierDispersion P (S.mode ν) =
      (T.scale : ℂ) * ((localDispersion D.shell ν (S.q ν) - L) * ((R.Z S.J : ℂ)⁻¹ - 1)) by
    rw [hsymbol]
    dsimp only [a]
    rw [div_eq_mul_inv]
    ring, norm_mul, Complex.norm_natCast]
  simpa only [N, L, Real.rpow_eq_pow, show -(1 - (1 / 2 : ℝ)) = (-1 / 2 : ℝ) by norm_num] using
    scaledRemainder_bound (zero_lt_one.trans_le hN) (norm_nonneg _) hA hq hTaylor hinv'

/-- Split off the two selected factors before applying the terminal
Berezin formula. The bound is uniform through zero selected factors,
with the Fourier Jacobian kept in both terms (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem lastMode_fullProductError_le_of_sampledReadout
    {T : RGTorusShape} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {Δ Z₀ : ℂ} {ρ : ℝ}
    (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ)
    (a b u w v r : ℂ) (K Cr Cu Cq Cdet δ : ℝ)
    (hK : 0 ≤ K) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCq : 0 ≤ Cq) (hCdet : 0 ≤ Cdet)
    (hδ : 0 ≤ δ) (hr : ‖r‖ ≤ Cr * δ) (hrSmall : Cr * δ ≤ 1)
    (hu : ‖u‖ + ‖w‖ + ‖v‖ ≤ Cu * δ) (huSmall : Cu * δ ≤ 1)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hact : data.action = (a + u) • pair 0 0 + (b + w) • pair 1 1 +
      v • (pair 0 0 * pair 1 1)) :
    let N : ℝ := T.scale
    let n : ℂ := T.scale
    let V : ℕ := rgTorusVolume T
    let J := torusFirstStepConvolutionFourierJacobian T y
    let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk data.plusMode data.minusMode
    let p := dispersionPressure Dk
    let e := Real.rpow N (-1 / 2 : ℝ)
    let A := n * Dk data.plusMode
    let B := n * Dk data.minusMode
    data.prefactor = J⁻¹ * Complex.exp ((V : ℂ) * Δ) * (n ^ 2)⁻¹ * det * Complex.exp r →
    ‖det‖ ≤ Cdet * (N ^ 2 * Real.exp ((V : ℝ) * p)) →
    ‖B‖ ≤ K → ‖a - A‖ ≤ Cq * e → ‖b - B‖ ≤ Cq * e →
    ‖Z₀ - J⁻¹ * (Complex.exp ((V : ℂ) * Δ) * ∏ k ∈ G, Dk k)‖ ≤
      (Cdet * (2 * Cr * ((K + 1) ^ 2 + 1) + (2 * K + 2) * (Cu + Cq))) *
        (δ + e) * rgDeletedDeterminantNormalization T Dk Δ := by
  intro N n V J G det p e A B hp hdet hB haA hbB
  let f := J⁻¹ * Complex.exp ((V : ℂ) * Δ) * (n ^ 2)⁻¹ * det
  let q := (a + u) * (b + w) + v
  let M := rgDeletedDeterminantNormalization T Dk Δ
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  have hn : n ≠ 0 := by
    change ((T.scale : ℕ) : ℂ) ≠ 0
    exact_mod_cast T.scale.ne_zero
  have hJ : ‖J‖ = 1 := lastMode_fourierJacobian_norm T y
  have hnorm : ‖n‖ = N := Complex.norm_natCast _
  have hz : Z₀ = f * (Complex.exp r * q) := by
    rw [data.partition_formula, hp, hact, witnessLastMode_berezin_exp]
    exact mul_assoc f _ _
  have hprod : (∏ k ∈ G, Dk k) = det * (Dk data.plusMode * Dk data.minusMode) := by
    rw [show det = ∏ k ∈ G \ {data.plusMode, data.minusMode}, Dk k from rfl,
      ← Finset.prod_pair (f := Dk) data.modes_ne]
    exact (Finset.prod_sdiff (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨data.plusMode_nearest.1, data.minusMode_nearest.1⟩)).symm
  have hfull : J⁻¹ * (Complex.exp ((V : ℂ) * Δ) * ∏ k ∈ G, Dk k) = f * (A * B) := by
    rw [hprod]
    dsimp only [f, A, B]
    field_simp [hn]
  have hf : ‖f‖ ≤ Cdet * M := by
    dsimp only [f]
    simp only [norm_mul, norm_inv, hJ, inv_one, one_mul, Complex.norm_exp, Complex.natCast_re,
      Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, norm_pow, hnorm]
    refine (mul_le_mul_of_nonneg_left hdet (by positivity)).trans_eq ?_
    dsimp only [M, rgDeletedDeterminantNormalization, deletedDeterminantNormalization, p, V]
    rw [mul_add, Real.exp_add]
    field_simp [hN.ne']
  have hv : ‖v‖ ≤ Cu * δ := by linarith only [hu, norm_nonneg u, norm_nonneg w]
  have hu' : ‖u‖ ≤ Cu * δ := by linarith only [hu, norm_nonneg w, norm_nonneg v]
  have hw' : ‖w‖ ≤ Cu * δ := by linarith only [hu, norm_nonneg u, norm_nonneg v]
  have hap : ‖a + u‖ ≤ K + 1 := (norm_add_le _ _).trans (add_le_add ha (hu'.trans huSmall))
  have hbp : ‖b + w‖ ≤ K + 1 := (norm_add_le _ _).trans (add_le_add hb (hw'.trans huSmall))
  have hq : ‖q‖ ≤ (K + 1) ^ 2 + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (hv.trans huSmall))
    rw [norm_mul, pow_two]
    exact mul_le_mul hap hbp (norm_nonneg _) (by positivity)
  have hdiff : ‖q - A * B‖ ≤ (2 * K + 2) * (Cu * δ + Cq * e) := by
    have hdu : ‖a + u - A‖ ≤ Cu * δ + Cq * e := by
      rw [show a + u - A = u + (a - A) by ring]
      exact (norm_add_le _ _).trans (add_le_add hu' haA)
    have hdw : ‖b + w - B‖ ≤ Cu * δ + Cq * e := by
      rw [show b + w - B = w + (b - B) by ring]
      exact (norm_add_le _ _).trans (add_le_add hw' hbB)
    rw [show q - A * B = ((a + u) * (b + w - B) + (a + u - A) * B) + v by
      dsimp only [q]; ring]
    have hprod₁ : ‖(a + u) * (b + w - B)‖ ≤ (K + 1) * (Cu * δ + Cq * e) := by
      rw [norm_mul]
      exact mul_le_mul hap hdw (norm_nonneg _) (by positivity)
    have he : 0 ≤ Cq * e := mul_nonneg hCq (Real.rpow_nonneg hN.le _)
    have hprod₂ : ‖(a + u - A) * B‖ ≤ (Cu * δ + Cq * e) * K := by
      rw [norm_mul]
      exact mul_le_mul hdu hB (norm_nonneg _) (add_nonneg (mul_nonneg hCu hδ) he)
    linarith only [(norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hprod₁ hprod₂)) hv), he]
  have hexp : ‖Complex.exp r - 1‖ ≤ 2 * (Cr * δ) :=
    (Complex.norm_exp_sub_one_le (hr.trans hrSmall)).trans
      (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hqerr : ‖Complex.exp r * q - A * B‖ ≤
      (2 * Cr * ((K + 1)^2 + 1) + (2 * K + 2) * (Cu + Cq)) * (δ + e) := by
    rw [show Complex.exp r * q - A * B =
      (Complex.exp r - 1) * q + (q - A * B) by ring]
    have hx : ‖(Complex.exp r - 1) * q‖ ≤ 2 * (Cr * δ) * ((K + 1)^2 + 1) := by
      rw [norm_mul]
      exact mul_le_mul hexp hq (norm_nonneg _) (by positivity)
    have he : 0 ≤ e := Real.rpow_nonneg hN.le _
    have htt : Cu * δ + Cq * e ≤ (Cu + Cq) * (δ + e) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hCu)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hCq)
    calc
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hx hdiff)
      _ = (2 * Cr * ((K + 1)^2 + 1)) * δ + (2 * K + 2) * (Cu * δ + Cq * e) := by ring
      _ ≤ (2 * Cr * ((K + 1)^2 + 1)) * (δ + e) + (2 * K + 2) * ((Cu + Cq) * (δ + e)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (by positivity))
          (mul_le_mul_of_nonneg_left htt (by positivity))
      _ = _ := by ring
  rw [hz, hfull, ← mul_sub, norm_mul]
  calc
    _ ≤ (Cdet * M) *
        ((2 * Cr * ((K + 1)^2 + 1) + (2 * K + 2) * (Cu + Cq)) * (δ + e)) :=
      mul_le_mul hf hqerr (norm_nonneg _)
        (mul_nonneg hCdet (rgDeletedDeterminantNormalization_pos T Dk Δ).le)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
