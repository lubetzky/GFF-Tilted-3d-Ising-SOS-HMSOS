-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteProbeScale
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-!
# Gram bounds for both colors of coordinate jets

The two normalized Fourier factors carry the coordinate monomials
on their respective rows. A jet of order `m` costs `(c₀ 2^{-k})^m`
on shell `k`, uniformly in the level, volume and grid. This is the
G1/Gram input of the reference Taylor carrier.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The coefficient of a Fourier character in a Gram vector. -/
noncomputable def taylorJetGramAmplitude (L : ℝ) (N k : ℕ) (z : ℂ) (plus : Bool)
    (s : TaylorJetSite N) (n : ℤ × ℤ) : ℂ :=
  let g := P.probeSymbolScale c0 L k z s.1.2 n
  let v := samplePhase N n s.1.1 * taylorJetMultiplier s.2 (adaptedMode L n)
  if plus then (L⁻¹ : ℝ) * sqrtPhase g * v
  else ((L⁻¹ * Real.sqrt ‖g‖ : ℝ) : ℂ) *
    conj ((samplePhase N n s.1.1)⁻¹ * taylorJetMultiplier s.2 (adaptedMode L n))

/-- The Gram vector of a colored coordinate jet. -/
noncomputable def taylorJetGram (L : ℝ) (N k : ℕ) (z : ℂ) (plus : Bool)
    (s : TaylorJetSite N) : CorrectGramSpace :=
  chirEmbed s.1.2 (∑ n ∈ irModes c0 L,
    P.taylorJetGramAmplitude c0 L N k z plus s n • momentumCharacter n)

/-- Pulling the covariance back along the two jet probes gives their
Gram pairing. The higher derivatives remain on the individual rows. -/
theorem taylorJetCov_eq_inner {L : ℝ} (hL : L ≠ 0) (N k : ℕ) (z : ℂ)
    (s t : TaylorJetSite N) :
    siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z) (taylorJetEquiv N s) (taylorJetEquiv N t) =
      ⟪P.taylorJetGram c0 L N k z false s, P.taylorJetGram c0 L N k z true t⟫_ℂ := by
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type, taylorJetGram, taylorJetGram]
  simp only [taylorJetProbe, Equiv.symm_apply_apply, probeBlack, probeWhite, Bool.false_eq_true,
    ite_false, ite_true]
  rw [inner_chirEmbed]
  split_ifs with hω
  · rw [orthonormal_momentumCharacter.inner_sum, ← Finset.sum_coe_sort (irModes c0 L)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single s.1.2]
    · simp only [ite_true, ← hω, shellCovariance, Equiv.symm_apply_apply, probeCoeff,
        Bool.false_eq_true, ite_false, taylorJetGramAmplitude, probeSymbolScale, map_mul,
        Complex.conj_ofReal, RCLike.conj_conj]
      have he := sqrt_mul_sqrtPhase (P.shellMultiplier c0 k z s.1.2 (adaptedMode L n))
      unfold shellMultiplier at he
      simp only [shellMultiplier, modeMomentum]
      push_cast
      rw [← inv_pow]
      linear_combination (norm := skip) -(
        ((L : ℂ) ^ 2)⁻¹ * (samplePhase N n.1 s.1.1)⁻¹ * samplePhase N n.1 t.1.1 *
        taylorJetMultiplier s.2 (adaptedMode L n) * taylorJetMultiplier t.2 (adaptedMode L n)) * he
      field_simp
      <;> ring
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = s.1.2
    · simp [hw, hω]
    · simp [hw]

private theorem planeNorm_le_of_probeSymbol_ne_zero (hc : 0 < c0) (L : ℝ) (k : ℕ) (z : ℂ)
    (w : ℤˣ) (n : ℤ × ℤ) (hn : P.probeSymbolScale c0 L k z w n ≠ 0) :
    planeNorm (adaptedMode L n) ≤ c0 / 2 ^ k := by
  by_contra! h
  apply hn
  rw [probeSymbolScale, P.shellMultiplier_scale c0 k z]
  rw [P.shellMultiplier_eq_zero_of_le c0 hc 0 z w (by
    rw [planeNorm_smul, abs_of_pos (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp h
    linarith [mul_comm (planeNorm (adaptedMode L n)) ((2 : ℝ) ^ k)]), mul_zero]

/-- Both Gram square norms carry exactly the available derivative power. -/
theorem norm_taylorJetGram_sq_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (N k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (plus : Bool) (s : TaylorJetSite N) :
    ‖P.taylorJetGram c0 L N k z plus s‖ ^ 2 ≤
      ((c0 / 2 ^ k) ^ ((s.2.1 : ℕ) + (s.2.2 : ℕ))) ^ 2 *
        (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) := by
  rw [taylorJetGram, norm_chirEmbed, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    orthonormal_momentumCharacter.inner_sum, RCLike.re_to_complex, Complex.re_sum]
  let b := P.taylorJetGramAmplitude c0 L N k z plus s
  change (∑ n ∈ irModes c0 L, (conj (b n) * b n).re) ≤ _
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  let K := ((c0 / (2 : ℝ) ^ k) ^ ((s.2.1 : ℕ) + (s.2.2 : ℕ))) ^ 2
  have hterm (n : ℤ × ℤ) : ‖b n‖ ^ 2 ≤ K * ((L ^ 2)⁻¹ * ‖P.probeSymbolScale c0 L k z s.1.2 n‖) := by
    have hnorm : ‖b n‖ = (L⁻¹ * Real.sqrt ‖P.probeSymbolScale c0 L k z s.1.2 n‖) *
        ‖taylorJetMultiplier s.2 (adaptedMode L n)‖ := by
      cases plus <;> simp only [b, taylorJetGramAmplitude, Bool.false_eq_true, ite_false, ite_true,
        norm_mul, Complex.norm_real, RCLike.norm_conj, norm_inv, norm_samplePhase,
        inv_one, mul_one, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_sqrtPhase]
    rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), inv_pow, mul_comm]
    by_cases hn : P.probeSymbolScale c0 L k z s.1.2 n = 0
    · simp [hn]
    · dsimp [K]
      gcongr
      exact norm_taylorJetMultiplier_le_of_planeNorm_le
        (P.planeNorm_le_of_probeSymbol_ne_zero c0 hc L k z s.1.2 n hn) s.2
  calc
    _ ≤ ∑ n ∈ irModes c0 L, K * ((L ^ 2)⁻¹ * ‖P.probeSymbolScale c0 L k z s.1.2 n‖) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = K * ((L ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, ‖P.probeSymbolScale c0 L k z s.1.2 n‖) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.sum_norm_shellMultiplier_le_scale c0 hc hL k hz s.1.2)
      (sq_nonneg _)

end TiltedIsing.Impl.Reference.GMT20Parameters
