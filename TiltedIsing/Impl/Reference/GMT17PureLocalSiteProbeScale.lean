-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalProbeGram
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import Mathlib.Tactic

/-!
# Position probes at every scale (construction lemma at scale `J`)

The site algebra of
`GMT17PureLocalSiteBridge` instantiated with the position probes of the first step
(`GMT17PureLocalProbeBridge`: one site per sample point `x_j = (L/N) j` and chirality `ω`), now at
every scale `k` and every absorbed ratio `z`: the pulled-back covariance is the scale-`k` position
propagator between sample points, it has a Gram representation in `CorrectGramSpace`, and its
tree-line rows are bounded, all uniformly in `k`, `L`, the grid and `‖z‖ ≤ ρ`. This is the input of
the one-step bound of `GMT17PureLocalSiteCluster` at scale `k` (GMT17 §6.1 tree bounds
`|g^{(h)}(x)| ≤ C_N 2^h (1 + 2^h|x|)^{-N}` and Gram constant `2^{h/2}`, arXiv:1406.7710; GMT20
App. B image form, arXiv:1904.07526).

## Statement (helpers; no source statement is claimed here)

* `siteCov_probe_eq` (PROVEN, premises `L ≠ 0`, `0 < N`): for every `k`, `z`,
 `siteCov probeBlack probeWhite (shellCovariance c0 L k z) = probeCovarianceScale c0 L N k z`,
 `probeCovarianceScale(p, p') = δ_{ωω'} G^{(k,z)}_ω(x_{j'} - x_j)`.
* `probeCovarianceScale_eq_inner` (PROVEN): Gram representation by `probeGramUScale`,
 `probeGramVScale` (characters `e^{i k·n}` of `CorrectGramSpace`, as in `GMT17PureLocalProbeGram`).
* `norm_probeGramUScale_sq_le`, `norm_probeGramVScale_sq_le` (PROVEN; premises `0 < c₀`, `0 < L`,
 `‖z‖ ≤ 1/2`): `‖u‖², ‖v‖² ≤ 192 c₀/(π²√Δ) · 2^{-k}`, uniformly in `k`, `L`, `N` and the site.
* `probeScale_genKernel_row_le` (PROVEN, premise `0 < c₀`): `∃ ρ ∈ (0, 1/2], D ≥ 0` such that for
 all `‖z‖ ≤ ρ`, `k`, `L > 0`, `N > 0` with `L ≤ N π/c₀` and every generator `g`,
 `Σ_{g'} 2 genKernel(g, g') ≤ 4 (N/L)² D 2^k` (from `shellGridDecay_scale`).
* `siteVacuumBound_of_probe` (PROVEN, conditional helper): the covariance hypotheses of
 `SiteVacuumBound` hold for position probes at every step `J`; what remains is a probe
 representation of the step exponent with a small rooted activity. Quantifier order: `ρ`, `D`
 depend only on `(P, c₀)` and are chosen before `t`, `J`, `L`, `N`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- Each site carries exactly two generators. -/
theorem sum_genSite {D : ℕ} (f : Fin D → ℝ≥0∞) :
    ∑ g : Fin (2 * D), f (genSite g) = 2 * ∑ s, f s := by
  let e : Fin D ⊕ Fin D ≃ Fin (2 * D) := finSumFinEquiv.trans (finCongr (two_mul D).symm)
  rw [← Fintype.sum_equiv e (fun x => f (genSite (e x))) _ (fun _ => rfl), Fintype.sum_sum_type]
  have h1 : ∀ s : Fin D, genSite (e (Sum.inl s)) = s := fun s => by
    have : (e (Sum.inl s)).val = s.val := rfl
    simp only [genSite, this, s.isLt, dite_true]
  have h2 : ∀ s : Fin D, genSite (e (Sum.inr s)) = s := fun s => by
    have : (e (Sum.inr s)).val = D + s.val := rfl
    have hn : ¬ (D + s.val < D) := by omega
    simp only [genSite, this, hn, dite_false]
    ext; simp
  simp only [h1, h2, two_mul]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The probe covariance at scale `k` and ratio `z`: `δ_{ωω'} G^{(k,z)}_ω(x_{j'} - x_j)`. -/
noncomputable def probeCovarianceScale (L : ℝ) (N k : ℕ) (z : ℂ) :
    Matrix (Fin (probeDim N)) (Fin (probeDim N)) ℂ :=
  fun p p' => if ((probeEquiv N).symm p).2 = ((probeEquiv N).symm p').2 then
    P.positionPropagator c0 L k z ((probeEquiv N).symm p).2
      (samplePoint L N ((probeEquiv N).symm p').1 - samplePoint L N ((probeEquiv N).symm p).1)
  else 0

/-- **The pulled-back covariance at every scale is the position propagator** (PROVEN). -/
theorem siteCov_probe_eq {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) :
    siteCov (probeBlack c0 L N) (probeWhite c0 L N) (P.shellCovariance c0 L k z) =
      P.probeCovarianceScale c0 L N k z := by
  ext p p'
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
  simp only [probeBlack, probeWhite, Equiv.symm_apply_apply, probeCovarianceScale]
  set ω := ((probeEquiv N).symm p).2
  set ω' := ((probeEquiv N).symm p').2
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single ω]
  · by_cases hω : ω = ω'
    · rw [ite_eq_left hω, positionPropagator, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c0 L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [shellCovariance, Equiv.symm_apply_apply, ite_eq_left hω]
      simp only [probeCoeff, Bool.false_eq_true, ite_false, ite_true]
      rw [← samplePhase_div L hL N hN n.1]
      simp only [shellMultiplier, modeMomentum]
      push_cast
      field_simp
    · rw [ite_eq_right hω]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [hω]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The scale-`k` multiplier `s^{(k,z)}_ω(p_n)` at the mode `n`. -/
noncomputable def probeSymbolScale (L : ℝ) (k : ℕ) (z : ℂ) (w : ℤˣ) (n : ℤ × ℤ) : ℂ :=
  P.shellMultiplier c0 k z w (adaptedMode L n)

/-- The left Gram vector of the probe `p` at scale `k`. -/
noncomputable def probeGramUScale (L : ℝ) (N k : ℕ) (z : ℂ) (p : Fin (probeDim N)) :
    CorrectGramSpace :=
  chirEmbed ((probeEquiv N).symm p).2 (∑ n ∈ irModes c0 L,
    ((((L⁻¹ * Real.sqrt ‖P.probeSymbolScale c0 L k z ((probeEquiv N).symm p).2 n‖ : ℝ) : ℂ) *
      conj ((samplePhase N n ((probeEquiv N).symm p).1)⁻¹)) • momentumCharacter n))

/-- The right Gram vector of the probe `p` at scale `k`. -/
noncomputable def probeGramVScale (L : ℝ) (N k : ℕ) (z : ℂ) (p : Fin (probeDim N)) :
    CorrectGramSpace :=
  chirEmbed ((probeEquiv N).symm p).2 (∑ n ∈ irModes c0 L,
    (((L⁻¹ : ℝ) : ℂ) * sqrtPhase (P.probeSymbolScale c0 L k z ((probeEquiv N).symm p).2 n) *
      samplePhase N n ((probeEquiv N).symm p).1) • momentumCharacter n)

/-- **Gram representation of the scale-`k` probe covariance** (PROVEN). -/
theorem probeCovarianceScale_eq_inner {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (z : ℂ) (p p' : Fin (probeDim N)) :
    P.probeCovarianceScale c0 L N k z p p' =
      ⟪P.probeGramUScale c0 L N k z p, P.probeGramVScale c0 L N k z p'⟫_ℂ := by
  rw [probeGramUScale, probeGramVScale, inner_chirEmbed, orthonormal_momentumCharacter.inner_sum,
    probeCovarianceScale]
  split_ifs with hω
  · rw [positionPropagator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← samplePhase_div L hL N hN n, ← hω]
    simp only [probeSymbolScale, map_mul, Complex.conj_ofReal, RCLike.conj_conj]
    have hs := sqrt_mul_sqrtPhase
      (P.shellMultiplier c0 k z ((probeEquiv N).symm p).2 (adaptedMode L n))
    push_cast
    linear_combination (-(L : ℂ)⁻¹ * (L : ℂ)⁻¹ * (samplePhase N n ((probeEquiv N).symm p).1)⁻¹ *
      samplePhase N n ((probeEquiv N).symm p').1) * hs
  · rfl

theorem norm_probeGramScale_sq_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (w : ℤˣ) (a : ℤ × ℤ → ℂ)
    (ha : ∀ n, ‖a n‖ = L⁻¹ * Real.sqrt ‖P.probeSymbolScale c0 L k z w n‖) :
    ‖chirEmbed w (∑ n ∈ irModes c0 L, a n • momentumCharacter n)‖ ^ 2 ≤
      192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k := by
  rw [norm_chirEmbed, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    orthonormal_momentumCharacter.inner_sum, RCLike.re_to_complex]
  have hterm : ∀ n, (conj (a n) * a n).re = L⁻¹ ^ 2 * ‖P.probeSymbolScale c0 L k z w n‖ := by
    intro n
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]
    norm_cast
  rw [Complex.re_sum]
  simp_rw [hterm]
  rw [← Finset.mul_sum, inv_pow]
  exact P.sum_norm_shellMultiplier_le_scale c0 hc hL k hz w

/-- **Scale-uniform bound of the left Gram vectors** (PROVEN): `‖u‖² ≤ 192 c₀/(π²√Δ) · 2^{-k}`. -/
theorem norm_probeGramUScale_sq_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (p : Fin (probeDim N)) :
    ‖P.probeGramUScale c0 L N k z p‖ ^ 2 ≤ 192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k := by
  refine P.norm_probeGramScale_sq_le c0 hc hL k hz _ _ fun n => ?_
  have hL0 : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    RCLike.norm_conj, norm_inv, norm_samplePhase, inv_one, mul_one]

/-- **Scale-uniform bound of the right Gram vectors** (PROVEN). -/
theorem norm_probeGramVScale_sq_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (p : Fin (probeDim N)) :
    ‖P.probeGramVScale c0 L N k z p‖ ^ 2 ≤ 192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k := by
  refine P.norm_probeGramScale_sq_le c0 hc hL k hz _ _ fun n => ?_
  have hL0 : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0,
    norm_sqrtPhase, norm_samplePhase, mul_one]

/-- **Row bound of the scale-`k` tree-line kernel on generators** (PROVEN): uniformly in the
scale, the volume, the grid and `‖z‖ ≤ ρ`, `Σ_{g'} 2 genKernel(g, g') ≤ 4 (N/L)² D 2^k`. -/
theorem probeScale_genKernel_row_le (hc : 0 < c0) :
    ∃ ρ Dc : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ Dc ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ g : Fin (2 * probeDim N),
        (∑' g', 2 * genKernel (P.probeCovarianceScale c0 L N k z) g g') ≤
          ENNReal.ofReal (4 * ((N / L) ^ 2 * (Dc * 2 ^ k))) := by
  obtain ⟨ρ, Dc, hρ, hρ2, hD, hbd⟩ := P.shellGridDecay_scale c0 hc
  refine ⟨ρ, Dc, hρ, hρ2, hD, fun z hz k L hL N hN hsp g => ?_⟩
  set C := P.probeCovarianceScale c0 L N k z with hC
  set a := (probeEquiv N).symm (genSite g) with ha
  set S := ∑ j' : Fin N × Fin N,
    (‖P.positionPropagator c0 L k z a.2 (samplePoint L N j' - samplePoint L N a.1)‖ +
      ‖P.positionPropagator c0 L k z a.2 (samplePoint L N a.1 - samplePoint L N j')‖) with hS
  have hrow : ∑ s' : Fin (probeDim N), (‖C (genSite g) s'‖ + ‖C s' (genSite g)‖) = S := by
    rw [← (probeEquiv N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single a.2]
    · have hg : genSite g = probeEquiv N a := by simp [ha]
      simp [hC, probeCovarianceScale, hg]
    · intro b _ hb
      have hg : genSite g = probeEquiv N a := by simp [ha]
      simp [hC, probeCovarianceScale, hg, hb, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : (L / N) ^ 2 * S ≤ Dc * 2 ^ k := hbd z hz k L hL N hN hsp a.2 a.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : S ≤ (N / L) ^ 2 * (Dc * 2 ^ k) := by
    have h1 : (N / L : ℝ) ^ 2 * (L / N) ^ 2 = 1 := by field_simp
    calc S = (N / L) ^ 2 * ((L / N) ^ 2 * S) := by rw [← mul_assoc, h1, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  rw [tsum_fintype]
  unfold genKernel
  rw [← Finset.mul_sum, sum_genSite (f := fun s' =>
      ENNReal.ofReal (‖C (genSite g) s'‖ + ‖C s' (genSite g)‖)),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hrow]
  calc 2 * (2 * ENNReal.ofReal S) ≤ 2 * (2 * ENNReal.ofReal ((N / L) ^ 2 * (Dc * 2 ^ k))) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]

/-- **The covariance hypotheses of `SiteVacuumBound` for position probes, at every step**
(PROVEN; conditional helper for the remaining hypotheses): uniformly in `t`, `J`, `L`, the grid
and `‖z_J‖ ≤ ρ`, the probe representation satisfies the Gram, Gram-norm (`γ_J² = Γ 2^{-J}`,
`Γ = 192 c₀/(π²√Δ)`) and row (`G_J = 4 (N/L)² D 2^J`) hypotheses; what remains is a site
representation `Y` of the step exponent with rooted activity `δ` and `4 G_J δ / a < 1`. -/
theorem siteVacuumBound_of_probe (hc : 0 < c0) :
    ∃ ρ Dc : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ Dc ∧ ∀ (t : ℝ) (J : ℕ) (L : ℝ) (N : ℕ)
      (Y : Algebra (probeDim N)) (δ a : ℝ), 0 < L → 0 < N → L ≤ N * (Real.pi / c0) →
      ‖P.pureLocalScalarRatio c0 t J‖ ≤ ρ →
      P.pureLocalStepExponent c0 t J L =
        substitute (phiEmbed (ExteriorAlgebra.map
          (extSiteMap (probeBlack c0 L N) (probeWhite c0 L N)) Y)) →
      (monomialBasis (probeDim N)).repr Y ∅ = 0 →
      (∀ U, (monomialBasis (probeDim N)).repr Y U ≠ 0 → Even U.card) →
      0 ≤ δ → 0 < a →
      (∀ x, (∑' S : {S : Finset (Fin (2 * probeDim N)) // x ∈ S},
        ENNReal.ofReal (‖(monomialBasis (probeDim N)).repr Y S.1‖ *
          (1 + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ J)))
            ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ) →
      4 * ((4 * ((N / L) ^ 2 * (Dc * 2 ^ J))) * δ / a) < 1 →
      P.SiteVacuumBound c0 t J L := by
  obtain ⟨ρ, Dc, hρ, hρ2, hD, hrow⟩ := P.probeScale_genKernel_row_le c0 hc
  refine ⟨ρ, Dc, hρ, hρ2, hD, fun t J L N Y δ a hL hN hsp hz hrep hY0 hYeven hδ0 ha hδ hq => ?_⟩
  have hz2 : ‖P.pureLocalScalarRatio c0 t J‖ ≤ 1 / 2 := hz.trans hρ2
  have hcov : siteCov (probeBlack c0 L N) (probeWhite c0 L N) (P.pureLocalStepCovariance c0 t J L) =
      P.probeCovarianceScale c0 L N J (P.pureLocalScalarRatio c0 t J) :=
    P.siteCov_probe_eq c0 hL.ne' hN J _
  refine ⟨probeDim N, probeBlack c0 L N, probeWhite c0 L N, Y,
    P.probeGramUScale c0 L N J (P.pureLocalScalarRatio c0 t J),
    P.probeGramVScale c0 L N J (P.pureLocalScalarRatio c0 t J),
    Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ J),
    4 * ((N / L) ^ 2 * (Dc * 2 ^ J)), δ, a, hrep, ?_, ?_, ?_, hY0, hYeven, by positivity, hδ0, ha,
    ?_, hδ, hq⟩
  · intro s s'
    rw [hcov]
    exact P.probeCovarianceScale_eq_inner c0 hL.ne' hN J _ s s'
  · intro s
    exact Real.le_sqrt_of_sq_le (P.norm_probeGramUScale_sq_le c0 hc hL J hz2 s)
  · intro s
    exact Real.le_sqrt_of_sq_le (P.norm_probeGramVScale_sq_le c0 hc hL J hz2 s)
  · intro x
    rw [hcov]
    exact hrow _ hz J L hL N hN hsp x

end TiltedIsing.Impl.Reference.GMT20Parameters
