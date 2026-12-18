-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.RG.InfraredCovarianceGram
import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
import all TiltedIsing.Impl.Reference.ContinuumSourceMoment
import Mathlib.Tactic

/-! # A common planar Gram realization for displacing a source occurrence -/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private noncomputable def phase (x q : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ))

private theorem phase_sub_le (x y q : ℝ × ℝ) :
    ‖phase x q - phase y q‖ ≤ 2 * ‖q‖ * ‖x - y‖ := by
  have hphase : phase x q = phase y q * phase (x - y) q := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    simp [momentumPairing, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hphase, ← mul_sub_one, norm_mul]
  have hunit : ‖phase y q‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [hunit, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
    simpa [norm_sub_rev y x] using norm_momentumPairing_le q (-(x - y)))

private theorem sq_norm_modulation_sub_le {μ : Measure (ℝ × ℝ)}
    {m : ℝ × ℝ → ℂ} (hm : Integrable m μ) {R : ℝ}
    (hcut : ∀ q, m q ≠ 0 → ‖q‖ ≤ R)
    (F : ℂ → ℂ) (hF : ∀ w, ‖F w‖ = √‖w‖)
    (x y : ℝ × ℝ) (ax : MemLp (fun q => phase x q * F (m q)) 2 μ)
    (ay : MemLp (fun q => phase y q * F (m q)) 2 μ) :
    ‖ax.toLp _ - ay.toLp _‖ ^ 2 ≤ (2 * R * ‖x - y‖) ^ 2 * ∫ q, ‖m q‖ ∂μ := by
  rw [← MemLp.toLp_sub ax ay, infraredGram_toLp_norm_sq]
  rw [← integral_const_mul]
  apply integral_mono (memLp_two_iff_integrable_sq_norm (ax.sub ay).aestronglyMeasurable |>.mp
    (ax.sub ay)) (hm.norm.const_mul _)
  intro q
  change ‖phase x q * F (m q) - phase y q * F (m q)‖ ^ 2 ≤ _
  rw [← sub_mul, norm_mul, hF, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  by_cases hq : m q = 0
  · simp [hq]
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    exact (phase_sub_le x y q).trans (by gcongr; exact hcut q hq)

/-- The same signed plane-wave Gram factors represent the line and
each displaced leg. Each displacement costs the momentum radius times
its length, with the unchanged Gram mass of the line (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem planeWave_gram_of_frequencyCap {μ : Measure (ℝ × ℝ)}
    {m : ℝ × ℝ → ℂ} (hm : Integrable m μ) {R : ℝ}
    (hcut : ∀ q, m q ≠ 0 → ‖q‖ ≤ R) :
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, (∫ q, m q * Complex.exp
        (Complex.I * (momentumPairing q (x - y) : ℂ)) ∂μ) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = ∫ q, ‖m q‖ ∂μ) ∧
      (∀ y, ‖B y‖ ^ 2 = ∫ q, ‖m q‖ ∂μ) ∧
      (∀ x y, ‖A x - A y‖ ^ 2 ≤ (2 * R * ‖x - y‖) ^ 2 * ∫ q, ‖m q‖ ∂μ) ∧
      (∀ x y, ‖B x - B y‖ ^ 2 ≤ (2 * R * ‖x - y‖) ^ 2 * ∫ q, ‖m q‖ ∂μ) := by
  let a := fun x q => phase x q * infraredGramLeft (m q)
  let b := fun x q => phase x q * infraredGramRight (m q)
  have ha (x : ℝ × ℝ) : MemLp (a x) 2 μ := (infraredGram_modulated_memLp hm (-x)).1
  have hb (x : ℝ × ℝ) : MemLp (b x) 2 μ := (infraredGram_modulated_memLp hm (-x)).2
  refine ⟨fun x => (ha x).toLp (a x), fun y => (hb y).toLp (b y), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ha x).coeFn_toLp, (hb y).coeFn_toLp] with q hqa hqb
    rw [hqa, hqb, RCLike.inner_apply']
    simp only [a, b, phase, map_mul, ← Complex.exp_conj]
    have he : conj (Complex.I * (momentumPairing q (-x) : ℂ)) +
        Complex.I * (momentumPairing q (-y) : ℂ) =
        Complex.I * (momentumPairing q (x - y) : ℂ) := by
      simp [momentumPairing, Complex.conj_I, Complex.conj_ofReal]
      ring
    symm
    calc
      _ = (Complex.exp (conj (Complex.I * (momentumPairing q (-x) : ℂ))) *
          Complex.exp (Complex.I * (momentumPairing q (-y) : ℂ))) *
          (conj (infraredGramLeft (m q)) * infraredGramRight (m q)) := by simp only [map_mul]; ring
      _ = _ := by rw [← Complex.exp_add, he, infraredGramFactor_inner]; ring
  · intro x
    rw [infraredGram_toLp_norm_sq]
    simp only [a, phase, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).1, Real.sq_sqrt (norm_nonneg _)]
  · intro y
    rw [infraredGram_toLp_norm_sq]
    simp only [b, phase, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).2, Real.sq_sqrt (norm_nonneg _)]
  · intro x y
    exact sq_norm_modulation_sub_le hm hcut _ (fun w => (infraredGramFactor_norms w).1) x y (ha x) (ha y)
  · intro x y
    exact sq_norm_modulation_sub_le hm hcut _ (fun w => (infraredGramFactor_norms w).2) x y (hb x) (hb y)

/-- The actual absorbed reference shell has one Gram realization for
the original placements and both displaced legs. The bound is uniform
in the period. Its unchanged Gram mass is O(s) and its displaced
vector costs another power of s (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem positionPropagator_gram_displacement (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (w : ℤˣ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
    let H := Lp ℂ 2 (infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹)
    ∃ A B : (ℝ × ℝ) → H,
      (∀ x y, P.positionPropagator c L j z w (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ Γ) ∧ (∀ y, ‖B y‖ ^ 2 ≤ Γ) ∧
      (∀ x y, ‖A x - A y‖ ^ 2 ≤ (2 * (c * s) * ‖x - y‖) ^ 2 * Γ) ∧
      (∀ x y, ‖B x - B y‖ ^ 2 ≤ (2 * (c * s) * ‖x - y‖) ^ 2 * Γ) := by
  intro s Γ H
  let m := P.shellMultiplier c j z w
  let v := (L ^ 2)⁻¹
  let μ := infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) v
  have hs : 0 < s := by dsimp [s]; positivity
  have hcut (q : ℝ × ℝ) (hq : m q ≠ 0) : ‖q‖ ≤ c * s := by
    have hplane : (2 : ℝ) ^ j * planeNorm q < c := by
      by_contra! hge
      have hzero : P.irShell c j q = 0 := by
        rw [P.irShell_scale c j]
        apply P.irShell_zero_eq_zero_of_le c hc
        rw [planeNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
        exact hge
      exact hq (by simp [m, GMT20Parameters.shellMultiplier, GMT20Parameters.absorbedShell, hzero])
    calc
      ‖q‖ ≤ planeNorm q := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (abs_fst_le_planeNorm _) (abs_snd_le_planeNorm _)
      _ ≤ c * s := by
        dsimp only [s]
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact hplane.le
  obtain ⟨A, B, hinner, hA, hB, hAd, hBd⟩ := planeWave_gram_of_frequencyCap
    (infraredDiscreteMomentum_integrable (irModes c L) (adaptedMode L) v m)
    hcut
  have hmass : (∫ q, ‖m q‖ ∂μ) ≤ Γ := by
    rw [infraredDiscreteMomentum_integral (irModes c L) (adaptedMode L) v (by positivity)]
    simpa only [μ, m, v, Γ, s, smul_eq_mul, div_eq_mul_inv] using
      P.sum_norm_shellMultiplier_le_scale c hc hL j hz w
  refine ⟨A, B, ?_, fun x => (hA x).le.trans hmass, fun y => (hB y).le.trans hmass, ?_, ?_⟩
  · intro x y
    simpa only [infraredDiscreteMomentum_integral (irModes c L) (adaptedMode L) v (by positivity),
      Complex.real_smul, m, v, GMT20Parameters.positionPropagator] using hinner x y
  · exact fun x y => (hAd x y).trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))
  · exact fun x y => (hBd x y).trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))

end TiltedIsing.Impl.Reference.Packet7R1
