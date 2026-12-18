-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPhases

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The sum of the four parity theta squares -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Complex
open scoped ComplexConjugate

noncomputable section

private def phaseTerm (a b : ℝ) (τ : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (Real.pi * I * τ * ((n : ℂ) + (a : ℂ)) ^ 2 -
    2 * Real.pi * I * (n : ℂ) * (b : ℂ))

private theorem phaseTerm_eq (a b : ℝ) (τ : ℂ) (n : ℤ) :
    phaseTerm a b τ n = jacobiTheta₂_term n ((a : ℂ) * τ - (b : ℂ)) τ *
      Complex.exp (Real.pi * I * τ * (a : ℂ) ^ 2) := by
  rw [phaseTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private theorem phaseTerm_norm_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n => ‖phaseTerm a b τ n‖) := by
  simp_rw [phaseTerm_eq, norm_mul]
  exact ((summable_jacobiTheta₂_term_iff _ _).mpr hτ).norm.mul_right _

private def phasePair (a b : ℝ) (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  phaseTerm a b τ p.1 * conj (phaseTerm a b τ p.2)

private theorem phasePair_norm_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun p => ‖phasePair a b τ p‖) := by
  simp only [phasePair, norm_mul, Complex.norm_conj]
  exact (phaseTerm_norm_summable a b hτ).mul_of_nonneg
    (phaseTerm_norm_summable a b hτ) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem tsum_phasePair_eq (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' p : ℤ × ℤ, phasePair a b τ p) =
      ((‖ModularForm.eta τ‖ ^ 2 * freeSectorThetaRealPhase a b τ ^ 2 : ℝ) : ℂ) := by
  have hs := phaseTerm_norm_summable a b hτ
  have hstar : Summable (fun n => ‖conj (phaseTerm a b τ n)‖) := by simpa only [Complex.norm_conj]
  simp only [phasePair]
  rw [← tsum_mul_tsum_of_summable_norm hs hstar]
  change (∑' n : ℤ, phaseTerm a b τ n) * (∑' n : ℤ, conj (phaseTerm a b τ n)) = _
  rw [← RCLike.conj_tsum]
  let z := jacobiTheta₂ ((a : ℂ) * τ - (b : ℂ)) τ *
    Complex.exp (Real.pi * I * τ * (a : ℂ) ^ 2)
  have hz : (∑' n : ℤ, phaseTerm a b τ n) = z := by
    simp_rw [phaseTerm_eq]
    rw [tsum_mul_right]
    rfl
  change (∑' n : ℤ, phaseTerm a b τ n) * conj (∑' n : ℤ, phaseTerm a b τ n) = _
  rw [hz, Complex.mul_conj']
  norm_cast
  change ‖z‖ ^ 2 = ‖ModularForm.eta τ‖ ^ 2 * ‖z / ModularForm.eta τ‖ ^ 2
  rw [norm_div]
  field_simp [norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero hτ)]

private theorem phasePair_shift_snd (a b : ℝ) (τ : ℂ) (p : ℤ × ℤ) :
    phasePair a (b + 1 / 2) τ p =
      phasePair a b τ p * (-1 : ℂ) ^ (p.2 - p.1) := by
  simp only [phasePair, phaseTerm, ← Complex.exp_conj, map_sub, map_mul, map_add, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  simp only [← Complex.ofReal_intCast, Complex.conj_ofReal]
  ring

private def evenPairEquiv : (ℤ × ℤ) ≃ {p : ℤ × ℤ // (p.1 - p.2) % 2 = 0} where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by dsimp; omega⟩
  invFun p := ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by
    apply Subtype.ext
    have hp := p.2
    apply Prod.ext <;> dsimp at * <;> omega

private theorem tsum_phasePair_even (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ((∑' p : ℤ × ℤ, phasePair a b τ p) + (∑' p : ℤ × ℤ, phasePair a (b + 1 / 2) τ p)) / 2 =
      ∑' p : ℤ × ℤ, phasePair a b τ (p.1 + p.2, p.1 - p.2) := by
  classical
  rw [← (phasePair_norm_summable a b hτ).of_norm.tsum_add
    (phasePair_norm_summable a (b + 1 / 2) hτ).of_norm, ← tsum_div_const]
  change _ = ∑' p, phasePair a b τ (evenPairEquiv p).1
  rw [evenPairEquiv.tsum_eq (fun p => phasePair a b τ p.1)]
  rw [show (∑' p : {p : ℤ × ℤ // (p.1 - p.2) % 2 = 0}, phasePair a b τ p.1) =
    ∑' p, Set.indicator {p : ℤ × ℤ | (p.1 - p.2) % 2 = 0} (phasePair a b τ) p from
      tsum_subtype _ _]
  apply tsum_congr
  intro p
  rw [phasePair_shift_snd]
  have hpow : (-1 : ℂ) ^ (p.2 - p.1) = (-1 : ℂ) ^ ((p.2 - p.1) % 2) := by
    calc
      _ = (-1 : ℂ) ^ ((p.2 - p.1) % 2 + 2 * ((p.2 - p.1) / 2)) :=
        congrArg (fun n : ℤ => (-1 : ℂ) ^ n) (by omega)
      _ = _ := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
  rw [hpow]
  by_cases hp : (p.2 - p.1) % 2 = 0
  · have hp' : (p.1 - p.2) % 2 = 0 := by omega
    simp [Set.indicator, hp, hp']
  · have hp' : (p.2 - p.1) % 2 = 1 := by omega
    have hp'' : ¬ 2 ∣ p.1 - p.2 := by omega
    simp [Set.indicator, hp', hp'']

private theorem phasePair_reindex (a b : ℝ) (τ : ℂ) (j k : ℤ) :
    phasePair a b τ (j + k, j - k) =
      (Real.exp (-(Real.pi * τ.im) * (2 * ((j : ℝ) + a)) ^ 2 / 2) : ℂ) *
        Complex.exp (-Real.pi * ((2 * τ.im : ℝ) : ℂ) * (k : ℂ) ^ 2 +
          2 * Real.pi * (((τ.re * (2 * ((j : ℝ) + a)) - 2 * b : ℝ) : ℂ) * I) * (k : ℂ)) := by
  simp only [phasePair, phaseTerm, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp only [map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Int.cast_add,
      Int.cast_sub, Complex.re_ofNat, Complex.im_ofNat, pow_two,
      Complex.conj_re, Complex.conj_im] <;> ring

private theorem tsum_poisson_real_phase {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (∑' k : ℤ, Complex.exp (-Real.pi * (y : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * ((x : ℂ) * I) * (k : ℂ))) =
      ((1 / Real.sqrt y : ℝ) : ℂ) *
        ∑' l : ℤ, (Real.exp (-Real.pi / y * ((l : ℝ) - x) ^ 2) : ℂ) := by
  rw [Complex.tsum_exp_neg_quadratic (by simpa using hy)]
  have hs : ((y : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt y : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
    norm_num
  rw [hs, Complex.ofReal_div, Complex.ofReal_one]
  congr 1
  refine tsum_congr fun l => ?_
  have hI : I * ((x : ℂ) * I) = -(x : ℂ) := by
    linear_combination (x : ℂ) * Complex.I_sq
  rw [Complex.ofReal_exp, hI]
  push_cast
  simp only [sub_eq_add_neg]

private def thetaGaussianRow (τ : ℂ) (b s : ℝ) : ℝ :=
  ∑' l : ℤ, Real.exp (-(Real.pi / 2) *
    (τ.im * s ^ 2 + ((l : ℝ) + 2 * b - τ.re * s) ^ 2 / τ.im))

private theorem tsum_phasePair_row (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (j : ℤ) :
    (∑' k : ℤ, phasePair a b τ (j + k, j - k)) =
      ((1 / Real.sqrt (2 * τ.im) : ℝ) : ℂ) *
        (thetaGaussianRow τ b (2 * ((j : ℝ) + a)) : ℂ) := by
  rw [thetaGaussianRow, Complex.ofReal_tsum]
  simp_rw [phasePair_reindex, tsum_mul_left,
    tsum_poisson_real_phase (show 0 < 2 * τ.im by positivity)]
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun l => ?_
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  field_simp [hτ.ne']
  ring

private theorem phasePair_reindex_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ => phasePair a b τ (p.1 + p.2, p.1 - p.2)) :=
  evenPairEquiv.summable_iff.mpr ((phasePair_norm_summable a b hτ).of_norm.subtype
    {p : ℤ × ℤ | (p.1 - p.2) % 2 = 0})

private theorem tsum_phasePair_even_poisson (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' p : ℤ × ℤ, phasePair a b τ (p.1 + p.2, p.1 - p.2)) =
      ((1 / Real.sqrt (2 * τ.im) : ℝ) : ℂ) *
        ∑' j : ℤ, (thetaGaussianRow τ b (2 * ((j : ℝ) + a)) : ℂ) := by
  rw [(phasePair_reindex_summable a b hτ).tsum_prod, ← tsum_mul_left]
  exact tsum_congr (tsum_phasePair_row a b hτ)

private theorem thetaGaussianRow_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun j : ℤ => thetaGaussianRow τ b (2 * ((j : ℝ) + a))) := by
  have h := (phasePair_reindex_summable a b hτ).prod
  simp only [tsum_phasePair_row a b hτ] at h
  have hc : ((1 / Real.sqrt (2 * τ.im) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (one_div_pos.mpr (Real.sqrt_pos.2 (show 0 < 2 * τ.im by positivity))))
  exact Complex.summable_ofReal.mp ((summable_mul_left_iff hc).mp h)

private def doubleWithBit : (Fin 2 × ℤ) ≃ ℤ where
  toFun p := 2 * p.2 + (p.1.1 : ℤ)
  invFun n := (⟨(n % 2).toNat, by omega⟩, n / 2)
  left_inv p := by
    have hp := p.1.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · dsimp
      omega
  right_inv n := by dsimp; omega

private theorem theta_pair_gaussian (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖ModularForm.eta τ‖ ^ 2 *
      ((freeSectorThetaRealPhase a b τ ^ 2 + freeSectorThetaRealPhase a (b + 1 / 2) τ ^ 2) / 2) =
      (1 / Real.sqrt (2 * τ.im)) * ∑' j : ℤ, thetaGaussianRow τ b (2 * ((j : ℝ) + a)) := by
  have he := (tsum_phasePair_even a b hτ).trans (tsum_phasePair_even_poisson a b hτ)
  rw [tsum_phasePair_eq a b hτ, tsum_phasePair_eq a (b + 1 / 2) hτ,
    ← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div] at he
  calc
    _ = (‖ModularForm.eta τ‖ ^ 2 * freeSectorThetaRealPhase a b τ ^ 2 +
      ‖ModularForm.eta τ‖ ^ 2 * freeSectorThetaRealPhase a (b + 1 / 2) τ ^ 2) / 2 := by ring
    _ = _ := Complex.ofReal_injective he

private theorem sum_thetaGaussianRow (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑ i : Fin 2, ∑' j : ℤ, thetaGaussianRow τ b (2 * ((j : ℝ) + (a + (i.1 : ℝ) / 2)))) =
      ∑' j : ℤ, thetaGaussianRow τ b ((j : ℝ) + 2 * a) := by
  let f (i : Fin 2) (j : ℤ) := thetaGaussianRow τ b (2 * ((j : ℝ) + (a + (i.1 : ℝ) / 2)))
  let g (j : ℤ) := thetaGaussianRow τ b ((j : ℝ) + 2 * a)
  have hf : Summable (fun p : Fin 2 × ℤ => f p.1 p.2) := by
    have hn (p : Fin 2 × ℤ) : 0 ≤ f p.1 p.2 := by
      apply tsum_nonneg
      exact fun _ => Real.exp_nonneg _
    refine (summable_prod_of_nonneg (f := fun p : Fin 2 × ℤ => f p.1 p.2) hn).2 ⟨?_, ?_⟩
    · intro i
      exact thetaGaussianRow_summable (a + (i.1 : ℝ) / 2) b hτ
    · exact (hasSum_fintype (fun i : Fin 2 => ∑' j : ℤ, f i j)).summable
  have hg (p : Fin 2 × ℤ) : f p.1 p.2 = g (doubleWithBit p) := by
    change thetaGaussianRow τ b (2 * ((p.2 : ℝ) + (a + (p.1.1 : ℝ) / 2))) =
      thetaGaussianRow τ b (((2 * p.2 + (p.1.1 : ℤ) : ℤ) : ℝ) + 2 * a)
    congr 1
    push_cast
    ring
  change (∑ i : Fin 2, ∑' j : ℤ, f i j) = ∑' j : ℤ, g j
  calc
    _ = ∑' p : Fin 2 × ℤ, f p.1 p.2 := hf.tsum_prod.trans (tsum_fintype _)
      |>.symm
    _ = ∑' p : Fin 2 × ℤ, g (doubleWithBit p) := tsum_congr hg
    _ = _ := doubleWithBit.tsum_eq g

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`] and KSW (11), (34).
Half the sum of the four parity theta squares is a
positive shifted lattice Gaussian. The phases and upper-half-plane shape
are arbitrary. The finite-size factor uses the actual Dedekind eta. -/
theorem sum_freeSectorThetaRealPhase_sq (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑ i : Fin 2 × Fin 2,
      freeSectorThetaRealPhase (a + (i.1.1 : ℝ) / 2) (b + (i.2.1 : ℝ) / 2) τ ^ 2) / 2 =
      (∑' j : ℤ, ∑' l : ℤ, Real.exp (-(Real.pi / 2) *
        (τ.im * ((j : ℝ) + 2 * a) ^ 2 +
          ((l : ℝ) + 2 * b - τ.re * ((j : ℝ) + 2 * a)) ^ 2 / τ.im))) /
        (‖ModularForm.eta τ‖ ^ 2 * Real.sqrt (2 * τ.im)) := by
  let P (i : Fin 2 × Fin 2) :=
    freeSectorThetaRealPhase (a + (i.1.1 : ℝ) / 2) (b + (i.2.1 : ℝ) / 2) τ ^ 2
  let d := ‖ModularForm.eta τ‖ ^ 2
  let y := Real.sqrt (2 * τ.im)
  have hd : d ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero hτ))
  have hy : y ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 2 * τ.im)).ne'
  change (∑ i, P i) / 2 = (∑' j : ℤ, thetaGaussianRow τ b ((j : ℝ) + 2 * a)) / (d * y)
  have hhalf : (∑ i, P i) / 2 =
      ∑ i : Fin 2, (freeSectorThetaRealPhase (a + (i.1 : ℝ) / 2) b τ ^ 2 +
        freeSectorThetaRealPhase (a + (i.1 : ℝ) / 2) (b + 1 / 2) τ ^ 2) / 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp [P, Fin.sum_univ_two]
  have he : d * ((∑ i, P i) / 2) =
      (1 / y) * ∑' j : ℤ, thetaGaussianRow τ b ((j : ℝ) + 2 * a) := by
    rw [hhalf, Finset.mul_sum]
    change (∑ i : Fin 2, ‖ModularForm.eta τ‖ ^ 2 *
      ((freeSectorThetaRealPhase (a + (i.1 : ℝ) / 2) b τ ^ 2 +
        freeSectorThetaRealPhase (a + (i.1 : ℝ) / 2) (b + 1 / 2) τ ^ 2) / 2)) = _
    simp_rw [theta_pair_gaussian _ b hτ]
    rw [← Finset.mul_sum, sum_thetaGaussianRow a b hτ]
  apply (eq_div_iff (mul_ne_zero hd hy)).2
  calc
    _ = (d * ((∑ i, P i) / 2)) * y := by ring
    _ = _ := by rw [he]; field_simp [hy]

end

end TiltedIsing.Impl.RG

end
