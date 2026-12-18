-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedRows
import TiltedIsing.Impl.Reference.GMT17NativePlaneUniform
import TiltedIsing.Impl.RG.CorrectGramMomentum
import Mathlib.Tactic

/-! # Fourier Gram representation of the charged native line

The discrete momentum and flavor coordinates are represented by
orthonormal characters in the Hilbert space used by the site BBF bound.
This preserves the discrete Fourier squared norm, including its
normalization by the area of the torus.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped InnerProductSpace ComplexConjugate

private theorem character_conj_mul (p : ℝ × ℝ) (x y : Position) :
    conj (positionCharacter p x) * positionCharacter p y = positionCharacter (-p) (x - y) := by
  simp only [positionCharacter, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem norm_positionCharacter (p : ℝ × ℝ) (x : Position) :
    ‖positionCharacter p x‖ = 1 := by
  unfold positionCharacter
  exact Complex.norm_exp_ofReal_mul_I _

private noncomputable def momentumBasis (i : ℤ) : CorrectGramSpace :=
  WithLp.toLp 2 ((correctGramCharacter_memLp (i, 0)).toLp _, 0)

private theorem inner_momentumBasis (i j : ℤ) :
    ⟪momentumBasis i, momentumBasis j⟫_ℂ = if i = j then 1 else 0 := by
  have hFourier := normalizedFourierInverse_one ((j - i), 0)
  rw [normalizedFourierInverse_eq_momentumIntegral] at hFourier
  rw [momentumBasis, momentumBasis, WithLp.prod_inner_apply, inner_zero_right, add_zero,
    L2.inner_def]
  rw [show (if i = j then (1 : ℂ) else 0) = if (j - i, (0 : ℤ)) = (0, 0) then 1 else 0 by
    simp [sub_eq_zero, eq_comm]]
  rw [← hFourier]
  apply integral_congr_ae
  filter_upwards [(correctGramCharacter_memLp (i, 0)).coeFn_toLp,
    (correctGramCharacter_memLp (j, 0)).coeFn_toLp] with p hi hj
  rw [hi, hj, RCLike.inner_apply, mul_comm]
  have hc (v : ℤ) : correctGramCharacter (v, 0) p = positionCharacter p (v, 0) := by
    unfold correctGramCharacter positionCharacter
    rw [mul_comm Complex.I]
  rw [hc, hc, character_conj_mul]
  unfold positionCharacter
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Int.cast_sub, Int.cast_zero,
    sub_zero, mul_zero, add_zero, one_mul]
  ring

private theorem orthonormal_momentumBasis {ι : Type} [Fintype ι] :
    ∃ e : ι → CorrectGramSpace, Orthonormal ℂ e := by
  classical
  let f (i : ι) : ℤ := ((Fintype.equivFin ι i).val : ℤ)
  have hf : Function.Injective f := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Int.ofNat_inj.mp h))
  exact ⟨fun i => momentumBasis (f i), orthonormal_iff_ite.mpr fun i j => by
    simp only [inner_momentumBasis, hf.eq_iff]⟩

private theorem norm_sum_orthonormal {ι : Type} [Fintype ι] {e : ι → CorrectGramSpace}
    (he : Orthonormal ℂ e) (a : ι → ℂ) :
    ‖∑ i, a i • e i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), he.inner_sum]
  change (∑ x, conj (a x) * a x).re = _
  simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem weightedMultiplier_norm_le (n j : ℕ) (z : ℂ) (a : Fin 4)
    (K : ℝ) (hK : ∀ k : Site n, ‖covarianceMultiplier j z a (finiteModeMomentum k)‖ ≤ K)
    (k : Site n) :
    ‖((side n : ℂ) ^ 2)⁻¹ * covarianceMultiplier j z a (finiteModeMomentum k) / 2‖ ≤
      ((side n : ℝ) ^ 2)⁻¹ * K / 2 := by
  simp only [norm_div, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  gcongr
  exact hK k

/-- Gram vectors for the actual native charged matrix at a fixed shell,
uniform over period and incoming ratio on a compact subdisc. -/
theorem nativeChargedCovariance_gram (j : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      let C := nativeChargedCovariance n (finiteCovariance n j z)
      ∃ u v : Fin (2 * pairCount n) → CorrectGramSpace,
        (∀ s t, C s t = ⟪u s, v t⟫_ℂ) ∧
        (∀ s, ‖u s‖ ≤ γ) ∧ (∀ t, ‖v t‖ ≤ γ) := by
  classical
  choose K hK hbound using fun a : Fin 4 => covarianceLift_norm_le_compact j a hρ
  let D := ∑ a : Fin 4, K a
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => hK a
  refine ⟨Real.sqrt (D / 2), Real.sqrt_nonneg _, fun n z hz => ?_⟩
  obtain ⟨e, he⟩ := orthonormal_momentumBasis (ι := Site n × Fin 4)
  let m (p : Site n × Fin 4) : ℂ :=
    ((side n : ℂ) ^ 2)⁻¹ * covarianceMultiplier j z p.2 (finiteModeMomentum p.1) / 2
  let F (g : ℂ → ℂ) (x p : Site n × Fin 4) : ℂ :=
    if p.2 = x.2 then positionCharacter (finiteModeMomentum p.1) (liftSite x.1) * g (m p) else 0
  let V (g : ℂ → ℂ) (s : Fin (2 * pairCount n)) : CorrectGramSpace :=
    ∑ p, F g ((nativeFastSiteEquiv n).symm s) p • e p
  have hnorm (g : ℂ → ℂ) (hg : ∀ ζ, ‖g ζ‖ = Real.sqrt ‖ζ‖) (s : Fin (2 * pairCount n)) :
      ‖V g s‖ ≤ Real.sqrt (D / 2) := by
    let x := (nativeFastSiteEquiv n).symm s
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [show V g s = ∑ p, F g x p • e p from rfl, norm_sum_orthonormal he, Fintype.sum_prod_type]
    simp only [F, norm_mul, norm_positionCharacter, one_mul, hg, apply_ite (fun w : ℂ => ‖w‖),
      norm_zero, apply_ite (fun a : ℝ => a ^ 2), zero_pow (by decide : 2 ≠ 0)]
    simp_rw [Real.sq_sqrt (norm_nonneg (m _)), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcap (k : Site n) : ‖m (k, x.2)‖ ≤ ((side n : ℝ) ^ 2)⁻¹ * (D / 2) := by
      have h (q : Site n) : ‖covarianceMultiplier j z x.2 (finiteModeMomentum q)‖ ≤ D := by
        rw [covarianceMultiplier_finiteMode_eq_lift]
        exact (hbound x.2 z hz _).trans (Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ _))
      convert weightedMultiplier_norm_le n j z x.2 D h k using 1 <;> ring
    refine (Finset.sum_le_sum fun k _ => hcap k).trans_eq ?_
    have hcount : (Fintype.card (Site n) : ℝ) = (side n : ℝ) ^ 2 := by
      simp [Site, Fintype.card_prod, pow_two]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcount, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne (side n))), one_mul]
  refine ⟨V infraredGramLeft, V infraredGramRight, ?_,
    hnorm _ (fun ζ => (infraredGramFactor_norms ζ).1),
    hnorm _ (fun ζ => (infraredGramFactor_norms ζ).2)⟩
  intro s t
  obtain ⟨x, rfl⟩ := (nativeFastSiteEquiv n).surjective s
  obtain ⟨y, rfl⟩ := (nativeFastSiteEquiv n).surjective t
  rw [nativeChargedCovariance_site]
  simp only [V, Equiv.symm_apply_apply, he.inner_sum]
  have hterm (p : Site n × Fin 4) :
      conj (F infraredGramLeft x p) * F infraredGramRight y p =
        if p.2 = x.2 ∧ p.2 = y.2 then
          positionCharacter (-(finiteModeMomentum p.1)) (liftSite x.1 - liftSite y.1) * m p
        else 0 := by
    unfold F
    by_cases hx : p.2 = x.2
    · rw [ite_eq_left hx]
      by_cases hy : p.2 = y.2
      · rw [ite_eq_left hy, ite_eq_left (And.intro hx hy), map_mul, mul_mul_mul_comm,
          character_conj_mul, infraredGramFactor_inner]
      · rw [ite_eq_right hy, ite_eq_right (show ¬ (p.2 = x.2 ∧ p.2 = y.2) from fun h => hy h.2), mul_zero]
    · rw [ite_eq_right hx, ite_eq_right (show ¬ (p.2 = x.2 ∧ p.2 = y.2) from fun h => hx h.1), map_zero, zero_mul]
  simp_rw [hterm]
  by_cases hxy : x.2 = y.2
  · simp only [finiteCovariance, ite_eq_left hxy]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hs (k : Site n) :
        (∑ b : Fin 4, if b = x.2 ∧ b = y.2 then
          positionCharacter (-(finiteModeMomentum k)) (liftSite x.1 - liftSite y.1) * m (k, b)
          else 0) =
          positionCharacter (-(finiteModeMomentum k)) (liftSite x.1 - liftSite y.1) * m (k, x.2) := by
      simp [← hxy]
    simp_rw [hs]
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [m]
    ring
  · simp only [finiteCovariance, ite_eq_right hxy, zero_div]
    symm
    exact Finset.sum_eq_zero fun p _ => ite_eq_right (fun h => hxy (h.1.symm.trans h.2))

end TiltedIsing.Impl.Reference.GMT17Native
