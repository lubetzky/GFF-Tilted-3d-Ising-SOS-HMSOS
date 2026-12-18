-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! # Third derivative of the quartic-regularized log dispersion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set
open scoped ContDiff

private noncomputable def quarticLogArgument (z : ℂ × ℝ) : ℝ :=
  (Complex.normSq z.1)^2 + z.2^4

private theorem quarticLogArgument_contDiff :
    ContDiff ℝ 3 quarticLogArgument := by
  have hre : ContDiff ℝ 3 (fun z : ℂ × ℝ => z.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ 3 (fun z : ℂ × ℝ => z.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  change ContDiff ℝ 3 (fun z : ℂ × ℝ => (Complex.normSq z.1)^2 + z.2^4)
  simp only [Complex.normSq_apply]
  exact (((hre.mul hre).add (him.mul him)).pow 2).add (contDiff_snd.pow 4)

private theorem rgQuarticLogRegularization_rescale (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (z : ℂ) :
    rgQuarticLogRegularization ε z =
      rgQuarticLogRegularization (ε/R) (R⁻¹ • z) + Real.log R := by
  unfold rgQuarticLogRegularization
  have heq : (Complex.normSq z)^2 + ε^4 =
      R^4 * ((Complex.normSq (R⁻¹ • z))^2 + (ε/R)^4) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    field_simp [hR.ne']
  rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

/-- The quartic regularization cuts off the third logarithmic derivative at the
regularization radius. Smooth derivatives of the logarithm of the normalized
quartic are bounded on the compact set of pairs with total norm one
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgQuarticLogRegularization_thirdDerivative_of_derivativeBounds
    {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℝ × ℝ → ℂ), ContDiff ℝ 3 μ →
      (∀ k i, i ≤ 3 → ‖iteratedFDeriv ℝ i μ k‖ ≤ L) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ k : ℝ × ℝ,
        ‖iteratedFDeriv ℝ 3 (rgQuarticLogRegularization ε ∘ μ) k‖ ≤
          C / (‖μ k‖ + ε)^3 := by
  let U : Set (ℂ × ℝ) := {z | 0 < quarticLogArgument z}
  let S : Set (ℂ × ℝ) := {z | ‖z.1‖ + |z.2| = 1}
  let g (z : ℂ × ℝ) : ℝ := Real.log (quarticLogArgument z)/4
  have hU : IsOpen U := isOpen_lt continuous_const quarticLogArgument_contDiff.continuous
  have hScompact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_eq
      (continuous_fst.norm.add continuous_snd.abs) continuous_const
    refine (isCompact_closedBall (0 : ℂ × ℝ) 1).of_isClosed_subset hclosed ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    change ‖z.1‖ + |z.2| = 1 at hz
    constructor <;> linarith [norm_nonneg z.1, abs_nonneg z.2]
  have hSU : S ⊆ U := by
    intro z hz
    change ‖z.1‖ + |z.2| = 1 at hz
    change 0 < quarticLogArgument z
    unfold quarticLogArgument
    rcases eq_or_ne z.2 0 with h | h
    · have hz' : z.1 ≠ 0 := by
        intro hz'
        simp [h, hz'] at hz
      have := Complex.normSq_pos.mpr hz'
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((show Even (4 : ℕ) by decide).pow_pos h)
  have hg : ContDiffOn ℝ 3 g U :=
    (quarticLogArgument_contDiff.contDiffOn.log (fun z hz => (show 0 < quarticLogArgument z from hz).ne')).div_const 4
  have hbounded (i : Fin 4) : ∃ B : ℝ, ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ i.val g U z‖ ≤ B := by
    have hi : i.val ≤ 3 := by omega
    exact hScompact.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hU.uniqueDiffOn).mono hSU)
  choose B hB using hbounded
  let C₀ := 1 + ∑ i : Fin 4, max 0 (B i)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hbound (i : ℕ) (hi : i ≤ 3) (z : ℂ × ℝ) (hz : z ∈ S) :
      ‖iteratedFDerivWithin ℝ i g U z‖ ≤ C₀ := by
    let j : Fin 4 := ⟨i, by omega⟩
    refine (hB j z hz).trans ((le_max_right 0 _).trans ?_)
    exact (Finset.single_le_sum (f := fun i => max 0 (B i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ j)).trans (by dsimp [C₀]; linarith)
  refine ⟨6*C₀*(L+1)^3, by positivity, ?_⟩
  intro μ hμ hjet ε hε hε₁ k
  let R := ‖μ k‖ + ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : R ≤ L+1 := by
    have h := hjet k 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h
    dsimp [R]
    linarith
  let f (q : ℝ × ℝ) : ℂ × ℝ := (R⁻¹ • μ q, ε/R)
  have hfst : ContDiff ℝ 3 (fun q => R⁻¹ • μ q) := hμ.const_smul R⁻¹
  have hf : ContDiff ℝ 3 f := hfst.prodMk contDiff_const
  have hfU : MapsTo f univ U := by
    intro q _
    change 0 < quarticLogArgument (f q)
    unfold quarticLogArgument f
    positivity
  have hfS : f k ∈ S := by
    change ‖R⁻¹ • μ k‖ + |ε/R| = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      abs_of_pos (div_pos hε hR)]
    rw [mul_comm, ← div_eq_mul_inv, ← add_div, ← show R = ‖μ k‖ + ε from rfl,
      div_self hR.ne']
  have hfjet (i : ℕ) (hi : 1 ≤ i) (hi₃ : i ≤ 3) :
      ‖iteratedFDeriv ℝ i f k‖ ≤ ((L+1)/R)^i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    unfold f
    rw [iteratedFDeriv_prodMk hfst.contDiffAt
      (contDiff_const (c := ε/R)).contDiffAt (by exact_mod_cast hi₃),
      iteratedFDeriv_succ_const, Pi.zero_apply, iteratedFDeriv_const_smul_apply'
        (hμ.contDiffAt.of_le (by exact_mod_cast hi₃))]
    have h' : ‖R⁻¹ • iteratedFDeriv ℝ (j+1) μ k‖ ≤ (L+1)/R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv, mul_comm (L+1)]
      exact mul_le_mul_of_nonneg_left ((hjet k (j+1) hi₃).trans (by linarith)) (by positivity)
    have hprod : ‖(R⁻¹ • iteratedFDeriv ℝ (j+1) μ k).prod
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (j+1) => ℝ × ℝ) ℝ)‖ ≤ (L+1)/R := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro m
      simp only [ContinuousMultilinearMap.prod_apply, ContinuousMultilinearMap.zero_apply,
        Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (ContinuousMultilinearMap.le_opNorm _ m).trans
        (mul_le_mul_of_nonneg_right h' (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    exact hprod.trans (le_self_pow₀ ((one_le_div hR).mpr hR₁) (by omega))
  have hder := norm_iteratedFDerivWithin_comp_le (n := 3) (D := (L+1)/R) hg hf.contDiffOn
    (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 3) hU.uniqueDiffOn uniqueDiffOn_univ hfU (mem_univ k)
    (fun i hi => hbound i hi (f k) hfS) (fun i hi hi₃ => by simpa only [iteratedFDerivWithin_univ] using hfjet i hi hi₃)
  rw [iteratedFDerivWithin_univ] at hder
  have hEq : (rgQuarticLogRegularization ε ∘ μ) = (g ∘ f) + (fun _ => Real.log R) := by
    funext q
    exact rgQuarticLogRegularization_rescale ε R hε hR (μ q)
  have hgf : ContDiff ℝ 3 (g ∘ f) := contDiffOn_univ.mp (hg.comp hf.contDiffOn hfU)
  rw [hEq, iteratedFDeriv_add_apply hgf.contDiffAt (contDiff_const.contDiffAt),
    iteratedFDeriv_succ_const (n := 2), Pi.zero_apply, add_zero]
  norm_num [div_pow, R] at hder ⊢
  simpa only [mul_div_assoc] using hder

/-- Uniform third derivative of the smoothed log of the actual matched
dispersion, in terms of regularized torus distance to the two zeros. -/
theorem rgDressedQuarticLogRegularization_thirdDerivative
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    let P := F.physicalSetup y
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℝ × ℝ,
      ‖iteratedFDeriv ℝ 3
        (rgQuarticLogRegularization ε ∘ physicalDressedDispersion P) k‖ ≤
        C / (min (dist (rgFourierProjection k) p₁) (dist (rgFourierProjection k) p₂) + ε)^3 := by
  intro P p₁ p₂
  obtain ⟨c, hc, hlo⟩ := rgDressedFourierDispersion_globalLower F y
  obtain ⟨A, B, hA, hB, hsm, hjet⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  let L := A * max 1 B ^ 3 * (6 : ℝ)^2
  have hL : 0 < L := by dsimp [L]; positivity
  let μ := physicalDressedDispersion P
  have hs : ContDiff ℝ 3 μ := (hsm y).of_le (by simp)
  have hj (k : ℝ × ℝ) (i : ℕ) (hi : i ≤ 3) :
      ‖iteratedFDeriv ℝ i μ k‖ ≤ L := by
    have h₁ : B ^ i ≤ max 1 B ^ 3 :=
      (pow_le_pow_left₀ hB.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi)
    have h₂ : (i.factorial : ℝ) ≤ 6 := by
      have h := Nat.factorial_le hi
      norm_num at h
      exact_mod_cast h
    exact (hjet y i k).trans (by
      dsimp [L]
      gcongr)
  obtain ⟨C, hC, hb⟩ := rgQuarticLogRegularization_thirdDerivative_of_derivativeBounds hL
  let l := min c 1
  have hl : 0 < l := lt_min hc one_pos
  refine ⟨C/l^3, by positivity, ?_⟩
  intro ε hε hε₁ k
  let r := min (dist (rgFourierProjection k) p₁) (dist (rgFourierProjection k) p₂)
  have hr : 0 ≤ r := le_min dist_nonneg dist_nonneg
  have hk : c * r ≤ ‖μ k‖ := by
    have h := hlo (rgFourierProjection k)
    rwa [rgDressedFourierDispersion_projection] at h
  refine (hb μ hs hj ε hε hε₁ k).trans ?_
  have hle : l * (r+ε) ≤ ‖μ k‖ + ε := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans hk)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le).trans_eq (one_mul ε))
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hle _)

end TiltedIsing.Impl.Transfer
end
