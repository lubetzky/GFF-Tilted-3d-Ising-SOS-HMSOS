-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledParentAxis
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDisplacedRow
import Mathlib.Tactic

/-! # Uniform selected shell rows on the adapted source chart -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform

/-- Uniform pointwise spatial decay through any fixed derivative order on the
actual continuous shell interpolation (the proof of Lemma 5.18 [`lem:infrared-covariance`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
The extra derivative of a four-jet line uses order five. -/
private theorem shellMultiplier_uniform_pointwise_jet_decay_of_inverseBound {I : ℝ} (hI : 0 ≤ I)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
        Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets g (infraredScale D.shell j) A B →
        ∀ a b : ℕ, a + b ≤ N → ∀ x : ℝ × ℝ,
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
            C * infraredScale D.shell j ^ (1 + (a + b)) *
              Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x)) := by
  classical
  let R := 2 * max I 1
  choose C₀ c₀ hC₀ hc₀ hdec using fun i : Fin (N + 1) × Fin (N + 1) =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B
      (by dsimp [R]; positivity) hA hB i.1.val i.2.val
  let Cmax := 1 + ∑ i : Fin (N + 1) × Fin (N + 1), C₀ i
  let cmin := Finset.univ.inf' Finset.univ_nonempty c₀
  have hCmax : 0 < Cmax := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC₀ i).le)
    dsimp [Cmax]
    linarith
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hc₀ i
  let P : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let Q : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨P * Cmax, cmin / Q, by positivity, div_pos hcmin hQ, ?_⟩
  intro D hInv hCutoff j g hg hsupp hjets a b hab x
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let i : Fin (N + 1) × Fin (N + 1) := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have hRadius : adaptedRescaledSupportRadius D ≤ R :=
    mul_le_mul_of_nonneg_left (max_le_max hInv le_rfl) (by norm_num)
  have hfourier := hdec i (shellRescaledMultiplier g s)
    (shellRescaledMultiplier_contDiff hg s) ((shellRescaledMultiplier_support_ball D j hsupp).trans (Metric.closedBall_subset_closedBall hRadius))
    hjets
  have hCi : C₀ i ≤ Cmax := by
    have h := Finset.single_le_sum (f := C₀) (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
    dsimp [Cmax]
    linarith
  have hci : cmin ≤ c₀ i := Finset.inf'_le c₀ (Finset.mem_univ i)
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg
    (hasCompactSupport_of_support_adaptedAnnulus D j hsupp) s hs a b x]
  have h := infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b)) x
  refine h.trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCi hP.le)
      (pow_nonneg hs.le _)
  · apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_right hci hQ.le
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg (s * momentumNorm x))
    change -(c₀ i / Q) * Real.sqrt (s * momentumNorm x) ≤
      -(cmin / Q) * Real.sqrt (s * momentumNorm x)
    linarith

private theorem sourceShellJetInterpolation_differentiable
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a b : ℕ) :
    Differentiable ℝ (sourceShellJetInterpolation g a b) := by
  let F := fun q => infraredMomentumPower a b q * g q
  have hF : Continuous F := ((infraredMomentumPower_contDiff a b).mul hg).continuous
  have hFc : HasCompactSupport F := hc.mul_left
  have hFT := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
    (hF.integrable_of_hasCompactSupport hFc) (infrared_compact_first_moment hF hFc)
  unfold sourceShellJetInterpolation
  rw [shellInverseFourierInterpolation_multiPartial hg hc a b]
  simp_rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
  have hmap : Differentiable ℝ (fun z : ℂ =>
      (-z.re / (2 * Real.pi), -z.im / (2 * Real.pi))) := by fun_prop
  exact (hFT.comp hmap).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

private theorem norm_sourceShellJetInterpolation_fderiv_le
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (a b : ℕ) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h₁ : ‖sourceShellJetInterpolation g (a + 1) b z‖ ≤ M)
    (h₂ : ‖sourceShellJetInterpolation g a (b + 1) z‖ ≤ M) :
    ‖fderiv ℝ (sourceShellJetInterpolation g a b) z‖ ≤ 2 * M := by
  have hf := sourceShellJetInterpolation_differentiable hg hc a b
  let e := Complex.equivRealProdCLM
  let F := shellMultiPartial (shellInverseFourierInterpolation g) (a, b)
  have heq : sourceShellJetInterpolation g a b = F ∘ e := rfl
  have hF : Differentiable ℝ F := by
    have hcomp := hf.comp (f := e.symm) e.symm.differentiable
    simpa [heq, Function.comp_assoc] using hcomp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [heq, fderiv_comp z (hF (e z)) (e.differentiable z)]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
  change ‖fderiv ℝ F (e z) (e v)‖ ≤ 2 * M * ‖v‖
  rw [show fderiv ℝ F (e z) (e v) =
    v.re • sourceShellJetInterpolation g (a + 1) b z +
      v.im • sourceShellJetInterpolation g a (b + 1) z from
      shellInverseFourierInterpolation_jet_fderiv_apply hg hc a b (e z) (e v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ‖v‖ * M + ‖v‖ * M :=
      add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm v) h₂ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The spatially weighted first difference of a shell jet keeps one extra
power of scale after summation, with explicit displacement cost. The
jet orders include all physical black and white leg pairs, whose total
derivative order is at most four (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceShellJet_weightedDifference_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
        Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets g (infraredScale D.shell j) A B →
        ∀ a b : ℕ, a + b ≤ 4 → ∀ u : ℤ × ℤ,
          let s := infraredScale D.shell j
          let h (x : ℤ × ℤ) := sourceShellJetInterpolation g a b (jetShellSite x + jetShellSite u) -
            sourceShellJetInterpolation g a b (jetShellSite x)
          Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) * ‖h x‖) ∧
          infraredWeightedL1 s c h ≤ C * s ^ (a + b) * ‖jetShellSite u‖ *
            Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨P, c, hP, hc, hpoint⟩ := shellMultiplier_uniform_pointwise_jet_decay_of_inverseBound hI A B hA hB 5
  obtain ⟨K, hK, hweighted⟩ := sourceShellRow_weightedDifference_of_fderiv c
    1 hc one_pos
  refine ⟨2 * P * K, c, by positivity, hc, ?_⟩
  intro D hInv hCutoff j g hg hsupp hjets a b hab u
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  have hdecay (z : ℂ) :
      ‖fderiv ℝ (sourceShellJetInterpolation g a b) z‖ ≤
        (2 * P * s ^ (2 + (a + b))) * Real.exp (-c * Real.sqrt (s * ‖z‖)) := by
    let M := P * s ^ (2 + (a + b)) * Real.exp (-c * Real.sqrt (s * ‖z‖))
    have bound (i k : ℕ) (hik : i + k = a + b + 1) :
        ‖sourceShellJetInterpolation g i k z‖ ≤ M := by
      unfold sourceShellJetInterpolation M
      have h := hpoint D hInv hCutoff j g hg hsupp hjets i k (by omega) (z.re, z.im)
      rwa [jetKernelOneStep_momentumNorm, show 1 + (i + k) = 2 + (a + b) by omega] at h
    have h := norm_sourceShellJetInterpolation_fderiv_le hg hcompact a b z
      (M := M) (by dsimp [M]; positivity)
      (bound (a + 1) b (by omega)) (bound a (b + 1) (by omega))
    exact h.trans_eq (by dsimp [M]; ring)
  have h := hweighted s (2 * P * s ^ (2 + (a + b))) hs ((infraredScale_le_dStar D.shell j).trans hCutoff)
    (by positivity) _ (sourceShellJetInterpolation_differentiable hg hcompact a b) hdecay u
  refine ⟨h.1, h.2.trans_eq ?_⟩
  let R := Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))
  change K * (2 * P * s ^ (2 + (a + b)) * ‖jetShellSite u‖ * R) / s ^ 2 =
    2 * P * K * s ^ (a + b) * ‖jetShellSite u‖ * R
  rw [pow_add s 2 (a + b)]
  field_simp

/-- The differentiated line used in the connected Gaussian step has a
uniform weighted displacement estimate. Each moved leg costs one
relative displacement, with no loss of the additional scale power. -/
private theorem jetShellMultiplierJets_weightedDifference_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let h (x : ℤ × ℤ) := J (x + u) - J x
          Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) * ‖h x‖) ∧
          infraredWeightedL1 s c h ≤ C * s ^ (m.order + n.order) * ‖jetShellSite u‖ *
            Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨C, c, hC, hc, hdecay⟩ := sourceShellJet_weightedDifference_of_rescaledJets_of_inverseBound hI A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro D hInv hCutoff j G w hG hsupp hjets m n u
  let a := m.val 0 + n.val 0
  let b := m.val 1 + n.val 1
  have hab : a + b = m.order + n.order := by
    simp [a, b, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hdeg : a + b ≤ 4 := by
    rw [hab]
    have hm : m.order ≤ 2 := m.property
    have hn : n.order ≤ 2 := n.property
    omega
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  have h := hdecay D hInv hCutoff j (G w) hG hsupp hjets a b hdeg u
  dsimp only at h ⊢
  rw [hab] at h
  have hnorm := fun x => norm_jetShellMultiplierJets_displacement_eq G w hG hcompact m n x u
  refine ⟨?_, ?_⟩
  · simpa only [hnorm] using h.1
  · unfold infraredWeightedL1 at h ⊢
    simpa only [hnorm] using h.2

/-- The selected line of the physical shell has summable first differences
in the BBF parent coordinate. The row includes the lattice counting
factor and retains the powers of both derivative labels. -/
private theorem sourceShellSelectedDisplacedRow_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let row (t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (2 + m.order + n.order) * ‖jetShellSite u‖ *
              Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨C, c, hC, hc, hdiff⟩ := jetShellMultiplierJets_weightedDifference_of_rescaledJets_of_inverseBound hI A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro D hInv hCutoff j G w hG hsup hjets m n κ hκc u offset reverse s J row
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let f (y : ℤ × ℤ) := s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
  let major (y : ℤ × ℤ) :=
    Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (y.1, y.2))) * ‖J (y + u) - J y‖
  have hmajor := hdiff D hInv hCutoff j G w hG hsup hjets m n u
  change Summable major ∧ _ at hmajor
  have hline (y : ℤ × ℤ) :
      jetKernelOneStepLineWeight κ s y ≤
        Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (y.1, y.2))) := by
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_right hκc (Real.sqrt_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hs.le))
      (by positivity)
    change ‖rgIntegerDisplacement y‖ ≤ momentumNorm (rgIntegerDisplacement y)
    exact momentumProductNorm_le _
  have hle (y : ℤ × ℤ) : f y ≤ s ^ 2 * major y := by
    unfold f major
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hline y) (sq_nonneg s))
      (norm_nonneg _)
  have hf : Summable f := (hmajor.1.mul_left _).of_nonneg_of_le
    (fun y => by unfold f jetKernelOneStepLineWeight; positivity) hle
  have hsum := sourceShellLine_sum_parentCoord f offset reverse
  change (Summable row ↔ Summable f) ∧ (∑' t, row t) = ∑' y, f y at hsum
  change Summable row ∧ _
  refine ⟨hsum.1.mpr hf, ?_⟩
  rw [hsum.2]
  have hbound := hf.tsum_le_tsum hle (hmajor.1.mul_left (s ^ 2))
  rw [tsum_mul_left] at hbound
  calc
    _ ≤ s ^ 2 * ∑' y, major y := hbound
    _ ≤ s ^ 2 * (C * s ^ (m.order + n.order) * ‖jetShellSite u‖ *
        Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))) :=
      mul_le_mul_of_nonneg_left hmajor.2 (sq_nonneg s)
    _ = _ := by
      simp only [Nat.add_assoc, pow_add]
      ring

/-- A unit lattice displacement in either coordinate has a summable
selected row, bounded by the ordinary row size times one more power of
scale. The weight is evaluated at the translated line itself. Uniformity
includes an arbitrary offset and sign of the integrated parent variable. -/
private theorem sourceShellUnitDisplacedRow_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool), ‖rgIntegerDisplacement u‖ ≤ 1 →
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let row (t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
          Summable row ∧ (∑' t, row t) ≤ C * s ^ (2 + m.order + n.order) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceShellSelectedDisplacedRow_of_rescaledJets_of_inverseBound hI A B hA hB
  let R := Real.sqrt 2
  let a := Real.exp (c * Real.sqrt (1 * R))
  refine ⟨C * R * a, c, by dsimp [a, R]; positivity, hc, ?_⟩
  intro D hInv hCutoff j G w hG hsup hj m n κ hκ u offset reverse hu
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have h := hrow D hInv hCutoff j G w hG hsup hj m n hκ u offset reverse
  refine ⟨h.1, h.2.trans ?_⟩
  have hu' : ‖jetShellSite u‖ ≤ R := by
    rw [← jetKernelOneStep_momentumNorm]
    exact (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement u)).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu)
  have hexp : Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) ≤ a := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul ((infraredScale_le_dStar D.shell j).trans hCutoff) hu'
        (norm_nonneg _) zero_le_one)) hc.le)
  calc
    _ ≤ C * s ^ (2 + m.order + n.order) * R * a := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu' (by positivity)) hexp
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

private theorem sourceDisplacement_abs_sign_le_one (z : ℤ) : |(z.sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    norm_num
  · norm_num [Int.sign]
  · rw [Int.sign_eq_one_of_pos h]
    norm_num

private theorem sourceDisplacement_axis_step_le_one (z : ℤ) :
    ‖rgIntegerDisplacement (z.sign, 0)‖ ≤ 1 ∧
      ‖rgIntegerDisplacement (0, z.sign)‖ ≤ 1 := by
  have h := sourceDisplacement_abs_sign_le_one z
  constructor
  · change ‖((z.sign : ℝ), ((0 : ℤ) : ℝ))‖ ≤ 1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  · change ‖(((0 : ℤ) : ℝ), (z.sign : ℝ))‖ ≤ 1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h

/-- The complete displaced selected row is summed in its actual parent
coordinate, using the line weight at each intermediate site of the path.
The two signed axis directions cover black or white moves by the
corresponding choice of displacement. The cost is a single dimensionless
first moment multiplying the ordinary selected-row scale factor
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceShellSelectedAxisRows_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let line (base step t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset + base
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + step) - J y‖
          let row (t : ℤ × ℤ) :=
            (∑ k ∈ Finset.range u.1.natAbs, line (sourceDisplacementHorizontal u k) (u.1.sign, 0) t) +
              ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k) (0, u.2.sign) t
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (1 + m.order + n.order) * (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceShellUnitDisplacedRow_of_rescaledJets_of_inverseBound hI A B hA hB
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro D hInv hCutoff j G w hG hsupp hj m n κ hκ u offset reverse s J line row
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hr (base step : ℤ × ℤ) (hstep : ‖rgIntegerDisplacement step‖ ≤ 1) :
      Summable (line base step) ∧
        (∑' t, line base step t) ≤ C * s ^ (2 + m.order + n.order) := by
    simpa only [line, add_assoc] using hrow D hInv hCutoff j G w hG hsupp hj m n hκ step (offset + base) reverse hstep
  have hH (k : ℕ) := hr (sourceDisplacementHorizontal u k) (u.1.sign, 0)
    (sourceDisplacement_axis_step_le_one u.1).1
  have hV (k : ℕ) := hr (sourceDisplacementVertical u k) (0, u.2.sign)
    (sourceDisplacement_axis_step_le_one u.2).2
  have hHs := summable_sum (s := Finset.range u.1.natAbs) (fun k _ => (hH k).1)
  have hVs := summable_sum (s := Finset.range u.2.natAbs) (fun k _ => (hV k).1)
  refine ⟨hHs.add hVs, ?_⟩
  change (∑' t, ((∑ k ∈ Finset.range u.1.natAbs, line (sourceDisplacementHorizontal u k)
    (u.1.sign, 0) t) + ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k)
      (0, u.2.sign) t)) ≤ _
  rw [hHs.tsum_add hVs, Summable.tsum_finsetSum (fun k _ => (hH k).1),
    Summable.tsum_finsetSum (fun k _ => (hV k).1)]
  calc
    _ ≤ (∑ _k ∈ Finset.range u.1.natAbs, C * s ^ (2 + m.order + n.order)) +
        ∑ _k ∈ Finset.range u.2.natAbs, C * s ^ (2 + m.order + n.order) :=
      add_le_add (Finset.sum_le_sum fun k _ => (hH k).2) (Finset.sum_le_sum fun k _ => (hV k).2)
    _ = ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) * (C * s ^ (2 + m.order + n.order)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
      ring
    _ ≤ (2 * ‖rgIntegerDisplacement u‖) * (C * s ^ (2 + m.order + n.order)) :=
      mul_le_mul_of_nonneg_right (sourceDisplacementAxis_length_le u) (by positivity)
    _ = _ := by
      simp only [Nat.add_assoc, pow_add]
      ring

/-- The selected axis row of an actual Wick history obeys the displaced
shell estimate in its parent anchor variable. This preserves both jet
orders and pays exactly one scaled displacement moment
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGShellParentAxisRow_of_rescaledJets_of_inverseBound
    {I : ℝ} (hI : 0 ≤ I) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∀ {κ : ℝ}, κ ≤ c / 2 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
          (v : {v : Fin (r + 1) // v ≠ root}) (moveBlack : Bool) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
          let row t := sourceRGSelectedAxisRow (sourceRGShellPairing D G) κ s
            (endpoints t) moveBlack u
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (1 + (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order) *
              (s * ‖rgIntegerDisplacement u‖) := by
  classical
  obtain ⟨C, c, hC, hc, H⟩ := sourceShellSelectedAxisRows_of_rescaledJets_of_inverseBound hI A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro D hInv hCutoff j G hG hsupp hjets κ hκ r q n a h root pivot y v moveBlack u s endpoints row
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  let ν := infraredLabelFlavor l.1.1
  let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) l.1.2 m.1.2 ν
  let reverse : Bool := decide (a.owner b ≠ v.val)
  have he (t : ℤ × ℤ) :
      endpoints t = ((l.1, l.2 + if a.owner b = v.val then t else 0),
        (m.1, m.2 + if a.owner b = v.val then 0 else t)) := rfl
  have hd (t : ℤ × ℤ) :
      (endpoints t).1.2 - (endpoints t).2.2 =
        (if reverse then -t else t) + (l.2 - m.2) := by
    rw [he]
    by_cases hb : a.owner b = v.val
    · simp [reverse, hb]
      abel
    · simp [reverse, hb]
      abel
  let line (base step t : ℤ × ℤ) :=
    let x := (if reverse then -t else t) + (l.2 - m.2) + base
    s ^ 2 * jetKernelOneStepLineWeight κ s x * ‖J (x + step) - J x‖
  let R (t : ℤ × ℤ) :=
    (∑ k ∈ Finset.range u.1.natAbs,
      line (sourceDisplacementHorizontal u k) (u.1.sign, 0) t) +
    ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k) (0, u.2.sign) t
  have hR : Summable R ∧ (∑' t, R t) ≤
      C * s ^ (1 + l.1.2.order + m.1.2.order) * (s * ‖rgIntegerDisplacement u‖) :=
    H D hInv hCutoff j G ν (hG ν) (hsupp ν) (hjets ν) l.1.2 m.1.2 hκ u (l.2 - m.2) reverse
  change Summable row ∧ (∑' t, row t) ≤
    C * s ^ (1 + l.1.2.order + m.1.2.order) * (s * ‖rgIntegerDisplacement u‖)
  by_cases hcolor : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      ν = infraredLabelFlavor m.1.1
  · have hr (t : ℤ × ℤ) : row t = R t := by
      have hp (z : ℤ × ℤ) :
          (if moveBlack then (endpoints t).1.2 + z else (endpoints t).1.2) -
            (if moveBlack then (endpoints t).2.2 else (endpoints t).2.2 - z) =
            (if reverse then -t else t) + (l.2 - m.2) + z := by
        rw [← hd]
        cases moveBlack <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> abel
      simp only [row, sourceRGSelectedAxisRow, sourceRGShellPairing,
        jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
      have hl : (endpoints t).1.1 = l.1 := rfl
      have hm : (endpoints t).2.1 = m.1 := rfl
      simp only [hl, hm, hcolor, true_and, ite_true, hp, add_assoc, R, line, ν, J]
    exact ⟨hR.1.congr (fun t => (hr t).symm), (tsum_congr hr).trans_le hR.2⟩
  · have hr (t : ℤ × ℤ) : row t = 0 := by
      have hl : (endpoints t).1.1 = l.1 := rfl
      have hm : (endpoints t).2.1 = m.1 := rfl
      simp [row, sourceRGSelectedAxisRow, sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, hl, hm, hcolor, ν]
    refine ⟨summable_zero.congr (fun t => (hr t).symm), ?_⟩
    rw [tsum_congr hr, tsum_zero]
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    positivity

/-- Common selected-line estimates for the rescaled jets of a smooth
annular multiplier. The estimate spends one scaled displacement from the
marked child. The constants precede the chart, scale, flavor, and
BBF parent coordinate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGShellRescaledParentAxisRow_of_uniformJets
    {I : ℝ} (hI : 0 ≤ I) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (D.shell.dStar : ℝ) ≤ 1 → ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∀ {κ : ℝ}, κ ≤ c / 2 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
          (v : {v : Fin (r + 1) // v ≠ root}) (moveBlack : Bool) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
          let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing (sourceRGShellPairing D G) s) κ s
            (endpoints t) moveBlack u
          Summable row ∧ (∑' t, row t) ≤
            C * s *
              (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨C, c, hC, hc, H⟩ := sourceRGShellParentAxisRow_of_rescaledJets_of_inverseBound hI hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro D hInv hCutoff j G hG hSup hJets κ hκ r q n a h root pivot y v black u s endpoints row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let g₀ := sourceRGShellPairing D G
  let row₀ t := sourceRGSelectedAxisRow g₀ κ s (endpoints t) black u
  let d := (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order
  let A := (s ^ d)⁻¹
  have hrow : row = fun t => A * row₀ t := by
    funext t
    have h₁ : (endpoints t).1.1 = (endpoints 0).1.1 := rfl
    have h₂ : (endpoints t).2.1 = (endpoints 0).2.1 := rfl
    simpa only [row, row₀, g₀, A, d, h₁, h₂] using
      sourceRGSelectedAxisRow_rescaleJets g₀ (κ := κ) hs
        (endpoints t).1 (endpoints t).2 black u
  obtain ⟨hS, hM⟩ := H D hInv hCutoff j G hG hSup hJets hκ a h root pivot y v black u
  change Summable row₀ at hS
  change (∑' t, row₀ t) ≤
    C * s ^ (1 + (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order) *
      (s * ‖rgIntegerDisplacement u‖) at hM
  rw [Nat.add_assoc] at hM
  change (∑' t, row₀ t) ≤ C * s ^ (1 + d) * (s * ‖rgIntegerDisplacement u‖) at hM
  rw [hrow]
  refine ⟨hS.mul_left A, ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hM (by dsimp only [A]; positivity)).trans_eq
  rw [pow_add, pow_one]
  dsimp only [A]
  field_simp [hs.ne']

end TiltedIsing.Impl.RG
