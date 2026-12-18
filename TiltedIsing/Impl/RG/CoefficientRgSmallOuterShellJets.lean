-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.CoefficientRgUniformAbsorbedReferenceShell
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedCurvatureFourier
import Mathlib.Tactic

/-! # Uniform absorbed shell jets at small outer cutoffs -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

private theorem ballJets_of_frechet {f : ℝ × ℝ → ℂ} {A B R : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hj : ∀ q, ‖q‖ ≤ R → ∀ n,
      ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2) :
    AdaptedRemainderBallJets f A B R :=
  fun q hq a b => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q
    (Set.mem_univ q) a b).trans (hj q hq _)

private theorem curvature_subtraction
    {K : Set (ℝ × ℝ)} {cut l e : ℝ × ℝ → ℂ} {v : ℝ}
    (hsupp : Function.support cut ⊆ K)
    (hnz : ∀ q ∈ K, l q ≠ 0 ∧ l q + (v : ℂ) * e q ≠ 0) (q : ℝ × ℝ) :
    cut q / (l q + (v : ℂ) * e q) =
      cut q / l q + (-(v : ℂ)) * runningCurvatureErrorSymbol cut l e v q := by
  by_cases hq : q ∈ K
  · have h := runningCurvature_reciprocal_sub (f := cut q) (hnz q hq).1 (hnz q hq).2
    have h' : cut q / (l q + (v : ℂ) * e q) - cut q / l q =
        -(v : ℂ) * runningCurvatureErrorSymbol cut l e v q := by
      rw [h]
      simp only [runningCurvatureErrorSymbol, div_eq_mul_inv, mul_inv_rev]
      ring
    exact ((sub_eq_iff_eq_add.mp h').trans (add_comm _ _))
  · have hc : cut q = 0 := Function.notMem_support.mp (fun h => hq (hsupp h))
    simp [hc, runningCurvatureErrorSymbol]

private theorem nonzero_of_curvature_ballJet {L E : ℂ} {v B : ℝ}
    (hv : 0 ≤ v) (hl : 1 / 4 ≤ ‖L‖) (he : ‖E‖ ≤ B) (hB : v * B ≤ (1 / 4 : ℝ) / 2) :
    L ≠ 0 ∧ L + (v : ℂ) * E ≠ 0 := by
  have herr : ‖(v : ℂ) * E‖ ≤ ‖L‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left he hv).trans (hB.trans (by linarith))
  have h := norm_sub_le (L + (v : ℂ) * E) ((v : ℂ) * E)
  rw [add_sub_cancel_right] at h
  exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith)⟩

private theorem jets_of_curvature_subtraction
    {G G₀ V : ℝ × ℝ → ℂ} {v A₀ B₀ A₁ B₁ : ℝ}
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁)
    (hG₀sm : ContDiff ℝ ∞ G₀) (hV : ContDiff ℝ ∞ V)
    (hEq : G = fun q => G₀ q + (-(v : ℂ)) * V q)
    (hj₀ : ∀ q a b, ‖shellMultiPartial G₀ (a, b) q‖ ≤
      A₀ * B₀ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hj₁ : ∀ q a b, ‖shellMultiPartial V (a, b) q‖ ≤
      A₁ * B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :
    ContDiff ℝ ∞ G ∧
      (∀ q a b, ‖shellMultiPartial G (a, b) q‖ ≤
        (A₀ + A₁) * max B₀ B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ q a b, ‖shellMultiPartial (fun x => G x - G₀ x) (a, b) q‖ ≤
        v * (A₀ + A₁) * max B₀ B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
  have hscale : ‖-(v : ℂ)‖ = v := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  refine ⟨by rw [hEq]; exact hG₀sm.add (contDiff_const.mul hV), ?_, ?_⟩
  · intro q a b
    rw [hEq, shellMultiPartial_add_const_mul hG₀sm hV]
    calc
      _ ≤ ‖shellMultiPartial G₀ (a, b) q‖ + ‖-(v : ℂ) * shellMultiPartial V (a, b) q‖ := norm_add_le _ _
      _ ≤ A₀ * (max B₀ B₁) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
          A₁ * (max B₀ B₁) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
        rw [norm_mul, hscale]
        apply add_le_add
        · exact (hj₀ q a b).trans (by gcongr; exact le_max_left _ _)
        · refine (mul_le_of_le_one_left (norm_nonneg _) hv₁).trans ((hj₁ q a b).trans ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₁.le (le_max_right _ _) _) hA₁.le)
            (sq_nonneg _)
      _ = _ := by ring
  · intro q a b
    have hsub : (fun x => G x - G₀ x) = fun x => -(v : ℂ) * V x := by rw [hEq]; ext x; ring
    rw [hsub, shellMultiPartial_const_mul hV, norm_mul, hscale]
    refine (mul_le_mul_of_nonneg_left (hj₁ q a b) hv).trans ?_
    calc
      _ = (v * A₁) * B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by ring
      _ ≤ v * (A₀ + A₁) * max B₀ B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hv)
            (pow_le_pow_left₀ hB₁.le (le_max_right _ _) _) (by positivity) (by positivity))
          (sq_nonneg _)

/-- For a family of adapted charts with common rescaled Taylor jets, the
absorbed shell has uniform Gevrey bounds at sufficiently small relative
curvature. Its difference from the absorbed linear shell factors as the
relative curvature times a smooth symbol with the same kind of bound.
All constants precede the chart, history and shell index
(the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgSmallOuterShell_uniformJets
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M I E Q : ℝ} (hM : 0 < M) (hI : 0 < I) (hE : 0 < E) (hQ : 0 < Q)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hjet : ∀ i j w q, ‖q‖ ≤ 2 * max I 1 → ∀ n,
      ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder (D i).shell j w) q‖ ≤
        E * Q ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∃ α t A B : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < t ∧ 0 < A ∧ 0 < B ∧
      ∀ i j w (z μ : ℝ), |z| ≤ α → 0 ≤ μ → μ ≤ t →
        ContDiff ℝ ∞ (criticalRescaledRunningShell (D i) j w z μ) ∧
        (∀ q a b, ‖shellMultiPartial (criticalRescaledRunningShell (D i) j w z μ) (a, b) q‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
        (∀ q a b, ‖shellMultiPartial (fun x => criticalRescaledRunningShell (D i) j w z μ x -
            criticalRescaledRunningShell (D i) j w z 0 x) (a, b) q‖ ≤
          μ * A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  let X (i : ι) (q : ℝ × ℝ) : ℂ := (D i).shell.chi ((D i).A q)
  let χC (q : ℝ × ℝ) : ℂ := χ q
  let χdiff (q : ℝ × ℝ) : ℂ := χC q - χC ((2 : ℝ) • q)
  have hχC : IsGevreyTwo χC := isGevreyTwo_ofReal hχ
  have hχdiff : IsGevreyTwo χdiff := isGevreyTwo_sub hχC
    (isGevreyTwo_comp_continuousLinearMap χC hχC
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  obtain ⟨C, P, hC, hP, hxs, hxj⟩ :=
    uniformGevreyTwo_comp_linearMap χC hχC (fun i => (D i).A.toContinuousLinearMap) M hM.le hmap
  obtain ⟨F, H, hF, hH, hfs, hfj⟩ :=
    uniformGevreyTwo_comp_linearMap χdiff hχdiff (fun i => (D i).A.toContinuousLinearMap)
      M hM.le hmap
  obtain ⟨δ, A₀, B₀, hδ, hδq, hA₀, hB₀, href⟩ :=
    coefficientRgReferenceAbsorbedShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  let α := min δ (1 / (2 * C))
  let t := min 1 ((1 / 8) / E)
  have hα : 0 < α := lt_min hδ (by positivity)
  have ht : 0 < t := lt_min one_pos (by positivity)
  let L := (R + 1) * (2 * M) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let S := max (2 * (P + 1)) (max Q H)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let J := {p : ι × ℕ × Fin 2 × ℝ × ℝ // |p.2.2.2.1| ≤ α ∧ 0 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ t}
  let cut (p : J) (q : ℝ × ℝ) : ℂ := (1 + (p.val.2.2.2.1 : ℂ)) *
    (adaptedRescaledShellCutoff (D p.val.1) p.val.2.1 q : ℂ)
  let l (p : J) (q : ℝ × ℝ) : ℂ :=
    (1 + (p.val.2.2.2.1 : ℂ) * X p.val.1 q) * linearDispersion (D p.val.1).shell p.val.2.2.1 q
  let e (p : J) := normalizedRescaledDispersionRemainder (D p.val.1).shell p.val.2.1 p.val.2.2.1
  let μ (p : J) := p.val.2.2.2.2
  let K (p : J) := criticalRescaledAnnulus (D p.val.1)
  have hsupp (p : J) : Function.support (cut p) ⊆ K p := by
    intro q hq
    apply adaptedRescaledShellCutoff_window (D p.val.1) p.val.2.1 q
    intro hzero
    exact hq (by simp [cut, hzero])
  have hcutEq (p : J) : cut p = fun q => (1 + (p.val.2.2.2.1 : ℂ)) * χdiff ((D p.val.1).A q) := by
    funext q
    simp [cut, χdiff, χC, adaptedRescaledShellCutoff, hprofile]
  have hcutSm (p : J) : ContDiff ℝ ∞ (cut p) := by rw [hcutEq]; exact contDiff_const.mul (hfs _)
  have hcutJ (p : J) : ∀ q a b, ‖shellMultiPartial (cut p) (a, b) q‖ ≤
      (2 * F) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    intro q a b
    have hnorm : ‖1 + (p.val.2.2.2.1 : ℂ)‖ ≤ 2 := by
      have hb := p.property.1.trans ((min_le_left _ _).trans hδq)
      exact (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hs : ContDiff ℝ ∞ (fun q => χdiff ((D p.val.1).A q)) := hfs p.val.1
    rw [hcutEq, shellMultiPartial_const_mul hs, norm_mul]
    have hj := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ (hfs p.val.1).contDiffOn
      q (Set.mem_univ q) a b).trans (hfj p.val.1 (a + b) q)
    calc
      _ ≤ 2 * (F * H ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
        mul_le_mul hnorm hj (norm_nonneg _) (by norm_num)
      _ ≤ (2 * F) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hH.le ((le_max_right Q H).trans (le_max_right _ _)) _) (by positivity))
          (sq_nonneg _)
  have hxEq (i : ι) : X i = fun q => χC ((D i).A q) := by
    funext q
    simp [X, χC, hprofile]
  have hxs' (i : ι) : ContDiff ℝ ∞ (X i) := hxEq i ▸ hxs i
  have hlSm (p : J) : ContDiff ℝ ∞ (l p) :=
    (contDiff_const.add (contDiff_const.mul (hxs' _))).mul ((D _).shell.differential _).contDiff
  have heSm (p : J) : ContDiff ℝ ∞ (e p) := normalizedRescaledDispersionRemainder_contDiff _ _ _
  have hden (p : J) (q : ℝ × ℝ) (hq : q ∈ K p) :
      (1 / 4 : ℝ) ≤ ‖l p q‖ ∧
      (∀ a b, ‖shellMultiPartial (l p) (a, b) q‖ ≤
        ((1 + C) * L) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ a b, ‖shellMultiPartial (e p) (a, b) q‖ ≤
        E * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
    let i := p.val.1
    let z := p.val.2.2.2.1
    let d := (D i).shell.differential p.val.2.2.1
    let u (q : ℝ × ℝ) := 1 + (z : ℂ) * X i q
    have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_const.mul (hxs' i))
    have hz : ‖(z : ℂ)‖ ≤ α := by simpa [z, Real.norm_eq_abs] using p.property.1
    have hz₁ : ‖(z : ℂ)‖ ≤ 1 := hz.trans ((min_le_left _ _).trans (hδq.trans (by norm_num)))
    have hxj' := ballJets_of_frechet (R := R) (hxs' i) (fun x _ n => by rw [hxEq]; exact hxj i n x)
    have hqR : ‖q‖ ≤ R := (criticalRescaledAnnulus_norm_le (D i) hq).trans
      (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    refine ⟨?_, ?_, adaptedRemainderBallJets_mono
      (ballJets_of_frechet (heSm p) (hjet i _ _)) le_rfl hQ.le
      ((le_max_left Q H).trans (le_max_right _ _)) q hqR⟩
    · have hx : ‖X i q‖ ≤ C := by simpa [hxEq i] using hxj i 0 q
      have hzc : ‖(z : ℂ) * X i q‖ ≤ 1 / 2 := by
        rw [norm_mul]
        refine (mul_le_mul hz hx (norm_nonneg _) hα.le).trans ?_
        have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (min_le_right δ (1 / (2 * C)))
        dsimp [α]; linarith
      have hlo : 1 / 2 ≤ ‖u q‖ := (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖(z : ℂ) * X i q‖).trans norm_one_add_ge
      have hlin : 1 / 2 ≤ ‖d q‖ := by
        change 1 / 2 ≤ ‖linearDispersion (D i).shell p.val.2.2.1 q‖
        rw [adaptedLinearDispersion_norm]
        exact hq.1
      change 1 / 4 ≤ ‖u q * d q‖
      rw [norm_mul]
      exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) * (1 / 2)).le.trans
        (mul_le_mul hlo hlin (by norm_num) (norm_nonneg _))
    · have hd : ‖d‖ ≤ 2 * M := by
        apply d.opNorm_le_bound (by positivity)
        intro x
        change ‖linearDispersion (D i).shell p.val.2.2.1 x‖ ≤ _
        rw [adaptedLinearDispersion_norm]
        calc
          _ ≤ Real.sqrt 2 * ‖(D i).A x‖ := momentumNorm_le_sqrt_two_mul_productNorm _
          _ ≤ 2 * (M * ‖x‖) := mul_le_mul ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
            (((D i).A.toContinuousLinearMap.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hmap i) (norm_nonneg _))) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have hdj : AdaptedRemainderBallJets d L 1 R :=
        adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets d hR.le)
          (by dsimp [L]; gcongr) zero_le_one le_rfl
      have huj : AdaptedRemainderBallJets u (1 + C) P R := by
        intro x hx a b
        rw [show u = fun x => (1 : ℂ) + (z : ℂ) * X i x from rfl,
          shellMultiPartial_add_const_mul contDiff_const (hxs' i)]
        have hj := hxj' x hx a b
        by_cases hab : a + b = 0
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hj ⊢
          exact (norm_add_le _ _).trans (by rw [norm_one, norm_mul]; nlinarith [norm_nonneg (X i x)])
        · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) x, zero_add, norm_mul]
          exact ((mul_le_of_le_one_left (norm_nonneg _) hz₁).trans hj).trans (by gcongr; linarith)
      exact adaptedRemainderBallJets_mono (adaptedRemainderBallJets_mul hu d.contDiff
        (by positivity) hP hL one_pos huj hdj) le_rfl (by positivity) (le_max_left _ _) q hqR
  have hμ₁ (p : J) : μ p ≤ 1 := p.property.2.2.trans (min_le_left _ _)
  have hμE (p : J) : μ p * E ≤ (1 / 4 : ℝ) / 2 := by
    have htE : t ≤ ((1 / 8 : ℝ) / E) := min_le_right _ _
    convert (le_div_iff₀ hE).mp (p.property.2.2.trans htE) using 1
    norm_num [μ]
  obtain ⟨A₁, B₁, hA₁, hB₁, hcurv⟩ :=
    runningCurvatureErrorSymbol_uniform_jets_family_of_closed_support K
      (fun p => criticalRescaledAnnulus_isClosed (D p.val.1)) cut l e μ
      (1 / 4) ((1 + C) * L) E (2 * F) S (by norm_num) (by positivity) hE (by positivity) hS
      hcutSm hlSm heSm hsupp hcutJ hden (fun p => p.property.2.1) hμ₁ hμE
  refine ⟨α, t, A₀ + A₁, max B₀ B₁, hα, (min_le_left _ _).trans hδq, ht,
    add_pos hA₀ hA₁, hB₀.trans_le (le_max_left _ _), ?_⟩
  intro i j w z v hz hv hvt
  let p : J := ⟨(i, j, w, z, v), hz, hv, hvt⟩
  let V := runningCurvatureErrorSymbol (cut p) (l p) (e p) v
  let G₀ := criticalRescaledRunningShell (D i) j w z 0
  let G := criticalRescaledRunningShell (D i) j w z v
  have hden₀ (q : ℝ × ℝ) (hq : q ∈ K p) : l p q ≠ 0 ∧ l p q + (v : ℂ) * e p q ≠ 0 := by
    have hlo := (hden p q hq).1
    have he := (hden p q hq).2.2 0 0
    simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he
    exact nonzero_of_curvature_ballJet hv hlo he (hμE p)
  have hV := runningCurvatureErrorSymbol_contDiff_of_closed_support
    (criticalRescaledAnnulus_isClosed (D i)) (hcutSm p) (hlSm p) (heSm p) v (hsupp p) hden₀
  have hEq : G = fun q => G₀ q + (-(v : ℂ)) * V q := by
    funext q
    have hfull : G q = cut p q / (l p q + (v : ℂ) * e p q) := by
      simp only [G, criticalRescaledRunningShell, div_eq_mul_inv, cut, p, l, X, e,
        criticalRescaledRunningDenominator, mul_assoc]
    have hlinear : G₀ q = cut p q / l p q := by
      simp only [G₀, criticalRescaledRunningShell, div_eq_mul_inv, cut, p, l, X,
        criticalRescaledRunningDenominator, Complex.ofReal_zero, zero_mul, add_zero, mul_assoc]
    rw [hfull, hlinear]
    exact curvature_subtraction (hsupp p) hden₀ q
  obtain ⟨hG₀, hjG₀⟩ := href i j w z 1 (hz.trans (min_le_left _ _))
  have hrefEq : shellRescaledMultiplier
      (jetWickAdaptedRunningMultiplier (D i) j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff (D i) j q : ℂ)) 1 (1 + (z : ℂ)) true)
      (infraredScale (D i).shell j) = G₀ := by
    funext q
    exact jetWickAdaptedRunningMultiplier_rescaled (D i) j w z 1 true q
  have hG₀sm : ContDiff ℝ ∞ G₀ := hrefEq ▸ shellRescaledMultiplier_contDiff hG₀ _
  have hj₀ : ∀ q a b, ‖shellMultiPartial G₀ (a, b) q‖ ≤
      A₀ * B₀ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := hrefEq ▸ hjG₀
  have hj₁ (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial V (a, b) q‖ ≤ A₁ * B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
    hcurv p q a b
  exact jets_of_curvature_subtraction hv (hμ₁ p) hA₀ hB₀ hA₁ hB₁ hG₀sm hV hEq hj₀ hj₁

end TiltedIsing.Impl.RG
