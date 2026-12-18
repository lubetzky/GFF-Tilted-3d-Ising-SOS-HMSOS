-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceMulti
public import TiltedIsing.Impl.RG.InfraredCovarianceJetInverse
import Mathlib.Tactic

/-! # Local derivative calculus for the infrared reciprocal

Coordinate jets below are derivatives of actual functions. All identities
are local on an open set, so they apply to a reciprocal on the annulus
without requiring the dispersion to be nonzero elsewhere (the proof of Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open scoped ContDiff Topology
open Filter
namespace TiltedIsing.Impl.RG

/-- Repeated differentiation in a fixed real momentum direction. -/
@[expose] noncomputable def infraredDirectionalJet (v : ℝ × ℝ) :
    ℕ → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | 0, f => f
  | n + 1, f => fun x => fderiv ℝ (infraredDirectionalJet v n f) x v

/-- A directional derivative preserves local smoothness. -/
theorem infraredDirectionalJet_contDiffAt (v : ℝ × ℝ) (n : ℕ)
    {f : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (infraredDirectionalJet v n f) x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp x
      (ih.fderiv_right (by simp))

/-- Directional jets depend only on the germ of a function. -/
theorem infraredDirectionalJet_congr (v : ℝ × ℝ) (n : ℕ)
    {f g : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    infraredDirectionalJet v n f =ᶠ[𝓝 x] infraredDirectionalJet v n g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono (fun y hy => congrArg (fun A => A v) hy)

/-- The binomial product rule for actual directional derivatives on an open set. -/
theorem infraredDirectionalJet_mul (v : ℝ × ℝ) (n : ℕ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ x ∈ U, infraredDirectionalJet v n (fun y => f y * g y) x =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        infraredDirectionalJet v i f x * infraredDirectionalJet v (n - i) g x := by
  induction n with
  | zero => intro x hx; simp [infraredDirectionalJet]
  | succ n ih =>
    intro x hx
    have hf' (i : ℕ) : ContDiffAt ℝ ∞ (infraredDirectionalJet v i f) x :=
      infraredDirectionalJet_contDiffAt v i (hf.contDiffAt (hU.mem_nhds hx))
    have hg' (i : ℕ) : ContDiffAt ℝ ∞ (infraredDirectionalJet v i g) x :=
      infraredDirectionalJet_contDiffAt v i (hg.contDiffAt (hU.mem_nhds hx))
    have heq : infraredDirectionalJet v n (fun y => f y * g y) =ᶠ[𝓝 x]
        (fun y => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
          infraredDirectionalJet v i f y * infraredDirectionalJet v (n - i) g y) :=
      Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => ih y hy)
    have hdiff (i : ℕ) : DifferentiableAt ℝ
        (fun y => (n.choose i : ℂ) * infraredDirectionalJet v i f y *
          infraredDirectionalJet v (n - i) g y) x :=
      ((hf' i).differentiableAt (by simp)).const_mul _ |>.mul
        ((hg' (n - i)).differentiableAt (by simp))
    change fderiv ℝ _ x v = _
    rw [heq.fderiv_eq, fderiv_fun_sum (fun i _ => hdiff i)]
    simp only [ContinuousLinearMap.sum_apply]
    have hterm (i : ℕ) :
        fderiv ℝ (fun y => (n.choose i : ℂ) * infraredDirectionalJet v i f y *
          infraredDirectionalJet v (n - i) g y) x v =
        (n.choose i : ℂ) *
          (infraredDirectionalJet v (i + 1) f x * infraredDirectionalJet v (n - i) g x +
            infraredDirectionalJet v i f x * infraredDirectionalJet v (n - i + 1) g x) := by
      rw [fderiv_fun_mul (((hf' i).differentiableAt (by simp)).const_mul _)
        ((hg' (n - i)).differentiableAt (by simp))]
      rw [fderiv_const_mul ((hf' i).differentiableAt (by simp))]
      simp [infraredDirectionalJet, smul_eq_mul]
      ring
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    simp only [mul_assoc]
    rw [Finset.sum_choose_succ_mul
      (fun i j => infraredDirectionalJet v i f x * infraredDirectionalJet v j g x) n]
    have hshift : ∀ i ∈ Finset.range (n + 1), n + 1 - i = n - i + 1 := by
      intro i hi; have := Finset.mem_range.mp hi; omega
    apply add_comm _ _ |>.trans
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hshift i hi]

/-- Smoothness of directional jets on an open set. -/
theorem infraredDirectionalJet_contDiffOn (v : ℝ × ℝ) (n : ℕ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (infraredDirectionalJet v n f) U := by
  intro x hx
  exact (infraredDirectionalJet_contDiffAt v n
    (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

/-- Jets commute with finite complex linear combinations, locally. -/
theorem infraredDirectionalJet_sum (v : ℝ × ℝ) (n : ℕ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → ℝ × ℝ → ℂ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ∀ x ∈ U, infraredDirectionalJet v n (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * infraredDirectionalJet v n (f i) x := by
  induction n with
  | zero => intro x hx; rfl
  | succ n ih =>
    intro x hx
    have hjet (i) (hi : i ∈ s) := infraredDirectionalJet_contDiffAt v n
      ((hf i hi).contDiffAt (hU.mem_nhds hx))
    have heq : infraredDirectionalJet v n (fun y => ∑ i ∈ s, c i * f i y) =ᶠ[𝓝 x]
        (fun y => ∑ i ∈ s, c i * infraredDirectionalJet v n (f i) y) :=
      Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => ih y hy)
    change fderiv ℝ _ x v = _
    rw [heq.fderiv_eq, fderiv_fun_sum (fun i hi =>
      ((hjet i hi).differentiableAt (by simp)).const_mul _)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fderiv_const_mul ((hjet i hi).differentiableAt (by simp))]
    simp [infraredDirectionalJet, smul_eq_mul]

/-- Identification with the first-coordinate derivative convention. -/
theorem infraredDirectionalJet_eq_partialX (n : ℕ) (f : ℝ × ℝ → ℂ) :
    infraredDirectionalJet (1, 0) n f = shellPartialXIterate n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [infraredDirectionalJet, shellPartialXIterate, ih]
    rfl

/-- Identification with the second-coordinate derivative convention. -/
theorem infraredDirectionalJet_eq_partialY (n : ℕ) (f : ℝ × ℝ → ℂ) :
    infraredDirectionalJet (0, 1) n f = shellPartialYIterate n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [infraredDirectionalJet, shellPartialYIterate, ih]
    rfl

/-- The two-coordinate Leibniz formula for the actual mixed derivatives. -/
theorem shellMultiPartial_mul (a b : ℕ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (x : ℝ × ℝ) (hx : x ∈ U) :
    shellMultiPartial (fun y => f y * g y) (a, b) x =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (a.choose i : ℂ) * (b.choose j : ℂ) *
          shellMultiPartial f (i, j) x * shellMultiPartial g (a - i, b - j) x := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  have hy := infraredDirectionalJet_mul (0, 1) b hU hf hg
  have heq : infraredDirectionalJet (0, 1) b (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => ∑ j ∈ Finset.range (b + 1), (b.choose j : ℂ) *
        (infraredDirectionalJet (0, 1) j f y *
          infraredDirectionalJet (0, 1) (b - j) g y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy'
    simpa only [mul_assoc] using hy y hy'
  rw [(infraredDirectionalJet_congr (1, 0) a heq).eq_of_nhds]
  rw [infraredDirectionalJet_sum (1, 0) a _ _ _ hU
    (fun j _ => (infraredDirectionalJet_contDiffOn _ _ hU hf).mul
      (infraredDirectionalJet_contDiffOn _ _ hU hg)) x hx]
  simp_rw [infraredDirectionalJet_mul (1, 0) a hU
    (infraredDirectionalJet_contDiffOn _ _ hU hf)
    (infraredDirectionalJet_contDiffOn _ _ hU hg) x hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A positive-order derivative of a constant is zero. -/
theorem infraredDirectionalJet_const (v : ℝ × ℝ) (n : ℕ) (c : ℂ) :
    infraredDirectionalJet v n (fun _ => c) = fun _ => if n = 0 then c else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [infraredDirectionalJet, ih]
    funext x
    simp

/-- The mixed derivative of a constant vanishes at positive total order. -/
theorem shellMultiPartial_const (a b : ℕ) (c : ℂ) (hab : 0 < a + b) :
    shellMultiPartial (fun _ => c) (a, b) = fun _ => 0 := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY, infraredDirectionalJet_const]
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by omega
    simp [ha]
  · simp [hb, infraredDirectionalJet_const]

/-- The triangular reciprocal identity holds for derivatives of the actual
reciprocal wherever the denominator is smooth and nonzero. -/
theorem shellMultiPartial_reciprocal_leibniz
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hnz : ∀ x ∈ U, f x ≠ 0)
    (x : ℝ × ℝ) (hx : x ∈ U) (a b : ℕ) (hab : 0 < a + b) :
    f x * shellMultiPartial (fun y => (f y)⁻¹) (a, b) x =
      -(∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        if i + j = 0 then 0 else
          (a.choose i : ℂ) * (b.choose j : ℂ) * shellMultiPartial f (i, j) x *
            shellMultiPartial (fun y => (f y)⁻¹) (a - i, b - j) x) := by
  have hprod : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact mul_inv_cancel₀ (hnz y hy)
  have hjet : shellMultiPartial (fun y => f y * (f y)⁻¹) (a, b) x = 0 := by
    change shellPartialXIterate a (shellPartialYIterate b _) x = 0
    simp only [← infraredDirectionalJet_eq_partialX, ← infraredDirectionalJet_eq_partialY]
    rw [(infraredDirectionalJet_congr (1, 0) a
      (infraredDirectionalJet_congr (0, 1) b hprod)).eq_of_nhds]
    have hconst := congrFun (shellMultiPartial_const a b 1 hab) x
    simpa only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
      ← infraredDirectionalJet_eq_partialY] using hconst
  rw [shellMultiPartial_mul a b hU (g := fun y => (f y)⁻¹) hf
    (show ContDiffOn ℝ ∞ (fun y => (f y)⁻¹) U from hf.inv hnz) x hx] at hjet
  let term := fun i j => (a.choose i : ℂ) * (b.choose j : ℂ) *
    shellMultiPartial f (i, j) x *
      shellMultiPartial (fun y => (f y)⁻¹) (a - i, b - j) x
  have hsplit : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), term i j) =
      term 0 0 + (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        if i + j = 0 then 0 else term i j) := by
    have hterm : ∀ i j, term i j =
        (if i = 0 ∧ j = 0 then term 0 0 else 0) +
          (if i + j = 0 then 0 else term i j) := by
      intro i j
      by_cases h : i + j = 0
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        simp [hi, hj]
      · have h' : ¬ (i = 0 ∧ j = 0) := by omega
        simp [h, h']
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [hterm i j]
    simp only [Finset.sum_add_distrib]
    simp [ite_and]
  have hzero : term 0 0 = f x * shellMultiPartial (fun y => (f y)⁻¹) (a, b) x := by
    simp [term, shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
  change (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), term i j) = 0 at hjet
  rw [hsplit, hzero] at hjet
  exact eq_neg_of_add_eq_zero_left hjet

/-- The reciprocal majorant now applies to actual coordinate derivatives,
with no abstract Leibniz-identity premise. -/
theorem shellMultiPartial_inverse_gevreyTwo
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hnz : ∀ x ∈ U, f x ≠ 0)
    (x : ℝ × ℝ) (hx : x ∈ U) (δ A B : ℝ)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hd : δ ≤ ‖f x‖)
    (hjet : ∀ a b, ‖shellMultiPartial f (a, b) x‖ ≤
      A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :
    ∀ a b, ‖shellMultiPartial (fun y => (f y)⁻¹) (a, b) x‖ ≤
      δ⁻¹ * (4 * B * (1 + δ⁻¹ * A)) ^ (a + b) *
        (Nat.factorial (a + b) : ℝ) ^ 2 := by
  apply infraredJet_inverse_gevreyTwo_of_leibniz
    (fun a b => shellMultiPartial f (a, b) x)
    (fun a b => shellMultiPartial (fun y => (f y)⁻¹) (a, b) x)
    δ A B hδ hA hB
  · simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] using hd
  · exact hjet
  · rfl
  · intro a b hab
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] using
      shellMultiPartial_reciprocal_leibniz hU hf hnz x hx a b hab

end TiltedIsing.Impl.RG
