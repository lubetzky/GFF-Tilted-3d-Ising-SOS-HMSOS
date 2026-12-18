-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCoupledTaylor
import Mathlib.Tactic

/-!
# Exterior representatives of ordered tests

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Before estimating a repeated-label
sector, average with exterior signs over the permutations preserving its
labels. This is a finite operation on every degree, including zero.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Permutations of field occurrences that preserve every flavor/color
label. No flavor conservation is imposed on the kernel (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def renormalizedLabelPermutations {n : ℕ} (α : Fin n → Fin 4) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i, α (σ i) = α i}
  one_mem' := by intro i; rfl
  mul_mem' := by
    intro σ τ hσ hτ i
    exact (hσ (τ i)).trans (hτ i)
  inv_mem' := by
    intro σ hσ i
    simpa using (hσ (σ.symm i)).symm

/-- Normalized exterior projection on the equal-label occurrence orbit.
The denominator is nonzero since the identity belongs to this group. -/
@[expose] noncomputable def renormalizedExteriorTest {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n) : RenormalizedTest n :=
  fun x => (Fintype.card (renormalizedLabelPermutations α) : ℂ)⁻¹ *
    ∑ σ : renormalizedLabelPermutations α,
      (Equiv.Perm.sign σ.val : ℤ) • F (x ∘ σ.val)

/-- A swap of two identical labels belongs to the label stabilizer. -/
theorem renormalizedLabelPermutations_swap {n : ℕ} (α : Fin n → Fin 4)
    (i j : Fin n) (hα : α i = α j) :
    Equiv.swap i j ∈ renormalizedLabelPermutations α := by
  intro l
  by_cases hi : l = i
  · subst l; simpa using hα.symm
  · by_cases hj : l = j
    · subst l; simpa using hα
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Pauli cancellation occurs before any norm or infinite spatial sum.
It holds at every tuple where two equal-label occurrences coincide,
not only at the fully collapsed tuple (§5.4.1 [`sec:infrared-scales`]). -/
theorem renormalizedExteriorTest_eq_zero_of_eq {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (x : RenormalizedPositions n) (i j : Fin n) (hij : i ≠ j)
    (hα : α i = α j) (hx : x i = x j) :
    renormalizedExteriorTest α F x = 0 := by
  let τ : renormalizedLabelPermutations α :=
    ⟨Equiv.swap i j, renormalizedLabelPermutations_swap α i j hα⟩
  have hsum : (∑ σ : renormalizedLabelPermutations α,
      (Equiv.Perm.sign σ.val : ℤ) • F (x ∘ σ.val)) = 0 := by
    apply Finset.sum_involution (fun σ _ => τ * σ)
    · intro σ _
      have he : x ∘ (τ * σ).val = x ∘ σ.val := by
        funext l
        exact Equiv.apply_swap_eq_self hx (σ.val l)
      rw [he]
      simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    · intro σ _ _ he
      have ht : τ = 1 := mul_right_cancel (he.trans (one_mul σ).symm)
      have hs : Equiv.swap i j = 1 := congrArg Subtype.val ht
      exact hij (Equiv.swap_eq_one_iff.mp hs)
    · intro σ _; exact Finset.mem_univ _
    · intro σ _
      apply Subtype.ext
      exact Equiv.swap_mul_involutive i j σ.val
  simp only [renormalizedExteriorTest, hsum, mul_zero]

/-- Repeated-label quartic R on the exterior representative is the full
first-order Taylor difference. Its diagonal term is exactly zero. -/
theorem renormalizedExteriorTest_quartic_remainder
    (α : Fin 4 → Fin 4) (F : RenormalizedTest 4)
    (x : RenormalizedPositions 4) :
    renormalizedTestRemainder 4 α (renormalizedExteriorTest α F) x =
      renormalizedExteriorTest α F x -
        renormalizedExteriorTest α F (renormalizedCollapsed x) := by
  by_cases hα : Function.Injective α
  · simp [renormalizedTestRemainder, renormalizedTestLocalization, hα]
  · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hα
    have hz := renormalizedExteriorTest_eq_zero_of_eq α F
      (renormalizedCollapsed x) i j hij he rfl
    simp [renormalizedTestRemainder, renormalizedTestLocalization, hα, hz]

/-- Every quartic sector has the first spatial-moment gain after exterior
projection, including repeated labels. No scalar raw-test gain is used. -/
theorem renormalizedExteriorTest_quartic_gain
    (α : Fin 4 → Fin 4) (F : RenormalizedTest 4)
    (hF : Differentiable ℝ (renormalizedExteriorTest α F))
    (x : RenormalizedPositions 4) {M : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (renormalizedExteriorTest α F) (renormalizedTaylorPath x t)‖ ≤ M) :
    ‖renormalizedTestRemainder 4 α (renormalizedExteriorTest α F) x‖ ≤
      M * ‖x - renormalizedCollapsed x‖ := by
  rw [renormalizedExteriorTest_quartic_remainder]
  let c := renormalizedCollapsed x
  let d := x - c
  have heq (t : ℝ) : c + t • d = renormalizedTaylorPath x t := by
    funext i; rfl
  have hd (t : ℝ) := renormalizedAffineTest_hasDerivAt
    (renormalizedExteriorTest α F) hF c d t
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ d).trans
      (mul_le_mul_of_nonneg_right (by simpa only [heq] using hb t ⟨ht.1, ht.2.le⟩)
        (norm_nonneg d)))
  simpa [c, d] using h

/-- The projected test is alternating under exchanges of equal labels,
so it is a representative of the exterior coefficient on its whole carrier. -/
theorem renormalizedExteriorTest_swap {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (i j : Fin n) (hij : i ≠ j) (hα : α i = α j)
    (x : RenormalizedPositions n) :
    renormalizedExteriorTest α F (x ∘ Equiv.swap i j) =
      -renormalizedExteriorTest α F x := by
  let τ : renormalizedLabelPermutations α :=
    ⟨Equiv.swap i j, renormalizedLabelPermutations_swap α i j hα⟩
  have he : (∑ σ : renormalizedLabelPermutations α,
      (Equiv.Perm.sign σ.val : ℤ) • F ((x ∘ Equiv.swap i j) ∘ σ.val)) =
      ∑ σ : renormalizedLabelPermutations α,
        -((Equiv.Perm.sign σ.val : ℤ) • F (x ∘ σ.val)) := by
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have hp : x ∘ (τ * σ).val = (x ∘ Equiv.swap i j) ∘ σ.val := rfl
    rw [show (Equiv.mulLeft τ σ).val = (τ * σ).val from rfl, hp]
    simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  simp only [renormalizedExteriorTest, he, Finset.sum_neg_distrib, mul_neg]

/-- Distinct-label sectors have a trivial label stabilizer, so their
canonical exterior representative is unchanged. -/
theorem renormalizedExteriorTest_of_injective {n : ℕ}
    (α : Fin n → Fin 4) (hα : Function.Injective α) (F : RenormalizedTest n) :
    renormalizedExteriorTest α F = F := by
  have hσ (σ : renormalizedLabelPermutations α) : σ = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hα (σ.property i)
  haveI : Subsingleton (renormalizedLabelPermutations α) :=
    ⟨fun σ τ => (hσ σ).trans (hσ τ).symm⟩
  letI : Unique (renormalizedLabelPermutations α) := ⟨⟨1⟩, hσ⟩
  funext x
  simp [renormalizedExteriorTest, Function.comp_def, hσ]

/-- Finite exterior projection preserves smoothness of the actual coupled
spatial test, without an assumption on an evaluated infinite tail. -/
theorem renormalizedExteriorTest_contDiff {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (renormalizedExteriorTest α F) := by
  unfold renormalizedExteriorTest
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  have hp : ContDiff ℝ ∞ (fun x : RenormalizedPositions n => x ∘ σ.val) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin n => ℝ × ℝ) (σ.val i))
  simpa only [zsmul_eq_mul] using (contDiff_const.mul (hF.comp hp) : ContDiff ℝ ∞
    (fun x => (((Equiv.Perm.sign σ.val : ℤ) : ℂ) * F (x ∘ σ.val))))

/-- The absolute projection costs the average of the original orbit
masses, with no factorial loss. This is taken AFTER cancellation. -/
theorem renormalizedExteriorTest_norm_le {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n) (x : RenormalizedPositions n) :
    ‖renormalizedExteriorTest α F x‖ ≤
      (Fintype.card (renormalizedLabelPermutations α) : ℝ)⁻¹ *
        ∑ σ : renormalizedLabelPermutations α, ‖F (x ∘ σ.val)‖ := by
  rw [renormalizedExteriorTest, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.val) with hs | hs <;> simp [hs]

/-- Uniform orbit envelopes are unchanged by exterior projection. -/
theorem renormalizedExteriorTest_bound {n : ℕ}
    (α : Fin n → Fin 4) (F : RenormalizedTest n) (x : RenormalizedPositions n)
    {M : ℝ} (hb : ∀ σ : renormalizedLabelPermutations α, ‖F (x ∘ σ.val)‖ ≤ M) :
    ‖renormalizedExteriorTest α F x‖ ≤ M := by
  have hc : (Fintype.card (renormalizedLabelPermutations α) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (renormalizedExteriorTest_norm_le α F x).trans
  calc
    _ ≤ (Fintype.card (renormalizedLabelPermutations α) : ℝ)⁻¹ *
        ∑ _σ : renormalizedLabelPermutations α, M := by
      gcongr with σ
      exact hb σ
    _ = M := by simp [mul_assoc, hc]

/-- The quartic gain only needs smoothness of the unprojected test;
finite projection supplies the regularity of its exterior representative. -/
theorem renormalizedExteriorTest_quartic_gain_of_contDiff
    (α : Fin 4 → Fin 4) (F : RenormalizedTest 4) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 4) {M : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (renormalizedExteriorTest α F) (renormalizedTaylorPath x t)‖ ≤ M) :
    ‖renormalizedTestRemainder 4 α (renormalizedExteriorTest α F) x‖ ≤
      M * ‖x - renormalizedCollapsed x‖ :=
  renormalizedExteriorTest_quartic_gain α F
    ((renormalizedExteriorTest_contDiff α F hF).differentiable (by simp)) x hb

/-- Projecting a constant-subtracted test is exactly subtraction of the
projected diagonal value. All permutations fix a collapsed tuple. -/
theorem renormalizedExteriorTest_sub_diagonal {k : ℕ}
    (α : Fin (k + 1) → Fin 4) (F : RenormalizedTest (k + 1))
    (x : RenormalizedPositions (k + 1)) :
    renormalizedExteriorTest α (fun y => F y - F (renormalizedCollapsed x)) x =
      renormalizedExteriorTest α F x -
        renormalizedExteriorTest α F (renormalizedCollapsed x) := by
  simp only [renormalizedExteriorTest, smul_sub, Finset.sum_sub_distrib, mul_sub]
  rfl

/-- Quartic gain from the derivative envelope of the ORIGINAL coupled
test on its finite equal-label orbit. The projection adds no combinatorial
or scale factor; its normalization cancels the orbit cardinality. -/
theorem renormalizedExteriorTest_quartic_orbit_gain
    (α : Fin 4 → Fin 4) (F : RenormalizedTest 4) (hF : Differentiable ℝ F)
    (x : RenormalizedPositions 4) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (σ : renormalizedLabelPermutations α) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ‖fderiv ℝ F (renormalizedCollapsed x +
        t • (x ∘ σ.val - renormalizedCollapsed x))‖ ≤ M) :
    ‖renormalizedTestRemainder 4 α (renormalizedExteriorTest α F) x‖ ≤
      M * ‖x - renormalizedCollapsed x‖ := by
  rw [renormalizedExteriorTest_quartic_remainder,
    ← renormalizedExteriorTest_sub_diagonal]
  apply renormalizedExteriorTest_bound
  intro σ
  let c := renormalizedCollapsed x
  let d := x ∘ σ.val - c
  have hd (t : ℝ) := renormalizedAffineTest_hasDerivAt F hF c d t
  have hn : ‖d‖ ≤ ‖x - renormalizedCollapsed x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm (x - renormalizedCollapsed x) (σ.val i)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ d).trans
      (mul_le_mul_of_nonneg_right (hb σ t ⟨ht.1, ht.2.le⟩) (norm_nonneg d)))
  have he : c + (1 : ℝ) • d = x ∘ σ.val := by simp [d]
  have hz : c + (0 : ℝ) • d = c := by simp
  rw [he, hz] at h
  exact h.trans (mul_le_mul_of_nonneg_left hn hM)

/-- A constant external test vanishes in every repeated-label exterior
sector. This includes the zero-momentum test of the former raw-gain
counterexample, on every position tuple rather than only the diagonal. -/
theorem renormalizedExteriorTest_const_of_not_injective {n : ℕ}
    (α : Fin n → Fin 4) (hα : ¬ Function.Injective α) (c : ℂ) :
    renormalizedExteriorTest α (fun _ => c) = 0 := by
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hα
  funext x
  have hz := renormalizedExteriorTest_eq_zero_of_eq α (fun _ => c)
    (fun _ => 0) i j hij he rfl
  simpa only [renormalizedExteriorTest, Pi.zero_apply] using hz

end TiltedIsing.Impl.RG
