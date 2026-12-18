-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Alternating on-site jet monomials

§5.4.1 [`sec:infrared-scales`]. Determinants extend each canonical
ordered coefficient to all occurrence permutations with their exact
exterior sign. No factorial is inserted into the ordered coefficient;
the `1/n!` belongs to the norm and form.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Alternating Kronecker coefficient of a canonical jet word. -/
@[expose] noncomputable def jetWordDelta {n : ℕ}
    (b a : Fin n → JetLeg) : ℂ :=
  Matrix.det (fun i j => if a i = b j then (1 : ℂ) else 0)

/-- The canonical coefficient extends with the exterior sign. -/
theorem jetWordDelta_comp {n : ℕ} (b a : Fin n → JetLeg)
    (π : Equiv.Perm (Fin n)) :
    jetWordDelta b (a ∘ π) = (Equiv.Perm.sign π : ℂ) * jetWordDelta b a := by
  exact Matrix.det_permute π (fun i j => if a i = b j then (1 : ℂ) else 0)

/-- A nonzero exterior coefficient uses exactly the canonical word,
up to occurrence permutation. -/
theorem jetWordDelta_nonzero {n : ℕ} (b a : Fin n → JetLeg)
    (h : jetWordDelta b a ≠ 0) : ∃ π : Equiv.Perm (Fin n), a ∘ π = b := by
  have hs : (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
      ∏ i, (if a (π i) = b i then (1 : ℂ) else 0)) ≠ 0 := by
    intro hz
    exact h ((Matrix.det_apply' _).trans hz)
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  refine ⟨π, ?_⟩
  funext i
  have hp : (∏ j : Fin n, if a (π j) = b j then (1 : ℂ) else 0) ≠ 0 :=
    (mul_ne_zero_iff.mp hπ).2
  have hi := (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  by_contra hn
  change a (π i) ≠ b i at hn
  simp only [if_neg hn, ne_eq, not_true_eq_false] at hi

/-- A word of distinct jet labels has canonical coefficient one. -/
theorem jetWordDelta_self {n : ℕ} (b : Fin n → JetLeg) (hb : Function.Injective b) :
    jetWordDelta b b = 1 := by
  have he : (fun i j => if b i = b j then (1 : ℂ) else 0) =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [Matrix.one_apply, hb.eq_iff]
  rw [jetWordDelta, he, Matrix.det_one]

/-- Balance is invariant under an occurrence permutation. -/
theorem jetBalanced_comp {n : ℕ} (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    InfraredBalancedLabels (fun i => ((a ∘ π) i).1) ↔
      InfraredBalancedLabels (fun i => (a i).1) := by
  have hc (r : ℕ) :
      (Finset.univ.filter fun i => ((a (π i)).1).val % 2 = r).card =
      (Finset.univ.filter fun i => ((a i).1).val % 2 = r).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp π (fun i => if ((a i).1).val % 2 = r then 1 else 0)
  simp only [InfraredBalancedLabels, Function.comp_apply, hc]

/-- The total character is independent of occurrence order. -/
theorem jetWordMomentum_comp (p : Fin 2 → ℝ × ℝ) {n : ℕ}
    (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    jetWordMomentum p (a ∘ π) = jetWordMomentum p a := by
  exact Equiv.sum_comp π (fun i =>
    infraredSignedMomentum (a i).1 (p (infraredLabelFlavor (a i).1)))

/-- The on-site support condition is permutation invariant. -/
theorem jetDiagonal_comp {n : ℕ} (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    (∀ i j, (x ∘ π) i = (x ∘ π) j) ↔ ∀ i j, x i = x j := by
  constructor
  · intro h i j
    simpa only [Function.comp_apply, π.apply_symm_apply] using h (π.symm i) (π.symm j)
  · intro h i j
    exact h _ _

/-- Translation preserves the on-site diagonal exactly. -/
theorem jetDiagonal_translate {n : ℕ} (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    (∀ i j, x i + z = x j + z) ↔ ∀ i j, x i = x j := by
  simp only [add_left_inj]

/-- An on-site balanced monomial with trivial Fermi character, extended
alternatingly from a canonical jet word. -/
@[expose] noncomputable def JetKernel.onsite
    (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) : JetKernel p where
  value n a x := if hn : n = d then
    if ∀ i j, x i = x j then
      c * jetWordDelta b (a ∘ Fin.cast hn.symm) else 0 else 0
  antisymmetric n a x π := by
    by_cases hn : n = d
    · subst n
      simp only [dif_pos rfl, dite_true, Fin.cast_refl, Function.comp_id, jetDiagonal_comp,
        jetWordDelta_comp]
      split_ifs <;> ring
    · simp only [dif_neg hn, mul_zero]
  support n a hs x := by
    by_cases hn : n = d
    · subst n
      simp only [dif_pos rfl, dite_true, Fin.cast_refl, Function.comp_id]
      split_ifs with hx
      · by_cases hv : jetWordDelta b a = 0
        · rw [hv, mul_zero]
        · obtain ⟨π, hπ⟩ := jetWordDelta_nonzero b a hv
          have ha := (jetBalanced_comp a π).mp (by simpa only [hπ] using hb)
          exact False.elim (hs ⟨hd, he, ha⟩)
      · rfl
    · simp only [dif_neg hn]
  translate n a x z := by
    by_cases hn : n = d
    · subst n
      simp only [dif_pos rfl, dite_true, Fin.cast_refl, Function.comp_id, jetDiagonal_translate]
      split_ifs with hx
      · by_cases hv : jetWordDelta b a = 0
        · simp only [hv, mul_zero, zero_mul]
        · obtain ⟨π, hπ⟩ := jetWordDelta_nonzero b a hv
          have ha : jetWordMomentum p a = 0 := by
            rw [← jetWordMomentum_comp p a π, hπ, hm]
          simp only [ha, renormalizedLatticeCharacter, sourceMomentumDot,
            Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add, Complex.ofReal_zero,
            mul_zero, Complex.exp_zero, mul_one]
      · simp only [zero_mul]
    · simp only [dif_neg hn, zero_mul]

/-- Evaluation in its own degree has the literal canonical coefficient. -/
theorem JetKernel.onsite_value (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (a : Fin d → JetLeg) (x : Fin d → ℤ × ℤ) :
    (JetKernel.onsite p d hd he b hb hm c).value d a x =
      if ∀ i j, x i = x j then c * jetWordDelta b a else 0 := by
  simp only [onsite, dif_pos rfl, dite_true, Fin.cast_refl, Function.comp_id]

end TiltedIsing.Impl.RG
