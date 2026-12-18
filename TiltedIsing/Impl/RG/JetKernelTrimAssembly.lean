-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelAntisymmetrize
public import TiltedIsing.Impl.RG.JetKernelReduction
import Mathlib.Tactic

/-!
# Algebraic assembly of jet trimming

The unchanged irrelevant
sectors are separated from the sampled Taylor coefficients. This
selection alone is not the trimming operator: the remainders must be
added to it. Relative coefficient formulas below restore the full
translation character and all unpinned positions before exterior projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The sectors already irrelevant by derivative order. -/
@[expose] def jetIrrelevantWord {n : ℕ} (a : Fin n → JetLeg) : Prop :=
  ¬ jetCrossQuadratic a ∧ (n = 2 → 2 ≤ jetWordOrder a) ∧
    (n = 4 → 1 ≤ jetWordOrder a)

/-- The unchanged-sector selection is permutation invariant. -/
theorem jetIrrelevantWord_comp {n : ℕ} (a : Fin n → JetLeg)
    (π : Equiv.Perm (Fin n)) :
    jetIrrelevantWord (a ∘ π) ↔ jetIrrelevantWord a := by
  simp only [jetIrrelevantWord, jetCrossQuadratic_comp, jetWordOrder_comp]

/-- Retain the sectors on which trimming is the identity. This
selection is only one summand of R, not a substitute for the remainders. -/
@[expose] noncomputable def JetKernel.retainIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : JetKernel p where
  value n a x := if jetIrrelevantWord a then K.value n a x else 0
  antisymmetric n a x π := by
    simp only [jetIrrelevantWord_comp]
    split_ifs <;> simp [K.antisymmetric]
  support n a h x := by
    split_ifs <;> simp [K.support n a h x]
  translate n a x z := by
    split_ifs <;> simp [K.translate]

/-- Every retained sector has the exact irrelevant support. -/
theorem JetKernel.retainIrrelevant_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : K.retainIrrelevant.IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    have hh : ¬ jetIrrelevantWord a := fun h => h.1 ((jetCrossQuadratic_two a).mpr ha)
    simp [retainIrrelevant, hh]
  · intro a ha x
    have hh : ¬ jetIrrelevantWord a := fun h => by have := h.2.1 rfl; omega
    simp [retainIrrelevant, hh]
  · intro a ha x
    have hh : ¬ jetIrrelevantWord a := fun h => by have := h.2.2 rfl; omega
    simp [retainIrrelevant, hh]

/-- The retained part is the original kernel on the irrelevant space. -/
theorem JetKernel.IsIrrelevant.retainIrrelevant_eq {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) : K.retainIrrelevant = K := by
  cases K with
  | mk value antisymmetric support translate =>
    unfold retainIrrelevant
    congr 1
    funext n a x
    change (if jetIrrelevantWord a then value n a x else 0) = value n a x
    split_ifs with h
    · rfl
    · apply Eq.symm
      by_cases hc : jetCrossQuadratic a
      · obtain ⟨rfl, hc⟩ := hc
        exact hK.1 a ((jetCrossQuadratic_two a).mp ⟨rfl, hc⟩) x
      · by_cases hn2 : n = 2
        · subst n
          have hm : jetWordOrder a < 2 := by
            by_contra hge
            exact h ⟨hc, fun _ => by omega, fun hh => by omega⟩
          exact hK.2.1 a hm x
        · by_cases hn4 : n = 4
          · subst n
            have hm : jetWordOrder a < 1 := by
              by_contra hge
              exact h ⟨hc, fun hh => by omega, fun _ => by omega⟩
            exact hK.2.2 a hm x
          · exact False.elim (h ⟨hc, fun he => False.elim (hn2 he),
              fun he => False.elim (hn4 he)⟩)

/-- The unchanged summand costs exactly one in every weighted norm. -/
theorem JetKernel.retainIrrelevant_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) :
    K.retainIrrelevant.normAt κ ρ s ≤ K.normAt κ ρ s := by
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  unfold degreeNorm
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.retainIrrelevant.sectorNorm_eq_at κ s (n + 1) a 0,
    K.sectorNorm_eq_at κ s (n + 1) a 0]
  by_cases h : jetIrrelevantWord a
  · simp only [retainIrrelevant, if_pos h, le_refl]
  · simp only [retainIrrelevant, if_neg h, norm_zero, zero_mul,
      ENNReal.ofReal_zero, tsum_zero, zero_le]

/-- A lattice character is multiplicative in the translation variable. -/
theorem jetLatticeCharacter_add (p : ℝ × ℝ) (x z : ℤ × ℤ) :
    renormalizedLatticeCharacter p (x + z) =
      renormalizedLatticeCharacter p x * renormalizedLatticeCharacter p z := by
  simp only [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement,
    Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, Complex.ofReal_add,
    Complex.exp_add]
  ring

/-- Restore all unpinned positions and the Fermi character from a
relative coefficient formula. The zero-degree coefficient is absent. -/
@[expose] noncomputable def jetRestoreRelative (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) :
    JetCoefficients
  | 0, _, _ => 0
  | n + 1, a, x =>
    if 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1) then
      f n a ⟨fun i => x i - x 0, by ext <;> simp⟩ *
        renormalizedLatticeCharacter (jetWordMomentum p a) (x 0)
    else 0

/-- Relative formulas restore a genuine covariant jet kernel after
the normalized exterior projection. -/
@[expose] noncomputable def JetKernel.ofRelative (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) :
    JetKernel p := JetKernel.ofOrdered p (jetRestoreRelative p f)
  (by
    intro n a h x
    cases n with
    | zero => rfl
    | succ n => simp only [jetRestoreRelative, if_neg h])
  (by
    intro n a x z
    cases n with
    | zero => simp only [jetRestoreRelative, zero_mul]
    | succ n =>
      simp only [jetRestoreRelative, add_sub_add_right_eq_sub]
      split_ifs
      · rw [jetLatticeCharacter_add, mul_assoc]
      · simp only [zero_mul])

/-- Full kernels are equal when their unpinned coefficients are equal. -/
theorem JetKernel.ext_value {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p)
    (h : K.value = L.value) : K = L := by
  cases K
  cases L
  cases h
  rfl

/-- A permutation-invariant support condition on relative formulas
survives restoration of the anchor and exterior projection. -/
theorem JetKernel.ofRelative_support_pred (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (P : {n : ℕ} → (Fin n → JetLeg) → Prop)
    (hperm : ∀ n (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)),
      P (a ∘ π) ↔ P a)
    (hf : ∀ n a z, ¬ P a → f n a z = 0)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (ha : ¬ P a) :
    (JetKernel.ofRelative p f).value n a x = 0 := by
  change jetAntisymmetrize (jetRestoreRelative p f) n a x = 0
  unfold jetAntisymmetrize
  have hh (π : Equiv.Perm (Fin n)) :
      jetRestoreRelative p f n (a ∘ π) (x ∘ π) = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [jetRestoreRelative]
      split_ifs
      · rw [hf n (a ∘ π) _ (fun h => ha ((hperm _ a π).mp h)), zero_mul]
      · rfl
  simp only [hh, mul_zero, Finset.sum_const_zero]

/-- Relative Taylor outputs with irrelevant support assemble into an
irrelevant full kernel. -/
theorem JetKernel.ofRelative_isIrrelevant (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a z, ¬ jetIrrelevantWord a → f n a z = 0) :
    (JetKernel.ofRelative p f).IsIrrelevant := by
  have hz := JetKernel.ofRelative_support_pred p f (fun {_} a => jetIrrelevantWord a)
    (fun _ a π => jetIrrelevantWord_comp a π) hf
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    exact hz 2 a x (fun h => h.1 ((jetCrossQuadratic_two a).mpr ha))
  · intro a ha x
    exact hz 2 a x (fun h => by have := h.2.1 rfl; omega)
  · intro a ha x
    exact hz 4 a x (fun h => by have := h.2.2 rfl; omega)

end TiltedIsing.Impl.RG
