-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Incidence
import Mathlib.Tactic

/-!
# Closed marks and uniqueness of an integrated binary configuration

This module proves the elementary-square condition and uniqueness from a
prescribed disagreement set and one normalization value. It does not
construct the integral of the marks.
-/

public section

namespace TiltedIsing.Impl

/-- A component chain starting at a disagreement bond ends at a disagreement bond. -/
theorem samePlaquetteComponent_disagreement (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (h : SamePlaquetteComponent n Θ₁ Θ₂ σ b b') : σ b'.1 ≠ σ (b'.1 + unitVec b'.2) := by
  induction h with
  | refl => exact hb
  | tail _ h _ => exact h.2.1

/-- Disagreement bonds in one square lie in the same plaquette component. -/
theorem square_disagreements_component (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j)
    {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + unitVec b'.2))
    (hm : b = (c, i) ∨ b = (c, j) ∨ b = (c + unitVec j, i) ∨ b = (c + unitVec i, j))
    (hm' : b' = (c, i) ∨ b' = (c, j) ∨ b' = (c + unitVec j, i) ∨ b' = (c + unitVec i, j)) :
    SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
  by_cases h : b = b'
  · subst b'; exact .refl
  · exact .single ⟨hb, hb', Or.inl ⟨h, c, i, j, hij, hm, hm'⟩⟩

/-- The mark of a fixed component, as a binary cochain on positively oriented bonds. -/
@[expose] noncomputable def componentMark (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b a : (ℤ × ℤ × ℤ) × Fin 3) : Bool :=
  @decide (SamePlaquetteComponent n Θ₁ Θ₂ σ b a) (Classical.propDecidable _)

/-- Each elementary square contains an even number of marked bonds. -/
theorem componentMark_square (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j) :
    ((componentMark n Θ₁ Θ₂ σ b (c, i) ^^ componentMark n Θ₁ Θ₂ σ b (c, j)) ^^
      (componentMark n Θ₁ Θ₂ σ b (c + unitVec j, i) ^^
        componentMark n Θ₁ Θ₂ σ b (c + unitVec i, j))) = false := by
  classical
  let inSquare := fun a : (ℤ × ℤ × ℤ) × Fin 3 ↦
    a = (c, i) ∨ a = (c, j) ∨ a = (c + unitVec j, i) ∨ a = (c + unitVec i, j)
  by_cases hex : ∃ a, inSquare a ∧ SamePlaquetteComponent n Θ₁ Θ₂ σ b a
  · obtain ⟨a, ha, hba⟩ := hex
    have hm : ∀ a', inSquare a' →
        (SamePlaquetteComponent n Θ₁ Θ₂ σ b a' ↔ σ a'.1 ≠ σ (a'.1 + unitVec a'.2)) := by
      intro a' ha'
      constructor
      · exact samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb
      · intro hd
        exact hba.trans (square_disagreements_component n Θ₁ Θ₂ σ c i j hij
          (samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb hba) hd ha ha')
    have h₀ := hm (c, i) (Or.inl rfl)
    have h₁ := hm (c, j) (Or.inr (Or.inl rfl))
    have h₂ := hm (c + unitVec j, i) (Or.inr (Or.inr (Or.inl rfl)))
    have h₃ := hm (c + unitVec i, j) (Or.inr (Or.inr (Or.inr rfl)))
    simp only [componentMark, h₀, h₁, h₂, h₃]
    have he : c + unitVec j + unitVec i = c + unitVec i + unitVec j := by abel
    dsimp
    rw [he]
    cases σ c <;> cases σ (c + unitVec i) <;> cases σ (c + unitVec j) <;>
      cases σ (c + unitVec i + unitVec j) <;> decide
  · have hm : ∀ a, inSquare a → ¬SamePlaquetteComponent n Θ₁ Θ₂ σ b a :=
      fun a ha h ↦ hex ⟨a, ha, h⟩
    have h₀ := hm (c, i) (Or.inl rfl)
    have h₁ := hm (c, j) (Or.inr (Or.inl rfl))
    have h₂ := hm (c + unitVec j, i) (Or.inr (Or.inr (Or.inl rfl)))
    have h₃ := hm (c + unitVec i, j) (Or.inr (Or.inr (Or.inr rfl)))
    simp only [componentMark, h₀, h₁, h₂, h₃, decide_false, Bool.xor_false]

/-- A function constant across each integer successor is constant on the line. -/
theorem integer_line_eq {α : Type*} (f : ℤ → α) (hf : ∀ k, f k = f (k + 1)) (k : ℤ) :
    f 0 = f k := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => exact ih.trans (hf k)
  | pred k ih =>
    have h := (hf (-(k : ℤ) - 1)).symm
    simp only [sub_add_cancel] at h
    exact ih.trans h

/-- A function constant across every face is constant on the whole lattice. -/
theorem lattice_eq_of_face_eq {α : Type*} (f : ℤ × ℤ × ℤ → α)
    (hf : ∀ c i, f c = f (c + unitVec i)) (c d : ℤ × ℤ × ℤ) : f c = f d := by
  have origin : ∀ c : ℤ × ℤ × ℤ, f (0, 0, 0) = f c := by
    intro c
    have hx := integer_line_eq (fun k ↦ f (k, 0, 0))
      (fun k ↦ by simpa [unitVec] using hf (k, 0, 0) 0) c.1
    have hy := integer_line_eq (fun k ↦ f (c.1, k, 0))
      (fun k ↦ by simpa [unitVec] using hf (c.1, k, 0) 1) c.2.1
    have hz := integer_line_eq (fun k ↦ f (c.1, c.2.1, k))
      (fun k ↦ by simpa [unitVec] using hf (c.1, c.2.1, k) 2) c.2.2
    exact hx.trans (hy.trans hz)
  exact (origin c).symm.trans (origin d)

/-- A binary function is determined by its disagreement set and one value. -/
theorem binary_eq_of_same_disagreements (τ τ' : ℤ × ℤ × ℤ → Bool)
    (h : ∀ c i, τ c ≠ τ (c + unitVec i) ↔ τ' c ≠ τ' (c + unitVec i))
    (c₀ : ℤ × ℤ × ℤ) (h₀ : τ c₀ = τ' c₀) : τ = τ' := by
  let δ := fun c ↦ τ c ^^ τ' c
  have hd : ∀ c i, δ c = δ (c + unitVec i) := by
    intro c i
    have hi := h c i
    dsimp [δ]
    cases h₁ : τ c <;> cases h₂ : τ (c + unitVec i) <;>
      cases h₃ : τ' c <;> cases h₄ : τ' (c + unitVec i) <;> simp_all
  funext c
  have hc := lattice_eq_of_face_eq δ hd c c₀
  dsimp [δ] at hc
  rw [h₀, Bool.xor_self] at hc
  cases ht : τ c <;> cases ht' : τ' c <;> simp_all

end TiltedIsing.Impl
