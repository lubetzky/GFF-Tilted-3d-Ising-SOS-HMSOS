-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.PeriodicConfiguration
import Mathlib.Tactic

/-!
# Constancy of the integrated configuration on spin components

On a square, either no bond is marked or every disagreement bond is marked.
This proves constancy between equal-spin corners, including edge neighbors.
-/

public section

namespace TiltedIsing.Impl

/-- Equal-spin corners of a square have equal integrated values. -/
theorem coverConfiguration_square_eq (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j)
    {v w : ℤ × ℤ × ℤ} (hv : SquareVertex c i j v) (hw : SquareVertex c i j w)
    (hs : σ v = σ w) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ v = coverConfiguration n Θ₁ Θ₂ σ b c₀ w := by
  let τ := coverConfiguration n Θ₁ Θ₂ σ b c₀
  let inSquare := fun a : (ℤ × ℤ × ℤ) × Fin 3 ↦
    a = (c, i) ∨ a = (c, j) ∨ a = (c + unitVec j, i) ∨ a = (c + unitVec i, j)
  have he : c + unitVec j + unitVec i = c + unitVec i + unitVec j := by abel
  by_cases hex : ∃ a, inSquare a ∧ SamePlaquetteComponent n Θ₁ Θ₂ σ b a
  · obtain ⟨a, ha, hba⟩ := hex
    have hm : ∀ a', inSquare a' →
        (τ a'.1 ≠ τ (a'.1 + unitVec a'.2) ↔ σ a'.1 ≠ σ (a'.1 + unitVec a'.2)) := by
      intro a' ha'
      rw [coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀]
      constructor
      · exact samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb
      · intro hd
        exact hba.trans (square_disagreements_component n Θ₁ Θ₂ σ c i j hij
          (samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb hba) hd ha ha')
    let δ := fun x ↦ τ x ^^ σ x
    have xor_eq : ∀ x y, (τ x ≠ τ y ↔ σ x ≠ σ y) → δ x = δ y := by
      intro x y h
      dsimp [δ]
      cases h₁ : τ x <;> cases h₂ : τ y <;> cases h₃ : σ x <;>
        cases h₄ : σ y <;> simp_all
    have h₁ := xor_eq c (c + unitVec i) (hm (c, i) (Or.inl rfl))
    have h₂ := xor_eq c (c + unitVec j) (hm (c, j) (Or.inr (Or.inl rfl)))
    have h₃ := xor_eq (c + unitVec i) (c + unitVec i + unitVec j)
      (hm (c + unitVec i, j) (Or.inr (Or.inr (Or.inr rfl))))
    have corners : ∀ x, SquareVertex c i j x → δ c = δ x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact h₁
      · exact h₂
      · exact h₁.trans h₃
    have hvw := (corners v hv).symm.trans (corners w hw)
    dsimp [δ] at hvw
    rw [hs] at hvw
    exact Bool.xor_left_inj.mp hvw
  · have hm : ∀ a, inSquare a → τ a.1 = τ (a.1 + unitVec a.2) := by
      intro a ha
      by_contra hd
      exact hex ⟨a, ha, (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀ a).mp hd⟩
    have h₁ := hm (c, i) (Or.inl rfl)
    have h₂ := hm (c, j) (Or.inr (Or.inl rfl))
    have h₃ := hm (c + unitVec i, j) (Or.inr (Or.inr (Or.inr rfl)))
    have corners : ∀ x, SquareVertex c i j x → τ c = τ x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact h₁
      · exact h₂
      · exact h₁.trans h₃
    exact (corners v hv).symm.trans (corners w hw)

/-- Every face or edge neighbor pair lies among the corners of an elementary square. -/
theorem starAdj_square {v w : ℤ × ℤ × ℤ} (h : StarAdj v w) :
    ∃ c i j, i ≠ j ∧ SquareVertex c i j v ∧ SquareVertex c i j w := by
  obtain ⟨hne, hd⟩ := h
  have hx : -1 ≤ w.1 - v.1 ∧ w.1 - v.1 ≤ 1 := by
    have := sq_nonneg (v.2.1 - w.2.1)
    have := sq_nonneg (v.2.2 - w.2.2)
    constructor <;> nlinarith
  have hy : -1 ≤ w.2.1 - v.2.1 ∧ w.2.1 - v.2.1 ≤ 1 := by
    have := sq_nonneg (v.1 - w.1)
    have := sq_nonneg (v.2.2 - w.2.2)
    constructor <;> nlinarith
  have hz : -1 ≤ w.2.2 - v.2.2 ∧ w.2.2 - v.2.2 ≤ 1 := by
    have := sq_nonneg (v.1 - w.1)
    have := sq_nonneg (v.2.1 - w.2.1)
    constructor <;> nlinarith
  have hzero : v.1 = w.1 ∨ v.2.1 = w.2.1 ∨ v.2.2 = w.2.2 := by
    by_contra h
    push Not at h
    have hx' : 1 ≤ (v.1 - w.1) ^ 2 := by
      have : v.1 - w.1 ≠ 0 := sub_ne_zero.mpr h.1
      exact sq_pos_of_ne_zero this
    have hy' : 1 ≤ (v.2.1 - w.2.1) ^ 2 := by
      have : v.2.1 - w.2.1 ≠ 0 := sub_ne_zero.mpr h.2.1
      exact sq_pos_of_ne_zero this
    have hz' : 1 ≤ (v.2.2 - w.2.2) ^ 2 := by
      have : v.2.2 - w.2.2 ≠ 0 := sub_ne_zero.mpr h.2.2
      exact sq_pos_of_ne_zero this
    omega
  rcases hzero with hx₀ | hy₀ | hz₀
  · refine ⟨(v.1, min v.2.1 w.2.1, min v.2.2 w.2.2), 1, 2, by decide, ?_, ?_⟩ <;>
      simp [SquareVertex, unitVec, Prod.ext_iff, Prod.mk_add_mk] <;> omega
  · refine ⟨(min v.1 w.1, v.2.1, min v.2.2 w.2.2), 0, 2, by decide, ?_, ?_⟩ <;>
      simp [SquareVertex, unitVec, Prod.ext_iff, Prod.mk_add_mk] <;> omega
  · refine ⟨(min v.1 w.1, min v.2.1 w.2.1, v.2.2), 0, 1, by decide, ?_, ?_⟩ <;>
      simp [SquareVertex, unitVec, Prod.ext_iff, Prod.mk_add_mk] <;> omega

/-- The integrated configuration is constant on every spin component. -/
theorem coverConfiguration_component_eq (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ : ℤ × ℤ × ℤ) {c d : ℤ × ℤ × ℤ} (h : SameSpinComponent n Θ₁ Θ₂ σ c d) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ c = coverConfiguration n Θ₁ Θ₂ σ b c₀ d := by
  induction h with
  | refl => rfl
  | @tail u v _ h ih =>
    apply ih.trans
    rcases h.2 with ha | hp
    · obtain ⟨a, i, j, hij, hu, hv⟩ := starAdj_square ha
      exact coverConfiguration_square_eq n Θ₁ Θ₂ σ b hb c₀ a i j hij hu hv h.1
    · have hp' : InPeriodLattice n Θ₁ Θ₂ (v - u) := hp
      have he := coverConfiguration_period n Θ₁ Θ₂ M σ hσ b hb c₀ (v - u) hp' u
      simpa only [add_sub_cancel] using he.symm

end TiltedIsing.Impl
