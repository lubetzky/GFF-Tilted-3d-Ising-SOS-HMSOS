-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.SameSpinComponent
public import TiltedIsing.Frozen.Defs.PlaquetteAdj
import Mathlib.Tactic

/-!
# Local geometry for the phase tree

Equal-spin corners of an elementary square belong to the same spin component.
-/

public section

namespace TiltedIsing.Impl

/-- Membership among the four corners of an elementary square. -/
@[expose] def SquareVertex (c : ℤ × ℤ × ℤ) (i j : Fin 3)
    (v : ℤ × ℤ × ℤ) : Prop :=
  v = c ∨ v = c + unitVec i ∨ v = c + unitVec j ∨ v = c + unitVec i + unitVec j

/-- Distinct corners of an elementary square share a face or an edge. -/
theorem squareVertex_dist (c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j)
    {v w : ℤ × ℤ × ℤ} (hv : SquareVertex c i j v) (hw : SquareVertex c i j w) :
    (v.1 - w.1) ^ 2 + (v.2.1 - w.2.1) ^ 2 + (v.2.2 - w.2.2) ^ 2 ≤ 2 := by
  rcases hv with rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    simp_all [unitVec, Prod.fst_add, Prod.snd_add]

/-- A face or edge step between equal spins stays in a spin component. -/
theorem sameSpinComponent_of_dist (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {v w : ℤ × ℤ × ℤ} (hσ : σ v = σ w)
    (hd : (v.1 - w.1) ^ 2 + (v.2.1 - w.2.1) ^ 2 + (v.2.2 - w.2.2) ^ 2 ≤ 2) :
    SameSpinComponent n Θ₁ Θ₂ σ v w := by
  by_cases h : v = w
  · subst w
    exact .refl
  · exact .single ⟨hσ, Or.inl ⟨h, hd⟩⟩

/-- Equal-spin corners of an elementary square are in one spin component. -/
theorem sameSpinComponent_square (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j)
    {v w : ℤ × ℤ × ℤ} (hv : SquareVertex c i j v) (hw : SquareVertex c i j w)
    (hσ : σ v = σ w) : SameSpinComponent n Θ₁ Θ₂ σ v w :=
  sameSpinComponent_of_dist n Θ₁ Θ₂ σ hσ (squareVertex_dist c i j hij hv hw)

/-- Both endpoints of any of the four square bonds are corners of that square. -/
theorem squareBond_endpoints (c : ℤ × ℤ × ℤ) (i j : Fin 3)
    {b : (ℤ × ℤ × ℤ) × Fin 3}
    (hb : b = (c, i) ∨ b = (c, j) ∨ b = (c + unitVec j, i) ∨
      b = (c + unitVec i, j)) :
    SquareVertex c i j b.1 ∧ SquareVertex c i j (b.1 + unitVec b.2) := by
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (by
      simp only [add_assoc, add_comm (unitVec j) (unitVec i)])))⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩

/-- An integer interval of same-spin face steps gives a component chain. -/
theorem sameSpinComponent_interval (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (f : ℤ → ℤ × ℤ × ℤ) (a b : ℤ) (hab : a ≤ b) (s : Bool)
    (hs : ∀ k, a ≤ k → k ≤ b → σ (f k) = s)
    (hd : ∀ k, ( (f k).1 - (f (k + 1)).1) ^ 2 +
      ((f k).2.1 - (f (k + 1)).2.1) ^ 2 +
      ((f k).2.2 - (f (k + 1)).2.2) ^ 2 ≤ 2) :
    SameSpinComponent n Θ₁ Θ₂ σ (f a) (f b) := by
  have aux : ∀ m : ℕ, (∀ t : ℕ, t ≤ m → σ (f (a + t)) = s) →
      SameSpinComponent n Θ₁ Θ₂ σ (f a) (f (a + m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact .refl
    | succ m ih =>
      intro hm
      apply (ih (fun t ht ↦ hm t (by omega))).trans
      have he : a + ((m + 1 : ℕ) : ℤ) = (a + m) + 1 := by omega
      rw [he]
      exact sameSpinComponent_of_dist n Θ₁ Θ₂ σ
        ((hm m (by omega)).trans (by simpa only [he] using (hm (m + 1) le_rfl).symm))
        (hd (a + m))
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  rw [← he]
  apply aux
  intro t ht
  exact hs (a + t) (by omega) (by omega)

/-- A box filled with one spin is face connected. -/
theorem sameSpinComponent_box (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (c d : ℤ × ℤ × ℤ) (hc : c ≤ d) (s : Bool)
    (hs : ∀ v, c ≤ v → v ≤ d → σ v = s) : SameSpinComponent n Θ₁ Θ₂ σ c d := by
  have hx := sameSpinComponent_interval n Θ₁ Θ₂ σ (fun k ↦ (k, c.2.1, c.2.2))
    c.1 d.1 hc.1 s
    (fun k hk hk' ↦ hs _ ⟨hk, le_rfl, le_rfl⟩ ⟨hk', hc.2.1, hc.2.2⟩)
    (by intro k; norm_num)
  have hy := sameSpinComponent_interval n Θ₁ Θ₂ σ (fun k ↦ (d.1, k, c.2.2))
    c.2.1 d.2.1 hc.2.1 s
    (fun k hk hk' ↦ hs _ ⟨hc.1, hk, le_rfl⟩ ⟨le_rfl, hk', hc.2.2⟩)
    (by intro k; norm_num)
  have hz := sameSpinComponent_interval n Θ₁ Θ₂ σ (fun k ↦ (d.1, d.2.1, k))
    c.2.2 d.2.2 hc.2.2 s
    (fun k hk hk' ↦ hs _ ⟨hc.1, hc.2.1, hk⟩ ⟨le_rfl, le_rfl, hk'⟩)
    (by intro k; norm_num)
  exact hx.trans (hy.trans hz)

end TiltedIsing.Impl
