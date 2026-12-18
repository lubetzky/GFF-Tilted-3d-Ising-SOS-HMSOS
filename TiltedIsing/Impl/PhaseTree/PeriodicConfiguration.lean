-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.CoverConfiguration
public import TiltedIsing.Impl.PhaseTree.Slabs
import Mathlib.Tactic

/-!
# Periodicity of the integrated configuration

Face paths inside the bottom slab fix the additive constant between an
integrated configuration and each of its period translates.
-/

public section

namespace TiltedIsing.Impl

/-- An interval of face steps preserves any function whose increments vanish there. -/
theorem face_interval_eq {α : Type*} (f : ℤ → α) (a b : ℤ) (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → k < b → f k = f (k + 1)) : f a = f b := by
  have aux : ∀ m : ℕ, (∀ k, a ≤ k → k < a + m → f k = f (k + 1)) →
      f a = f (a + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have he : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by omega
      rw [he]
      exact (ih (fun k hk hk' ↦ hm k hk (by omega))).trans
        (hm (a + m) (by omega) (by omega))
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [he] using aux (b - a).toNat (by simpa only [he] using hf)

/-- A function with zero face increments on a box has equal values at its corners. -/
theorem face_box_eq {α : Type*} (τ : ℤ × ℤ × ℤ → α)
    (c d : ℤ × ℤ × ℤ) (hc : c ≤ d)
    (hf : ∀ v i, c ≤ v → v + unitVec i ≤ d → τ v = τ (v + unitVec i)) :
    τ c = τ d := by
  have hx := face_interval_eq (fun k ↦ τ (k, c.2.1, c.2.2)) c.1 d.1 hc.1
    (fun k hk hk' ↦ by
      have h := hf (k, c.2.1, c.2.2) 0 ⟨hk, le_rfl, le_rfl⟩
        (by simpa [unitVec, Prod.le_def] using
          (show k + 1 ≤ d.1 ∧ c.2.1 ≤ d.2.1 ∧ c.2.2 ≤ d.2.2 from
            ⟨by omega, hc.2.1, hc.2.2⟩))
      change τ (k, c.2.1, c.2.2) = τ (k + 1, c.2.1 + 0, c.2.2 + 0) at h
      simpa only [add_zero] using h)
  have hy := face_interval_eq (fun k ↦ τ (d.1, k, c.2.2)) c.2.1 d.2.1 hc.2.1
    (fun k hk hk' ↦ by
      have h := hf (d.1, k, c.2.2) 1 ⟨hc.1, hk, le_rfl⟩
        (by simpa [unitVec, Prod.le_def] using
          (show d.1 ≤ d.1 ∧ k + 1 ≤ d.2.1 ∧ c.2.2 ≤ d.2.2 from
            ⟨le_rfl, by omega, hc.2.2⟩))
      change τ (d.1, k, c.2.2) = τ (d.1 + 0, k + 1, c.2.2 + 0) at h
      simpa only [add_zero] using h)
  have hz := face_interval_eq (fun k ↦ τ (d.1, d.2.1, k)) c.2.2 d.2.2 hc.2.2
    (fun k hk hk' ↦ by
      have h := hf (d.1, d.2.1, k) 2 ⟨hc.1, hc.2.1, hk⟩
        (by simpa [unitVec, Prod.le_def] using
          (show d.1 ≤ d.1 ∧ d.2.1 ≤ d.2.1 ∧ k + 1 ≤ d.2.2 from
            ⟨le_rfl, le_rfl, by omega⟩))
      change τ (d.1, d.2.1, k) = τ (d.1 + 0, d.2.1 + 0, k + 1) at h
      simpa only [add_zero] using h)
  exact hx.trans (hy.trans hz)

/-- Equal-spin face neighbors have equal values in the integrated configuration. -/
theorem coverConfiguration_face_eq (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ c : ℤ × ℤ × ℤ) (i : Fin 3) (hs : σ c = σ (c + unitVec i)) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ c =
      coverConfiguration n Θ₁ Θ₂ σ b c₀ (c + unitVec i) := by
  by_contra h
  exact samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb
    ((coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀ (c, i)).mp h) hs

/-- The integrated configuration is constant throughout the bottom slab on the cover. -/
theorem coverConfiguration_bottom_eq (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ : ℤ × ℤ × ℤ) {c d : ℤ × ℤ × ℤ}
    (hc : InBottomSlab n Θ₁ Θ₂ M c) (hd : InBottomSlab n Θ₁ Θ₂ M d) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ c = coverConfiguration n Θ₁ Θ₂ σ b c₀ d := by
  have box : ∀ v, c ⊓ d ≤ v → InBottomSlab n Θ₁ Θ₂ M v →
      coverConfiguration n Θ₁ Θ₂ σ b c₀ (c ⊓ d) = coverConfiguration n Θ₁ Θ₂ σ b c₀ v := by
    intro v hle hv
    apply face_box_eq _ _ _ hle
    intro w i _ hw
    have hwi : w ≤ w + unitVec i := by
      fin_cases i <;> simp [unitVec, Prod.le_def]
    exact coverConfiguration_face_eq n Θ₁ Θ₂ σ b hb c₀ w i
        ((hσ.2.1 _ (inBottomSlab_of_le n Θ₁ Θ₂ M (hwi.trans hw) hv)).trans
          (hσ.2.1 _ (inBottomSlab_of_le n Θ₁ Θ₂ M hw hv)).symm)
  exact (box c inf_le_left hc).symm.trans (box d inf_le_right hd)

/-- Translating by a period leaves bottom-slab membership unchanged. -/
theorem inBottomSlab_add_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (c γ : ℤ × ℤ × ℤ) (hp : InPeriodLattice n Θ₁ Θ₂ γ)
    (hc : InBottomSlab n Θ₁ Θ₂ M c) : InBottomSlab n Θ₁ Θ₂ M (c + γ) := by
  obtain ⟨a, b, rfl⟩ := hp
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold InBottomSlab at hc ⊢
  have he : ((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
      -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).2.2 : ℝ) + 1 / 2 +
      ((((Θ₁ : ℕ) : ℝ) * (((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
      -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * (((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
      -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).2.1 : ℝ) + 1 / 2)) /
      ((n : ℕ) : ℝ)) =
      (c.2.2 : ℝ) + 1 / 2 + ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring
  linarith only [hc, he]

/-- Period translates of a disagreement bond belong to its plaquette component. -/
theorem samePlaquetteComponent_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (a : (ℤ × ℤ × ℤ) × Fin 3) (ha : σ a.1 ≠ σ (a.1 + unitVec a.2))
    (γ : ℤ × ℤ × ℤ) (hp : InPeriodLattice n Θ₁ Θ₂ γ) :
    SamePlaquetteComponent n Θ₁ Θ₂ σ a (a.1 + γ, a.2) := by
  have per : ∀ c, σ c = σ (c + γ) := fun c ↦
    spin_eq_of_period n Θ₁ Θ₂ M σ hσ (by simpa only [add_sub_cancel_left] using hp)
  have hd : σ (a.1 + γ) ≠ σ (a.1 + γ + unitVec a.2) := by
    rw [← per a.1, show a.1 + γ + unitVec a.2 = (a.1 + unitVec a.2) + γ by abel,
      ← per (a.1 + unitVec a.2)]
    exact ha
  exact .single ⟨ha, hd, Or.inr ⟨rfl, by simpa only [add_sub_cancel_left] using hp⟩⟩

/-- Membership in a marked component is invariant under period translations. -/
theorem component_period_iff (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (a : (ℤ × ℤ × ℤ) × Fin 3) (γ : ℤ × ℤ × ℤ)
    (hp : InPeriodLattice n Θ₁ Θ₂ γ) :
    SamePlaquetteComponent n Θ₁ Θ₂ σ b a ↔
      SamePlaquetteComponent n Θ₁ Θ₂ σ b (a.1 + γ, a.2) := by
  constructor
  · intro h
    exact h.trans (samePlaquetteComponent_period n Θ₁ Θ₂ M σ hσ a
      (samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb h) γ hp)
  · intro h
    have hd := samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ hb h
    have per : ∀ c, σ c = σ (c + γ) := fun c ↦
      spin_eq_of_period n Θ₁ Θ₂ M σ hσ (by simpa only [add_sub_cancel_left] using hp)
    have ha : σ a.1 ≠ σ (a.1 + unitVec a.2) := by
      rw [per a.1, per (a.1 + unitVec a.2)]
      simpa only [add_right_comm] using hd
    have hp' : InPeriodLattice n Θ₁ Θ₂ (a.1 - (a.1 + γ)) := by
      obtain ⟨x, y, he⟩ := hp
      refine ⟨-x, -y, ?_⟩
      rw [show a.1 - (a.1 + γ) = -γ by abel, he]
      ext <;> simp
      ring
    exact h.trans (.single ⟨hd, ha, Or.inr ⟨rfl, hp'⟩⟩)

/-- Every period of the original configuration is a period of its component integral. -/
theorem coverConfiguration_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ γ : ℤ × ℤ × ℤ) (hp : InPeriodLattice n Θ₁ Θ₂ γ) (c : ℤ × ℤ × ℤ) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ (c + γ) = coverConfiguration n Θ₁ Θ₂ σ b c₀ c := by
  let τ := coverConfiguration n Θ₁ Θ₂ σ b c₀
  have he : τ = fun c ↦ τ (c + γ) := by
    apply binary_eq_of_same_disagreements
      τ (fun c ↦ τ (c + γ)) _
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
    · exact coverConfiguration_bottom_eq n Θ₁ Θ₂ M σ hσ b hb c₀
        (lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
        (inBottomSlab_add_period n Θ₁ Θ₂ M _ γ hp (lowerEnd_inBottomSlab n Θ₁ Θ₂ M))
    · intro d i
      rw [show d + unitVec i + γ = d + γ + unitVec i by abel]
      exact (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀ (d, i)).trans
        ((component_period_iff n Θ₁ Θ₂ M σ hσ b hb (d, i) γ hp).trans
          (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀ (d + γ, i)).symm)
  exact (congrFun he c).symm

/-- The unique periodic binary configuration normalized at the lower end. -/
theorem phaseTree_configuration (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2)) :
    ∃! τ : ℤ × ℤ × ℤ → Bool,
      (∀ c : ℤ × ℤ × ℤ,
        τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
          τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
      (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
        τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true := by
  let c₀ : ℤ × ℤ × ℤ := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  refine ⟨coverConfiguration n Θ₁ Θ₂ σ b c₀, ⟨?_,
    coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀,
    coverConfiguration_base n Θ₁ Θ₂ σ b c₀⟩, ?_⟩
  · rintro ⟨x, y, z⟩
    constructor
    · have hp : InPeriodLattice n Θ₁ Θ₂ (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) :=
        ⟨1, 0, by simp⟩
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using
        coverConfiguration_period n Θ₁ Θ₂ M σ hσ b hb c₀ _ hp (x, y, z)
    · have hp : InPeriodLattice n Θ₁ Θ₂ (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) :=
        ⟨0, 1, by simp⟩
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using
        coverConfiguration_period n Θ₁ Θ₂ M σ hσ b hb c₀ _ hp (x, y, z)
  · intro τ hτ
    exact (existsUnique_coverConfiguration n Θ₁ Θ₂ σ b hb c₀).unique
      ⟨hτ.2.1, hτ.2.2⟩
      ⟨coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀,
        coverConfiguration_base n Θ₁ Θ₂ σ b c₀⟩

end TiltedIsing.Impl
