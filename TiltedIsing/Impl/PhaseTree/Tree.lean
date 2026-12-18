-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.ComponentConfiguration
public import TiltedIsing.Impl.PhaseTree.Connectivity
import Mathlib.Tactic

/-!
# Bridges and uniqueness of plaquette edges

The component integral descends to spin-component vertices. Its two values
separate the endpoints of the selected plaquette component, and it changes
only across that edge. Every phase-graph edge is therefore a bridge.
-/

public section

namespace TiltedIsing.Impl

/-- The converse incidence conjunct: equal incident component pairs identify plaquette components. -/
theorem phaseTree_noMulti (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (_hb' : σ b'.1 ≠ σ (b'.1 + unitVec b'.2))
    (h : (SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
        SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∨
      (SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
        SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1)) :
    SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
  let τ := coverConfiguration n Θ₁ Θ₂ σ b b.1
  have hd : τ b.1 ≠ τ (b.1 + unitVec b.2) :=
    (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb b.1 b).mpr .refl
  apply (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb b.1 b').mp
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have e₁ := coverConfiguration_component_eq n Θ₁ Θ₂ M σ hσ b hb b.1 h₁
    have e₂ := coverConfiguration_component_eq n Θ₁ Θ₂ M σ hσ b hb b.1 h₂
    change τ b.1 = τ b'.1 at e₁
    change τ (b.1 + unitVec b.2) = τ (b'.1 + unitVec b'.2) at e₂
    change τ b'.1 ≠ τ (b'.1 + unitVec b'.2)
    rwa [← e₁, ← e₂]
  · have e₁ := coverConfiguration_component_eq n Θ₁ Θ₂ M σ hσ b hb b.1 h₁
    have e₂ := coverConfiguration_component_eq n Θ₁ Θ₂ M σ hσ b hb b.1 h₂
    change τ b.1 = τ (b'.1 + unitVec b'.2) at e₁
    change τ (b.1 + unitVec b.2) = τ b'.1 at e₂
    change τ b'.1 ≠ τ (b'.1 + unitVec b'.2)
    rw [← e₁, ← e₂]
    exact hd.symm

/-- The component integral as a function on spin components. -/
@[expose] noncomputable def componentConfiguration (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2)) :
    Quot (SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
  Quot.lift (coverConfiguration n Θ₁ Θ₂ σ b b.1)
    (fun _ _ h ↦ coverConfiguration_component_eq n Θ₁ Θ₂ M σ hσ b hb b.1 h)

/-- Any edge across which the component integral changes is the selected component's edge. -/
theorem componentConfiguration_edge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    {C D : Quot (SameSpinComponent n Θ₁ Θ₂ σ)}
    (h : (phaseGraph n Θ₁ Θ₂ σ).Adj C D)
    (hd : componentConfiguration n Θ₁ Θ₂ M σ hσ b hb C ≠
      componentConfiguration n Θ₁ Θ₂ M σ hσ b hb D) :
    s(C, D) = s(Quot.mk _ b.1, Quot.mk _ (b.1 + unitVec b.2)) := by
  have aux : ∀ c i, σ c ≠ σ (c + unitVec i) →
      componentConfiguration n Θ₁ Θ₂ M σ hσ b hb (Quot.mk _ c) ≠
        componentConfiguration n Θ₁ Θ₂ M σ hσ b hb (Quot.mk _ (c + unitVec i)) →
      s(Quot.mk (SameSpinComponent n Θ₁ Θ₂ σ) c, Quot.mk _ (c + unitVec i)) =
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + unitVec b.2)) := by
    intro c i hi hd
    have hm := (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb b.1 (c, i)).mp hd
    have he := phaseTree_incidence n Θ₁ Θ₂ M σ hσ b (c, i) hb hi hm
    by_cases hs : σ b.1 = σ c
    · obtain ⟨h₁, h₂⟩ := he.1 hs
      rw [← Quot.sound h₁, ← Quot.sound h₂]
    · obtain ⟨h₁, h₂⟩ := he.2 hs
      rw [← Quot.sound h₁, ← Quot.sound h₂]
      exact Sym2.eq_swap
  rcases h.2 with ⟨c, i, hi, rfl, rfl⟩ | ⟨c, i, hi, rfl, rfl⟩
  · exact aux c i hi hd
  · exact Sym2.eq_swap.trans (aux c i hi hd.symm)

/-- A map separating two vertices forces every walk between them across its changing edge. -/
theorem walk_mem_edges_of_separating_map {V α : Type*} {G : SimpleGraph V}
    (f : V → α) (e : Sym2 V)
    (he : ∀ {v w}, G.Adj v w → f v ≠ f w → s(v, w) = e)
    {v w : V} (p : G.Walk v w) (hd : f v ≠ f w) : e ∈ p.edges := by
  classical
  induction p with
  | nil => exact (hd rfl).elim
  | @cons v u w h p ih =>
    by_cases hfu : f v = f u
    · have hmem := ih (fun h ↦ hd (hfu.trans h))
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr hmem
    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inl (he h hfu).symm

/-- Every edge of the phase graph is a bridge. -/
theorem phaseTree_isBridge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    {C D : Quot (SameSpinComponent n Θ₁ Θ₂ σ)}
    (h : (phaseGraph n Θ₁ Θ₂ σ).Adj C D) :
    (phaseGraph n Θ₁ Θ₂ σ).IsBridge s(C, D) := by
  have aux : ∀ c i, σ c ≠ σ (c + unitVec i) →
      (phaseGraph n Θ₁ Θ₂ σ).IsBridge
        s(Quot.mk _ c, Quot.mk _ (c + unitVec i)) := by
    intro c i hi
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    exact walk_mem_edges_of_separating_map
      (componentConfiguration n Θ₁ Θ₂ M σ hσ (c, i) hi) _
      (fun ha hd ↦ componentConfiguration_edge n Θ₁ Θ₂ M σ hσ (c, i) hi ha hd)
      p ((coverConfiguration_disagreement n Θ₁ Θ₂ σ (c, i) hi c (c, i)).mpr .refl)
  rcases h.2 with ⟨c, i, hi, rfl, rfl⟩ | ⟨c, i, hi, rfl, rfl⟩
  · exact aux c i hi
  · simpa only [Sym2.eq_swap] using aux c i hi

/-- The phase graph is a tree. -/
theorem phaseTree_isTree (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) :
    (phaseGraph n Θ₁ Θ₂ σ).IsTree := by
  exact ⟨phaseTree_connected n Θ₁ Θ₂ σ,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      (fun _ _ h ↦ phaseTree_isBridge n Θ₁ Θ₂ M σ hσ h)⟩

end TiltedIsing.Impl
