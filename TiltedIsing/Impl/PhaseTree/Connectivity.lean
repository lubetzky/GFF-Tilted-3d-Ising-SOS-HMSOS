-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Geometry
public import TiltedIsing.Impl.PhaseTree.Parity
import Mathlib.Tactic

/-!
# Connectivity of the phase graph

Integer coordinate paths project to walks on the spin-component quotient.
-/

public section

namespace TiltedIsing.Impl

/-- Induction on an integer coordinate using both directions of a successor step. -/
theorem integer_line_reachable {V : Type*} (G : SimpleGraph V) (f : ℤ → V)
    (hf : ∀ k, G.Reachable (f k) (f (k + 1))) (k : ℤ) : G.Reachable (f 0) (f k) := by
  induction k using Int.induction_on with
  | zero => exact .rfl
  | succ k ih => exact ih.trans (hf k)
  | pred k ih =>
    have h := (hf (-(k : ℤ) - 1)).symm
    simp only [sub_add_cancel] at h
    exact ih.trans h

/-- A single face step projects either to a vertex or to an edge. -/
theorem phaseGraph_face_reachable (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    (phaseGraph n Θ₁ Θ₂ σ).Reachable (Quot.mk _ c) (Quot.mk _ (c + unitVec i)) := by
  by_cases hs : σ c = σ (c + unitVec i)
  · have hd : (c.1 - (c + unitVec i).1) ^ 2 +
        (c.2.1 - (c + unitVec i).2.1) ^ 2 + (c.2.2 - (c + unitVec i).2.2) ^ 2 ≤ 2 := by
      fin_cases i <;> norm_num [unitVec, Prod.fst_add, Prod.snd_add]
    have he := Quot.sound (sameSpinComponent_of_dist n Θ₁ Θ₂ σ hs hd)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    refine ⟨?_, Or.inl ⟨c, i, hs, rfl, rfl⟩⟩
    intro he
    exact hs (congrArg (componentSpin n Θ₁ Θ₂ σ) he)

/-- The origin is connected to every cube's image in the phase graph. -/
theorem phaseGraph_origin_reachable (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) :
    (phaseGraph n Θ₁ Θ₂ σ).Reachable (Quot.mk _ (0, 0, 0)) (Quot.mk _ c) := by
  have hx := integer_line_reachable (phaseGraph n Θ₁ Θ₂ σ)
    (fun k ↦ Quot.mk _ (k, 0, 0))
    (fun k ↦ by simpa [unitVec] using phaseGraph_face_reachable n Θ₁ Θ₂ σ (k, 0, 0) 0) c.1
  have hy := integer_line_reachable (phaseGraph n Θ₁ Θ₂ σ)
    (fun k ↦ Quot.mk _ (c.1, k, 0))
    (fun k ↦ by simpa [unitVec] using phaseGraph_face_reachable n Θ₁ Θ₂ σ (c.1, k, 0) 1) c.2.1
  have hz := integer_line_reachable (phaseGraph n Θ₁ Θ₂ σ)
    (fun k ↦ Quot.mk _ (c.1, c.2.1, k))
    (fun k ↦ by simpa [unitVec] using phaseGraph_face_reachable n Θ₁ Θ₂ σ (c.1, c.2.1, k) 2) c.2.2
  exact hx.trans (hy.trans hz)

/-- The phase graph is connected, without requiring a finite-band assumption. -/
theorem phaseTree_connected (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) :
    (phaseGraph n Θ₁ Θ₂ σ).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Quot.mk _ (0, 0, 0), ?_⟩
  intro C
  induction C using Quot.inductionOn with
  | h c => exact phaseGraph_origin_reachable n Θ₁ Θ₂ σ c

end TiltedIsing.Impl
