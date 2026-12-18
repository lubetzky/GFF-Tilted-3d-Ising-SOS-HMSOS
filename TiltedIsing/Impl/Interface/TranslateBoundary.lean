-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.TranslateRange
import TiltedIsing.Impl.Tetris.PhaseTreeNodes

/-!
# The tilted-height range of the physical interface

This is the edge-connected surface estimate in the proof of Proposition 6.19 [`prop:physical-interface-law`].
The carrier is the frozen disagreement-bond carrier and its physical fundamental cell.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- Disagreement plaquettes counted once in the physical period cell, exactly as in the
frozen `isingEnergy` (Definition 1.1 [`def:3dIsing`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
def interfaceCellBonds (n : ℕ+) (σ : (ℤ × ℤ × ℤ) → Bool) :
    Set ((ℤ × ℤ × ℤ) × Fin 3) :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
    σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

/-- The frozen area is the cardinality of the physical disagreement plaquettes. -/
theorem interfaceCellBonds_ncard (n : ℕ+) (σ : (ℤ × ℤ × ℤ) → Bool) :
    (interfaceCellBonds n σ).ncard = TiltedIsing.isingEnergy n σ := rfl

/-- Finiteness follows from the fixed-end cutoffs, without a no-bubble assumption. -/
theorem interfaceCellBonds_finite (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) :
    (interfaceCellBonds n σ).Finite :=
  TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ N σ hσ

/-- Tilted heights of the lower endpoints of the disagreement bonds in a period cell
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
noncomputable def interfaceBoundaryHeights (n Θ₁ Θ₂ : ℕ+)
    (σ : (ℤ × ℤ × ℤ) → Bool) : Set ℝ :=
  (fun b => interfaceTiltedHeight n Θ₁ Θ₂ b.1) '' interfaceCellBonds n σ

/-- Every lifted disagreement bond has a height represented in the physical period cell. -/
theorem mem_interfaceBoundaryHeights (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (b : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    interfaceTiltedHeight n Θ₁ Θ₂ b.1 ∈ interfaceBoundaryHeights n Θ₁ Θ₂ σ := by
  obtain ⟨d, hp, hx, hx', hy, hy'⟩ := exists_fundamental_cube n Θ₁ Θ₂ b.1
  have hs := spin_eq_of_period n Θ₁ Θ₂ N σ hσ hp
  have hp' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (d + TiltedIsing.unitVec b.2 - (b.1 + TiltedIsing.unitVec b.2)) := by
    simpa only [add_sub_add_right_eq_sub] using hp
  have ht := spin_eq_of_period n Θ₁ Θ₂ N σ hσ hp'
  refine ⟨(d, b.2), ⟨hx, hx', hy, hy', ?_⟩, ?_⟩
  · simpa only [← hs, ← ht] using hb
  · exact interfaceTiltedHeight_period n Θ₁ Θ₂ hp

/-- The periodic height range of a bubble-free physical interface is bounded by its area.
This is the intermediate estimate in the proof of Proposition 6.19 [`prop:physical-interface-law`]; the full
translate-count node additionally requires the cutoff interval count. -/
theorem interfaceBoundaryHeight_range (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2)) :
    |interfaceTiltedHeight n Θ₁ Θ₂ b.1 - interfaceTiltedHeight n Θ₁ Θ₂ b'.1| ≤
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (TiltedIsing.isingEnergy n σ : ℝ) := by
  let S := interfaceBoundaryHeights n Θ₁ Θ₂ σ
  let K : ℝ := 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfinite := interfaceCellBonds_finite n Θ₁ Θ₂ N σ hσ
  have hS : S.Finite := hfinite.image _
  have hcard : S.ncard ≤ TiltedIsing.isingEnergy n σ := by
    exact (Set.ncard_image_le hfinite).trans_eq (interfaceCellBonds_ncard n σ)
  have hconn := (TiltedIsing.Impl.Tetris.phaseTree_torus_noBubble n Θ₁ Θ₂ N σ hσ).2.2.2
    hNB b b' hb hb'
  have hstep : ∀ a a' : (ℤ × ℤ × ℤ) × Fin 3,
      (σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) ∧
        σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧
        (TiltedIsing.PlaquetteAdj a a' ∨
          (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) →
      interfaceTiltedHeight n Θ₁ Θ₂ a.1 ∈ S ∧
        interfaceTiltedHeight n Θ₁ Θ₂ a'.1 ∈ S ∧
        |interfaceTiltedHeight n Θ₁ Θ₂ a.1 - interfaceTiltedHeight n Θ₁ Θ₂ a'.1| ≤ K := by
    intro a a' h
    refine ⟨mem_interfaceBoundaryHeights n Θ₁ Θ₂ N σ hσ a h.1,
      mem_interfaceBoundaryHeights n Θ₁ Θ₂ N σ hσ a' h.2.1, ?_⟩
    rcases h.2.2 with hadj | hper
    · exact interfaceTiltedHeight_plaquetteAdj n Θ₁ Θ₂ hadj
    · rw [interfaceTiltedHeight_period n Θ₁ Θ₂ hper.2]
      simpa only [sub_self, abs_zero] using hK
  have h := finite_height_range_of_chain _ (fun a => interfaceTiltedHeight n Θ₁ Θ₂ a.1)
    S hS K hK hstep (mem_interfaceBoundaryHeights n Θ₁ Θ₂ N σ hσ b hb) hconn
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hK)

end TiltedIsing.Impl.Interface

end
