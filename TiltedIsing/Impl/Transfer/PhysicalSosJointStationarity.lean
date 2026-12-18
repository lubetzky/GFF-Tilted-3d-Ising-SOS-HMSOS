-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosSortingCovariance
public import TiltedIsing.Impl.Transfer.PhysicalSosRootAverage

/-! # Joint stationarity of all three physical SOS gradient fields

The intermediate and reference surfaces use the same
translation and additive constant as the input surface.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section

/-- The complete deterministic physical SOS history, in source order `(S,H,φ)`. -/
def physicalSosHistoryHeights (S : ℤ × ℤ → ℤ) (j : Fin 3) : ℤ × ℤ → ℤ :=
  if j = 0 then S else if j = 1 then physicalSosT2Height S
  else physicalSosT1Height (physicalSosT2Height S)

/-- All gradients of the three surfaces, retaining their joint law. -/
def physicalSosJointGradient (S : ℤ × ℤ → ℤ) :
    Fin 3 → Fin 2 → (ℤ × ℤ) → ℤ :=
  fun j i => physicalHmsosGradient (physicalSosHistoryHeights S j) i

/-- Each stage of the history is transported with one common additive constant. -/
theorem physicalSosHistoryHeights_translate (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂)
    (v : ℤ × ℤ × ℤ) (j : Fin 3) :
    physicalSosHistoryHeights (physicalHmsosTranslate v S) j =
      physicalHmsosTranslate v (physicalSosHistoryHeights S j) := by
  have ht := physicalSosSorting_translate n Θ₁ Θ₂ S hS v
  fin_cases j
  · rfl
  · exact ht.1
  · exact ht.2

private theorem gradient_translate (S : ℤ × ℤ → ℤ)
    (v : ℤ × ℤ × ℤ) (i : Fin 2) (x : ℤ × ℤ) :
    physicalHmsosGradient (physicalHmsosTranslate v S) i x =
      physicalHmsosGradient S i (x.1-v.1,x.2-v.2.1) := by
  fin_cases i <;> simp only [physicalHmsosGradient, physicalHmsosTranslate,
    Fin.isValue, ↓reduceIte]
  · rw [show (x.1+1-v.1,x.2-v.2.1) = (x.1-v.1+1,x.2-v.2.1) by ext <;> ring]
    ring
  · rw [show (x.1-v.1,x.2+1-v.2.1) = (x.1-v.1,x.2-v.2.1+1) by ext <;> ring]
    ring

/-- Common physical rerooting translates the whole joint gradient field. -/
theorem physicalSosJointGradient_reroot {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) (z : ℤ × ℤ) :
    physicalSosJointGradient (physicalSosReroot z S).1 =
      fun j i x => physicalSosJointGradient S.1 j i (x+z) := by
  have he : (physicalSosReroot z S).1 =
      physicalHmsosTranslate (-z.1,-z.2,-S.1 z) S.1 := by
    funext x
    simp only [physicalSosReroot_apply, physicalHmsosTranslate, sub_eq_add_neg, neg_neg]
    rfl
  rw [he]
  funext j i x
  unfold physicalSosJointGradient
  rw [physicalSosHistoryHeights_translate n Θ₁ Θ₂ S.1 S.2.2,
    gradient_translate]
  simp only [sub_neg_eq_add]
  rfl

/-- The physical SOS Gibbs law has jointly stationary gradients of `(S,H,φ)`.
The bounded-observable weighted sums are summable, and the displayed identity
uses their actual normalized Gibbs weights. -/
theorem physicalSos_jointGradient_stationary (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) (z : ℤ × ℤ)
    (f : (Fin 3 → Fin 2 → (ℤ × ℤ) → ℤ) → ℝ)
    (hf : ∃ B : ℝ, ∀ g, ‖f g‖ ≤ B) :
    Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
      physicalSosAtomWeight β n Θ₁ Θ₂ S * f (physicalSosJointGradient S.1)) ∧
    (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        physicalSosAtomWeight β n Θ₁ Θ₂ S *
          f (fun j i x => physicalSosJointGradient S.1 j i (x+z))) /
        physicalSosAtomPartition β n Θ₁ Θ₂ =
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        physicalSosAtomWeight β n Θ₁ Θ₂ S * f (physicalSosJointGradient S.1)) /
        physicalSosAtomPartition β n Θ₁ Θ₂ := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨physicalSosRootObservable_summable β hβ
    (fun S => f (physicalSosJointGradient S.1)) ⟨B,fun S => hB _⟩, ?_⟩
  congr 1
  have ht := physicalSosRootExpectation_stationary β z
    (fun S : PhysicalSosRoot n Θ₁ Θ₂ => f (physicalSosJointGradient S.1))
  simpa only [physicalSosJointGradient_reroot] using ht

end
end TiltedIsing.Impl.Transfer
