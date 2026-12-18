-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularFibreSum
import Mathlib.Tactic

/-! # Transport a signed smooth word through exterior alternation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Transport the slot label embeddings together with the signed word.
The finite quotient coordinates and the flavour assignments follow the
same exterior permutation before the alternating projection. -/
theorem sourcedJetChartAlternating_slottedWord_reindex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m n : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    (F : (Fin (n+2) → Fin 2) → (Fin (n+2) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (π : Equiv.Perm (Fin (n+2))) :
    let A := sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs
    let pack (label : Fin (n+2) → Fin 2 ↪ Fin 4) F :=
      sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n
        (fun a x => ((n+2).factorial : ℂ) *
          Function.extend (fun (v : Fin (n+2) → Fin 2) i => (label i (v i), JetMultiIndex.zero))
            (fun v => F v x) (fun _ => 0) a)
    A (pack (label ∘ π.symm) (fun v x => (π.sign : ℂ) * F (v ∘ π) (x ∘ π))) =
      A (pack label F) := by
  classical
  intro A pack
  let L (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
    fun i => (label i (v i), JetMultiIndex.zero)
  let K (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
    fun i => (label (π.symm i) (v i), JetMultiIndex.zero)
  have hL : Function.Injective L := fun _ _ h => funext fun i =>
    (label i).injective (congrArg Prod.fst (congrFun h i))
  have hK : Function.Injective K := fun _ _ h => funext fun i =>
    (label (π.symm i)).injective (congrArg Prod.fst (congrFun h i))
  have hLK (v : Fin (n+2) → Fin 2) : L (v ∘ π) = K v ∘ π := by
    funext i
    simp [L, K]
  have hKL (v : Fin (n+2) → Fin 2) : K (v ∘ π.symm) = L v ∘ π.symm := by
    rfl
  let R a x := ((n+2).factorial : ℂ) * Function.extend L (fun v => F v x) (fun _ => 0) a
  have hPack :
      pack (label ∘ π.symm) (fun v x => (π.sign : ℂ) * F (v ∘ π) (x ∘ π)) =
        sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n
          (fun a x => (π.sign : ℂ) * R (a ∘ π) (x ∘ π)) := by
    unfold pack
    congr 1
    funext a x
    change ((n+2).factorial : ℂ) * Function.extend K
      (fun v => (π.sign : ℂ) * F (v ∘ π) (x ∘ π)) (fun _ => 0) a =
      (π.sign : ℂ) * R (a ∘ π) (x ∘ π)
    by_cases ha : ∃ v, K v = a
    · obtain ⟨v, rfl⟩ := ha
      rw [hK.extend_apply, ← hLK]
      simp only [R, hL.extend_apply, mul_left_comm]
    · have hno : ¬ ∃ v, L v = a ∘ π := by
        rintro ⟨v, hv⟩
        apply ha
        refine ⟨v ∘ π.symm, ?_⟩
        rw [hKL, hv]
        simp [Function.comp_assoc]
      simp only [R, Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hno, mul_zero]
  rw [hPack]
  exact sourcedJetChartAlternating_ofDegree_retained_reindex Γ e 2 κ ρ s hρ hs R π

end TiltedIsing.Impl.RG.Packet3
