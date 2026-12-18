-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeAddresses

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveWick

/-! # Transport of source envelopes through the original complete Wick factors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart} {j : ℕ}

/-- Pointwise comparison of both local source coefficients and their
chronological difference, before entering a complete Wick label. -/
structure Item5SourceLocalDomination
    (Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) : Prop where
  old (e : CoefficientRgEdge) (v w : Fin 2) : ‖Γ e v w‖ ≤ ‖G e v w‖
  new (e : CoefficientRgEdge) (v w : Fin 2) : ‖Γ' e v w‖ ≤ ‖G' e v w‖
  change (e : CoefficientRgEdge) (v w : Fin 2) : ‖Γ' e v w - Γ e v w‖ ≤ ‖G' e v w - G e v w‖

namespace Item5CenteredState

private theorem prepared_singleton_localState (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : CoefficientRgEdge) :
    (localState D).prepared H Γ [e] = (if j = 0 then fun _ _ _ => 0 else sourceLocal e (Γ e)) := by
  funext n a x
  simp only [prepared, localState, KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd,
    mul_zero, zero_add, and_true, ne_eq, ite_not]

/-- The actual local carry obeys pointwise domination. The empty and
multiple-source words retain their original coefficients. -/
theorem enorm_prepared_localState_le_of_sourceDomination (H : Hist j)
    {Γ G : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ}
    (h : ∀ e v w, ‖Γ e v w‖ ≤ ‖G e v w‖) (s : Item5RemainderSlot) :
    ‖(localState D).prepared H Γ s.word s.degree s.legs s.positions‖ₑ ≤
      ‖(localState D).prepared H G s.word s.degree s.legs s.positions‖ₑ := by
  classical
  rcases s with ⟨(_ | ⟨e, _ | ⟨f, fs⟩⟩), n, a, x⟩
  · exact le_rfl
  · simp only [prepared_singleton_localState]
    by_cases hz : j = 0
    · simp [hz]
    · simpa only [hz, ite_false, ← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (item5_sourceLocal_norm_mono e (Γ e) (G e) (h e) n a x)
  · simp [prepared, localState, KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd]

/-- Take the local subtraction at its chronological address, and then
use the difference budget at the sole possibly selected flavor entry. -/
theorem enorm_prepared_localState_sub_le_of_sourceDomination (H H' : Hist j)
    {Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ}
    (h : Item5SourceLocalDomination Γ Γ' G G') (s : Item5RemainderSlot) :
    ‖(localState D).prepared H' Γ' s.word s.degree s.legs s.positions -
      (localState D).prepared H Γ s.word s.degree s.legs s.positions‖ₑ ≤
    ‖(localState D).prepared H' G' s.word s.degree s.legs s.positions -
      (localState D).prepared H G s.word s.degree s.legs s.positions‖ₑ := by
  classical
  rcases s with ⟨(_ | ⟨e, _ | ⟨f, fs⟩⟩), n, a, x⟩
  · exact le_rfl
  · simp only [prepared_singleton_localState]
    by_cases hz : j = 0
    · simp [hz]
    · simp only [hz, ite_false, ← item5_sourceLocal_sub, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (item5_sourceLocal_norm_mono e _ _ (h.change e) n a x)
  · simp [prepared, localState, KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd]

end Item5CenteredState

section Wick

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord}

/-- The complete Wick factor of an untouched row sees the orientation
labels. Replacing positive source amplitudes leaves this factor intact. -/
theorem Item5CenteredUnmarkedAddress.wickFactor_eq_of_replaceSource
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ G : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    addr.wickFactor (D := D) H Γ mask g l x = addr.wickFactor (D := D) H G mask g l x := by
  unfold Item5CenteredUnmarkedAddress.wickFactor
  dsimp only
  congr 4
  funext i
  exact item5_centeredChild_orientation_congr _ _ _ _ _ _
    (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)

/-- The same invariance for a complete chronological Wick mark. It
holds for the integral with the signed sine fibre already evaluated. -/
theorem Item5CenteredAddress.wickFactor_eq_of_replaceSource
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x =
      addr.wickFactor (D := D) H H' G G' mask g g' l x := by
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  have ho (h : Hist j) (γ γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component h γ
        (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i))) i z).1) =
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component h γ'
        (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i))) i z).1) :=
    funext fun i => item5_centeredChild_orientation_congr _ _ _ _ _ _
      (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
  unfold Item5CenteredAddress.wickFactor
  dsimp only
  rw [ho H Γ G, ho H' Γ' G']

end Wick

end TiltedIsing.Impl.RG.Packet3
