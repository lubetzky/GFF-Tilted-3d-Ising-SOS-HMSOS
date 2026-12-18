-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimAddress

/-! # The unmarked recursive projection on the common finite cutoff -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- An untrimmed recursive query reads the covariantly reconstructed
ordinary field on the empty word and the ordered field otherwise. -/
noncomputable def untrimmed (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g : JetKernelOneStepPairingData D.p) : SourceWord → Raw
  | [] => (V.ordinaryField H Γ F g).value
  | e :: es => V.field H Γ F g (e :: es)

end Item5CenteredState

namespace Item5RemainderSlot

/-- The allocated word decides which projection address is used. -/
abbrev ProbeIx (slot : Item5RemainderSlot) : Type :=
  match slot.word with
  | [] => Item5OrdinaryTrimAddress
  | _ :: _ => Item5SourceTrimAddress

/-- Simultaneously select the ordinary and source-relative columns from
the same finite window. Higher source orders have a single carry probe. -/
noncomputable def probeWindow (F : Item5JointWindow) (j : ℕ) :
    (slot : Item5RemainderSlot) → Finset slot.ProbeIx
  | ⟨[], _, _, _⟩ => Item5OrdinaryTrimAddress.window F j
  | ⟨e :: es, n, _, _⟩ => Item5SourceTrimAddress.window (F.sourceTrim j) (e, es) n

/-- Read the coefficient and original field occurrences of the selected
projection address. All sampling uses the shared chart. -/
noncomputable def probe (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) :
    (slot : Item5RemainderSlot) → slot.ProbeIx → Item5WeightedProbe
  | ⟨[], n, a, x⟩, i => Item5OrdinaryTrimAddress.probe D F j hv n a x i
  | ⟨e :: es, n, a, x⟩, i => Item5SourceTrimAddress.probe D (j + 1) (e, es) n a x i

/-- Every unmarked incoming query at a successor is the sum of the actual
projection columns applied to predecessor steps. The same lemma reads
empty allocated words and both the singleton and higher positive orders. -/
theorem read_next_eq_sum_probes {D : KernelChart} {j : ℕ}
    (slot : Item5RemainderSlot) (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g : JetKernelOneStepPairingData D.p) (hv : D.sampler.Valid D.shell (j + 1)) :
    slot.read (V.next H Γ F g) =
      ∑ i ∈ slot.probeWindow F j, (slot.probe D F j hv i).eval (V.untrimmed H Γ (F.lattice j) g) := by
  rcases slot with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    rw [probeWindow]
    have h (i : Item5OrdinaryTrimAddress) :
        (Item5OrdinaryTrimAddress.probe D F j hv n a x i).slot.word = [] := by
      rcases i with _ | i <;> rfl
    have hEval (i : Item5OrdinaryTrimAddress) :
        (Item5OrdinaryTrimAddress.probe D F j hv n a x i).eval (V.untrimmed H Γ (F.lattice j) g) =
          (Item5OrdinaryTrimAddress.probe D F j hv n a x i).eval
            (fun _ => (V.ordinaryField H Γ (F.lattice j) g).value) := by
      simp only [Item5WeightedProbe.eval, h, Item5CenteredState.untrimmed]
    simp only [probe, hEval, Item5RemainderSlot.read, Item5CenteredState.remainder,
      Item5CenteredState.next]
    exact (Item5OrdinaryTrimAddress.sum_probe D F j hv _ n a x).symm
  | cons e es =>
    have h := Item5SourceTrimAddress.sum_probe D (j + 1) (F.sourceTrim j) (e, es)
      n a x (V.untrimmed H Γ (F.lattice j) g)
    simpa only [probeWindow, probe, Item5RemainderSlot.read, Item5CenteredState.remainder,
      Item5CenteredState.next, Item5CenteredState.untrimmed] using h.symm

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3
