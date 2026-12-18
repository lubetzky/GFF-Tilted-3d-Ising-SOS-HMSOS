-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveTrim

/-! # Canonical trim coefficients shared by all finite cutoffs -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryTrimAddress

/-- The coefficient of a selected ordinary trim probe is its single
fixed column of the untruncated projection. -/
noncomputable def canonicalProbe (D : KernelChart) (j n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) : Item5OrdinaryTrimAddress → Item5WeightedProbe
  | .inl _ => ⟨⟨[], n, a, x⟩, if jetIrrelevantWord a then 1 else 0⟩
  | .inr i => ⟨⟨[], i.1 + 1, i.2.1, i.2.2.val⟩,
      ((D.rem (j + 1) (i.basis D.p)).add ((i.basis D.p).retainIrrelevant.smul (-1))).value n a x⟩

/-- A finite window chooses which ordinary probes contribute. Their
coefficients agree with the canonical ones wherever selected. -/
theorem probe_eq_canonical_of_mem (D : KernelChart) (F : Item5JointWindow) (j n : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Item5OrdinaryTrimAddress) (hi : i ∈ window F j) :
    probe D F j hv n a x i = canonicalProbe D j n a x i := by
  rcases i with _ | i
  · rfl
  · have hi' : i ∈ Item5OrdinaryRow.window F j :=
      Finset.inr_mem_disjSum.mp hi
    simp only [probe, canonicalProbe, D.item5OrdinaryCorrection_basis F j hv i hi']

end Item5OrdinaryTrimAddress

namespace Item5RemainderSlot

/-- The sampler and the output query determine the probe, independently
of which window selects it. -/
noncomputable def canonicalProbe (D : KernelChart) (j : ℕ) :
    (s : Item5RemainderSlot) → s.ProbeIx → Item5WeightedProbe
  | ⟨[], n, a, x⟩, i => Item5OrdinaryTrimAddress.canonicalProbe D j n a x i
  | ⟨e :: es, n, a, x⟩, i => Item5SourceTrimAddress.probe D (j + 1) (e, es) n a x i

/-- Both projection branches agree with their canonical probes on the
selected occurrences of any common cutoff. -/
theorem probe_eq_canonical_of_mem (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) (s : Item5RemainderSlot)
    (i : s.ProbeIx) (hi : i ∈ s.probeWindow F j) :
    s.probe D F j hv i = s.canonicalProbe D j i := by
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil => exact Item5OrdinaryTrimAddress.probe_eq_canonical_of_mem D F j n hv a x i hi
  | cons e es => rfl

/-- Trimming can be evaluated by a sum of fixed coefficients at the
actual selected predecessor queries. -/
theorem read_next_eq_sum_canonicalProbes {D : KernelChart} {j : ℕ}
    (s : Item5RemainderSlot) (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g : JetKernelOneStepPairingData D.p) (hv : D.sampler.Valid D.shell (j + 1)) :
    s.read (V.next H Γ F g) =
      ∑ i ∈ s.probeWindow F j, (s.canonicalProbe D j i).eval (V.untrimmed H Γ (F.lattice j) g) := by
  rw [s.read_next_eq_sum_probes V H Γ F g hv]
  apply Finset.sum_congr rfl
  intro i hi
  rw [s.probe_eq_canonical_of_mem D F j hv i hi]

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3
