-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerAssemblyOn
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge

/-- The trace on the assembled producer is aligned with the same
 selection at every pressure chart point. -/
@[expose] noncomputable def packet10_stoppedP188Alignment_of_finiteSourceOn
    {F : Family} (hF : Admissible F)
    (C : Packet10SectorLawChartInputsOn F) {support : P188.Pos}
    (S : P188.Selection F C.weights support) (sites : ℕ ≃ HexCoord)
    (hStart : S.start ≤ C.threshold)
    (hMatch : ∀ β (hβ : C.threshold ≤ β) (ξ : F.K) (i : C.weights.weights),
      (P188.run S β (hStart.trans hβ) ξ i sites).IsMatched)
    (hFiniteSource) (cutoff : ℝ) :
    Packet10StoppedP188AlignmentOn hF
      (packet10_stoppedProducers_of_p188_and_finiteSourceOn C S sites hStart hMatch hFiniteSource) where
  support := support
  selection := S
  cutoff := cutoff
  run_eq β hβ hb x y hx := by
    intro A chart i
    exact ⟨hStart.trans A.stopped, sites, rfl, rfl⟩

/-- The fixed scale has one cold decay bound over the entire slope set. -/
theorem packet10_stoppedNativeScale_decay_of_p188_and_finiteSourceOn
    {F : Family} (C : Packet10SectorLawChartInputsOn F) {support : P188.Pos}
    (S : P188.Selection F C.weights support) (sites : ℕ ≃ HexCoord)
    (hStart : S.start ≤ C.threshold)
    (hMatch : ∀ β (hβ : C.threshold ≤ β) (ξ : F.K) (i : C.weights.weights),
      (P188.run S β (hStart.trans hβ) ξ i sites).IsMatched)
    (hFiniteSource) :
    let P := packet10_stoppedProducers_of_p188_and_finiteSourceOn C S sites hStart hMatch hFiniteSource
    ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
      P.nativeScale β ξ ≤ coefficientRgMovingScale B q β :=
  ⟨S.B.val, S.q.val, S.q.property, Eventually.of_forall fun _ _ => le_rfl⟩

end TiltedIsing.Impl.RG.Weak51
