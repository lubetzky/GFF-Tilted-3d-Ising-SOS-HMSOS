-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedMemory
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The upper endpoint on the folded schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- At zero plaquette activity the actual product-top seed vanishes
at every address, for any guarded outgoing normalization. -/
theorem printedPreparedShellOneSeed_term_zero (D : InfraredShellData)
    (z : ℝ) (hz : |z| ≤ 1 / 96) (i : (printedPreparedShellOneSeed D 0 z).Ix) :
    (printedPreparedShellOneSeed D 0 z).term i = 0 := by
  obtain ⟨κ, b, hκ, hb, H⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r, hA, hr, H⟩ := H κ b hκ le_rfl le_rfl
  have h := (H 0 z (by simpa using hr) hz).2.2
  rw [abs_zero, mul_zero, ENNReal.ofReal_zero] at h
  let K := (printedPreparedShellOneSeed D 0 z).term i
  have hs : 0 < infraredScale D 1 := div_pos D.dStar.property (by positivity)
  have hK := (wickNormAt_le_joinedNormAt K κ b (infraredScale D 1) hκ.le hs.le).trans
    ((ENNReal.le_tsum (f := fun j => wickJoinedNormAt ((printedPreparedShellOneSeed D 0 z).term j)
      κ b (infraredScale D 1)) i).trans h)
  apply JetKernel.ext_value
  funext n α x
  exact K.value_eq_zero_of_normAt_eq_zero κ b _ (zero_lt_one.trans_le hb) hs (le_antisymm hK bot_le) n α x

private theorem upperEndpoint_seed_index (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut : ℕ) :
    (printedFixedRatioFoldedLineCut D a w z fresh cut).seed.Ix = ContractIx BareEndpoint := by
  simp only [printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
    printedFixedRatioFreshCut, printedFixedRatioSchedule, printedPreparedShellOneSeed,
    printedPreparedTopOutput, printedPreparedTopInput, KernelRoots.map, KernelRoots.contract]

/-- Turning the upper endpoint on leaves its occurrence type unchanged. -/
theorem printedFixedRatioUpperEndpoint_seed_index (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut : ℕ) :
    (printedFixedRatioFoldedLineCut D 0 w z fresh cut).seed.Ix =
      (printedFixedRatioFoldedLineCut D a w z fresh cut).seed.Ix :=
  (upperEndpoint_seed_index D 0 w z fresh cut).trans (upperEndpoint_seed_index D a w z fresh cut).symm

/-- The common sibling addresses for the folded flow with the bare
upper endpoint off and on, at identical prescribed quartics and ratios. -/
@[expose] noncomputable def printedFixedRatioUpperEndpoint_sides
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh cut l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let C := printedFixedRatioFoldedLineCut D 0 w z fresh cut
  let P := printedFixedRatioFoldedLineCut D a w z fresh cut
  C.sides P (printedFixedRatioUpperEndpoint_seed_index D a w z fresh cut) (fun k => 1 + (z k : ℂ)) l

/-- The ordered descendants of the original product-top seed. At a
branch the siblings on each side keep their actual upper endpoint. -/
@[expose] noncomputable def printedFixedRatioUpperEndpoint_descendants
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh cut d : ℕ) :
    Σ I : Type, I → JetKernel chartCellFermi :=
  let R := printedPreparedShellOneSeed D a (z 1)
  let P := printedFixedRatioFoldedLineCut D a w z fresh cut
  printedPreparedMixedMarkSuffix D 1 (printedFixedRatioUpperEndpoint_sides D a w z fresh cut)
    P.pair (fun l => 1 + (z (l + 1) : ℂ)) ⟨R.Ix, R.term⟩ d

end TiltedIsing.Impl.Reference.GMT17Printed
