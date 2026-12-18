-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticCarry
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import Mathlib.Tactic

/-! # Summed quartic mesh discrepancy of the uncontracted vertex -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The signed one-vertex quartic discrepancy is summable and its sum
costs the same mesh factor as a single row. The incoming and uncontracted
rows are counted in the same pretrim engineering units. -/
theorem selectedPositionUncontractedQuarticContact_sum_error_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [hUF : ∀ n l, IsFiniteMeasure (U n l).variation] :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Δ : ℂ := (packet7C3Parameters D).sqrtDisc
    let G := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let k (p : NativePositionShellTuple I 0 0) :
        {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k} :=
      ⟨fun _ => Finset.univ, by
        simp only [Finset.card_univ, Fintype.card_fin]
        exact (labels.positive _ (p 0)).trans_le
          (Finset.single_le_sum (fun l _ => Nat.zero_le (labels.degree _ (p l)))
            (Finset.mem_univ 0)), nativePositionSlotsBalanced_univ _⟩
    let K (p : NativePositionShellTuple I 0 0) :=
      nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) (k p)
    let dirs (p : NativePositionShellTuple I 0 0) := fun l => labels.directions _ (p l)
    let row (p : NativePositionShellTuple I 0 0) :=
      nativePositionUndividedTupleRow labels D g j L U p (k p)
    let rowMass (p : NativePositionShellTuple I 0 0) :=
      ordinaryJetMass T κ ρ (R/2) R ((K p).directions (dirs p)) (row p)
    let inputMass (p : NativePositionShellTuple I 0 0) :=
      ordinaryJetMass T κ ρ (R/2) R (dirs p 0) (U 0 (p 0))
    let rowContact (p : NativePositionShellTuple I 0 0) :=
      nativePositionContactAmplitude (m := 0) ((K p).trim (dirs p) (by decide))
        G (K p).colors 1 (row p) (.inr nativePositionLocalQuarticColors)
    let inputContact (p : NativePositionShellTuple I 0 0) :=
      nativePositionContactAmplitude (m := 0) (nativePositionCarryTrim labels (p 0))
        G (labels.colors 0 (p 0)) 1 (U 0 (p 0)) (.inr nativePositionLocalQuarticColors)
    (∀ p, IsFiniteMeasure (row p).variation) →
    (∑' p, (rowMass p + inputMass p)) < ⊤ → Real.pi / T ≤ R/2 →
    ∀ (hMode : ((0,0) : ℤ × ℤ) ∈ irModes c L),
      (∀ w : ℤˣ, irEquiv c L (⟨(0,0),hMode⟩,w) ∈ lowShellModes c L j) →
    Summable (fun p => ‖Δ^2 * (rowContact p - inputContact p)‖) ∧
    ‖∑' p, Δ^2 * (rowContact p - inputContact p)‖ₑ ≤
      ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc^2 *
        ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) / (T*R*ρ^4))) *
        (∑' p, (rowMass p + inputMass p)) := by
  intro D c T R Δ G k K dirs row rowMass inputMass rowContact inputContact
    hFin hMass hFine hMode hLow
  let C := ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc^2 *
    ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) / (T*R*ρ^4)))
  have h (p : NativePositionShellTuple I 0 0) :
      ‖Δ^2 * (rowContact p - inputContact p)‖ₑ ≤ C * (rowMass p + inputMass p) := by
    have hp := (ENNReal.le_tsum p).trans_lt hMass
    have hPairs : (K p).pairs = 0 := nativePositionFullRetainedSubset_pairs
      (fun l => labels.even _ (p l)) (fun l => labels.positive _ (p l)) _
    have hRow : rowMass p < ⊤ := (show rowMass p ≤ rowMass p + inputMass p from le_self_add).trans_lt hp
    have hInput : inputMass p < ⊤ := (show inputMass p ≤ rowMass p + inputMass p from le_add_self).trans_lt hp
    letI := hFin p
    exact selectedPositionUncontractedQuarticContact_error_le P i g j hz hL κ ρ hκ hρ
      labels hDirs U p (k p) hRow hInput hPairs hFine hMode hLow
  have hsum : (∑' p, ‖Δ^2 * (rowContact p - inputContact p)‖ₑ) ≤
      C * (∑' p, (rowMass p + inputMass p)) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
    (hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)).ne,
    enorm_tsum_le_tsum_enorm.trans hsum⟩

end TiltedIsing.Impl.Reference.Packet7R1
