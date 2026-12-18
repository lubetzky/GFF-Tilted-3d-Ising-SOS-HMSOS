-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneTaylorReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlotPrefix
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private theorem summable_norm_tsum_fibres {J Y : Type*} (K : J → Y → ℂ)
    (hMass : Summable (fun z : J × Y => ‖K z.1 z.2‖)) :
    Summable (fun p => ‖∑' i, K i p‖) := by
  have hFlip : Summable (fun z : Y × J => ‖K z.2 z.1‖) :=
    hMass.comp_injective (Equiv.prodComm Y J).injective
  have hF := (summable_prod_of_nonneg
    (f := fun z : Y × J => ‖K z.2 z.1‖) (fun _ => norm_nonneg _)).mp hFlip
  exact hF.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_tsum_le_tsum_norm (hF.1 p))

private theorem orderedSourceTaylor_summable_fields_of_jointMass
    (U : SourceWord → Raw) {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (n : ℕ) (a : Fin n → JetLeg) :
    let J := Σ m : ℕ, Fin (m+1) → E
    let K (i : J) (p : Fin n → Pt) := U (List.ofFn (Subtype.val ∘ i.2)) n a p *
      ∏ k, X (i.2 k)
    Summable (fun z : J × (Fin n → Pt) => ‖K z.1 z.2‖) →
    Summable (fun p => ‖∑' m : ℕ, coefficientRgSourceTaylorSum (m+1)
      (fun e => U (List.ofFn (Subtype.val ∘ e)) n a p) X‖) := by
  intro J K hMass
  refine (summable_norm_tsum_fibres K hMass).congr (fun p => congrArg norm ?_)
  have hp : Summable (fun i : J => K i p) :=
    hMass.of_norm.comp_injective (i := fun i : J => (i,p)) (fun _ _ h => congrArg Prod.fst h)
  refine hp.tsum_sigma.trans ?_
  apply tsum_congr
  intro m
  rw [tsum_fintype]
  rfl

/-- The centered planar UV input sums the projected coefficients at the
original positions of the labelled sources. Its phased periodization
acts on the emitted field positions. -/
theorem twoSlotUVPin_coord_hasSum_originalSourceWords_of_jointMass
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (I : Finset (Fin (2*G.modes))) :
    let A := movingNativeChart T.outer
    let grid := physicalKernelGrid G A
    let P := ExteriorAlgebra.map (G.projection T.native 0)
    let U := T.correctedSource
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0
    let pin (Y : CoefficientRgFiniteSource E) := physicalT3HybridPreparedTwoSlot G A 0 V (T.sourceField Y)
    let J := Σ m : ℕ, Fin (m+1) → E
    let c (i : J) := ∏ k, X (i.2 k)
    let K (i : J) : Raw := fun n a p => U (List.ofFn (Subtype.val ∘ i.2)) n a p * c i
    (∀ n a, 2 ≤ n → Summable (fun z : J × (Fin n → Pt) => ‖K z.1 n a z.2‖)) →
    HasSum (fun i : J => c i *
      (monomialBasis G.modes).coord I (P (grid.source 0 (U (List.ofFn (Subtype.val ∘ i.2))))))
      ((monomialBasis G.modes).coord I (pin X - pin 0)) := by
  intro A grid P U V pin J c K hMass
  let C := ((monomialBasis G.modes).coord I).comp P.toLinearMap
  have hRead := grid.source_coord_hasSum_sourceTaylor_of_jointMass 0 U X C hMass
  change HasSum _ (C (grid.source 0 (T.sourceField X))) at hRead
  have hK (n : ℕ) (a : Fin n → JetLeg) (hn : 2 ≤ n) :
      Summable (fun p => ‖T.sourceField X n a p‖) :=
    orderedSourceTaylor_summable_fields_of_jointMass U X n a (hMass n a hn)
  have hSample := grid.source_eq_periodizedSource 0 (T.sourceField X)
    (fun n a => hK (n+2) a (Nat.le_add_left 2 n))
  rw [hSample] at hRead
  have hZero : grid.periodizedSource 0 0 = 0 := by
    simp [GridModes.periodizedSource, finiteVolumeRelativePeriodization]
  have hPin : pin X - pin 0 = P (grid.periodizedSource 0 (T.sourceField X)) := by
    unfold pin
    rw [T.sourceField_zero E]
    change P (grid.bulk 0 V + grid.periodizedSource 0 (T.sourceField X)) -
      P (grid.bulk 0 V + grid.periodizedSource 0 0) = _
    rw [hZero, add_zero, map_add, add_sub_cancel_left]
  rw [hPin]
  exact hRead

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
