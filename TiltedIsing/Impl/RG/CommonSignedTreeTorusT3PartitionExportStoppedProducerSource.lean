-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerReadout

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedProducerSourceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The comparison and the readout use the same response, scalar and size
floor. The pressure chart may restrict the shape bound. -/
theorem packet10_stoppedReadout_exists_of_nativeComparison_and_source
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange} {ξ : F.K} {i : W.weights}
    {z : DressedSourceParameter S.s.val S.b} {sites : ℕ ≃ HexCoord}
    (hm : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel
        (Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β)))
        (S.P.K i) S.P.packingSize (S.P.packing i) sites z)
      S.A S.markDegree 0 ≤ ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {lo I c₁ cΓ Cdet A U g Cr Cu Cq K L H : ℝ} {N₀ : ℕ}
    (hCompare : S8NativeComparisonAt S hβ ξ i z sites (hm.trans_lt ENNReal.ofReal_lt_top)
      lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀)
    (radius error : Finset CoefficientRgEdge → ℝ) (size : Finset CoefficientRgEdge → ℕ)
    (hRadius : ∀ E, 0 < radius E) (hSize : N₀ ≤ size ∅) (hShape : H ≤ S.H.val)
    (response : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E) :
    let T : Packet8NativeTrajectoryAt hβ (x := ξ.val.1) (y := ξ.val.2) ξ.property i.val
        (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, z, hm, critical⟩
    let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
    let V := s8NativeKernel hβ ξ i z sites (hm.trans_lt ENNReal.ofReal_lt_top)
    let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i z)) V
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i z V u S.ρ cg
    (∀ E, (response E).ultraviolet = T.uvSource (E := E)) →
    (∀ E j, (response E).scaleTerm j = T.shellSource (E := E) j) →
    PhysicalT3SourceAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β) i.val D Δ
      (fun E => (response E).limit) radius error size S.H.val →
    ∃ R : Packet10SectorStoppedNativeReadout T,
      PhysicalT3SourceAt hβ (coefficientRgSlopeMemSlice F.range ξ.property β) i.val D
        R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size H := by
  intro T D V u cg Δ hUV hShell hSource
  let R := packet10_stoppedNativeReadout_of_nativeComparison hm critical hCompare radius error
    size hRadius hSize response hUV hShell
  refine ⟨R, ?_⟩
  intro E Utor hUtor hUShape hUSize X hX y hy hUnit
  exact hSource E Utor hUtor (hUShape.trans hShape) hUSize X hX y hy hUnit

end TiltedIsing.Impl.RG.Packet3
