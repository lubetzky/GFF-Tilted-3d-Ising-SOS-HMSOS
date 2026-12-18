-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial

/-! # Supplied-member interface for the signed planar field baseline -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Grassmann Lozenge Packet3 Transfer

local instance fieldSuppliedPlanarBaselineOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The original cutoff-one planar sum gives the repeated projected
corrected field readout at the supplied member, for every site enumeration
and retained coordinate of degree two or four. Absolute bare mass is
proved separately. This is the signed identification on the common
generator space using the pre-projection endpoint dictionaries. -/
@[expose] def PhysicalFieldSuppliedPlanarBaseline
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) {E : Finset CoefficientRgEdge} (e : E)
    {hβ : β ∈ D.betaRange} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (member : VacuumPacketOneMember W support s b) (i : W.weights)
    (hS : S.family = member.fast i)
    (a c : {x : ℝ // 0 < x}) : Prop :=
    let z : DressedSourceParameter (member.fast i).s₀.val (member.fast i).bStar := hS ▸ S.member
    let O := member.O i z
    let cut := member.cut i
    ∀ (sites : ℕ ≃ HexCoord)
      (hp : ∀ u w, u ≠ w → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p u) (O.shell.p w))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (member.K i) member.packingSize
        (member.packing i) 1 sites z) a c ≠ ⊤),
    ∀ (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
      (I : Finset (Fin (2 * G.modes))), (I.card = 2 ∨ I.card = 4) →
      let initial := movingFirstStepPhysicalInteraction Q member.packingSize (member.packing i)
        (member.K i) z sites a c (movingNativeScale O.shell.dStar) O.shell.p hp hK
      let V₀ := coefficientRgCompensatedInitialInteraction initial.toJetKernel s.val z.val
      let U₀ : SourceWord → Raw := fun es => match es with
        | [] => V₀.value
        | f :: fs => firstStepOrderedSourceEndpoint
            (movingFirstStepBulkKernel Q (member.K i) member.packingSize
              (member.packing i) sites z) O.shell.p (f,fs)
      let A := movingNativeChart O
      let D₀ := physicalKernelChart A false
      let state := D₀.generated (physicalNativeUVBulkKernel O V₀) v 0
      let R₀ (w : PosWord) := physicalNativeUVBulkSource O U₀ (w.1 :: w.2)
      let g := D₀.pair state.1
      let U := D₀.sourceInput state R₀ l
      let F := physicalKernelGrid G A
      let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
      let word : Fin 2 → E := fun _ => e
      let Bulk X := F.bulk 1 (D₀.step state.1 state.2) + F.sourceValue 2 1 E X (orderedField g U)
      let row (k : ℕ)
          (x : Σ owner : Fin 2 → Fin (k+1), Σ t : VacuumPlanarTuple T (Subtype.val ∘ word) owner,
            PhysicalFieldBarePlanarHistory t.val.1 G.modes) :=
        physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O (Subtype.val ∘ word)
          x.1 x.2.1 x.2.2 1 I
      HasSum (fun k => ∑' x, row k x)
        (coefficientRgSourceTaylorReadout
          (fun X => (monomialBasis G.modes).coord I (P (Bulk X))) word)

end TiltedIsing.Impl.RG.Weak51

