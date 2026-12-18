-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelector
public import TiltedIsing.Impl.RG.SectorLawFromScopedProducers
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Packet3 Set Topology Transfer Weak51

/-- View a trajectory on the compact slope set as a trajectory on the active
parameter range, keeping its splitting, endpoint and critical coordinates. -/
@[expose] noncomputable def Packet8NativeTrajectoryAt.toActiveCarrier
    {F : Family} {β : ℝ} {ξ : F.K} {hb : β ∈ (F.D.slice β).betaRange}
    {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb ξ.property w d) :
    Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F.D) hb
      (F.range ξ.property) w d :=
  ⟨T.weights, T.support, T.scale, T.parameterCap, T.packetOne, T.weight, T.weight_eq,
    T.sites, T.spatialWeight, T.degree, T.parameter, T.marked, T.coordinates⟩

/-- The two slope carriers compute the same ultraviolet and regular-shell
source functions from the same native trajectory. -/
theorem Packet8NativeTrajectoryAt.source_eq_toActiveCarrier
    {F : Family} {β : ℝ} {ξ : F.K} {hb : β ∈ (F.D.slice β).betaRange}
    {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb ξ.property w d) :
    (∀ E, T.uvSource (E := E) = T.toActiveCarrier.uvSource (E := E)) ∧
    (∀ E j, T.shellSource (E := E) j = T.toActiveCarrier.shellSource (E := E) j) := by
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

namespace Packet3

/-- Use the stopped estimate on a closed disc contained in the prepared
half-disc and in the stopped estimate's disc. The same member supplies
both source functions, including the ultraviolet correction. -/
theorem PacketFiveCanonicalPreparedAt.sourceEstimate_onDisc_of_alignedStoppedReadout
    {L : Type} {l : Filter L} {F : Family} {β : ℝ} {ξ : F.K}
    {hb : β ∈ (F.D.slice β).betaRange} {w : LiquidHoneycombWeights}
    {H H' εP Buv rate : ℝ} {Nseed NP : ℕ} {c C₀ Cr s₀ : ℝ}
    {r : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt l hb ⟨ξ.val, F.range ξ.property⟩ w
      H εP Buv rate Nseed NP c C₀ Cr s₀ r)
    (hWindows : A.HasWindows) (hc : 0 < c) (hC₀ : 0 < C₀)
    (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ (F.D.slice β).tori)
    (hScale : Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop)
    {T : Packet8NativeTrajectoryAt hb ξ.property w A.d}
    (hMember : A.member = T.toActiveCarrier)
    (R : Packet10SectorStoppedNativeReadout T)
    {lower upper : ℝ} (hLower : 0 < lower) (hUpper : 0 < upper)
    (hNorm : HmsosTunedBulkNormalizationAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
      w (R.size ∅) lower upper
      (hmsosCanonicalBulkExponent
        (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
        R.vacuum))
    {radius : Finset CoefficientRgEdge → ℝ} {N : Finset CoefficientRgEdge → ℕ}
    (hPreparedDisc : ∀ E, radius E < r E)
    (hStoppedDisc : ∀ E, radius E ≤ R.radius E ∧ radius E < (R.response E).radius)
    (hSize : ∀ E, max NP (R.size E) ≤ N E) (hShape : H ≤ H')
    (hSource : PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) w
      (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
      R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size H') :
    PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) w
      A.dispersion A.vacuum (fun E => (A.response.sourceFunctional E).limit)
      radius R.error N H := by
  have hUV E := (R.ultraviolet_eq E).trans ((T.source_eq_toActiveCarrier.1 E).trans
    (congrArg (fun t => t.uvSource (E := E)) hMember.symm))
  have hShell E j := (R.scaleTerm_eq E j).trans ((T.source_eq_toActiveCarrier.2 E j).trans
    (congrArg (fun t => t.shellSource (E := E) j) hMember.symm))
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
  have hSmall : PhysicalT3SourceAt hb hξ w D R.vacuum
      (fun E => (A.response.sourceFunctional E).limit) radius R.error R.size H := by
    intro E V hV hVShape hVSize X hX twist hTwist hUnit
    have hLimit : (R.response E).limit X = (A.response.sourceFunctional E).limit X := by
      rw [A.limit E X (hX.trans_lt (hPreparedDisc E)),
        (R.response E).series_eq X (hX.trans_lt (hStoppedDisc E).2), hUV E]
      change _ + (∑' j, (R.response E).scaleTerm j X) =
        _ + ∑' j, A.member.shellSource j X
      simp only [hShell]
    simpa only [hLimit] using hSource E V hV (hVShape.trans hShape) hVSize X
      (hX.trans (hStoppedDisc E).1) twist hTwist hUnit
  have hCanonical := physicalT3SourceAt_of_cofinal_normalization hb hξ w U hU hScale
    D A.dispersion R.vacuum A.vacuum (fun E => (A.response.sourceFunctional E).limit)
    radius R.error R.size H hLower hUpper hc hC₀ hNorm
    (A.normalization_of_windows hWindows).1 hSmall
  intro E V hV hVShape hVSize X hX twist hTwist hUnit
  exact hCanonical E V hV hVShape
    ((max_le_max ((le_max_right NP _).trans (hSize ∅))
      ((le_max_right NP _).trans (hSize E))).trans hVSize) X hX twist hTwist hUnit

end Packet3

end TiltedIsing.Impl.RG
