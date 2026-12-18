-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSlopeIndex
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedChart
import TiltedIsing.Impl.RG.CoefficientRgMatchedInitialTie

/-! # The physical initial-interaction tie at the symmetric HMSOS slope -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- One compensated initial-interaction identity on the actual HMSOS chart
gives the entire moving-member tie. The signed split formulas and
enumeration invariance extend the identity to every allowed split and site
enumeration, with the same packing, Fermi chart and compensation
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeight_tiedToMatchedMemberAt_of_compensated
    [LinearOrder FieldOccurrence] {β : ℝ} {hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ hmsosEqualWeightSlopeSlice.parameterRange}
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ ξ hξ)
    {c : {u : ℝ // 0 < u}} (hc : 1 ≤ c.val)
    (A : HmsosEqualWeightMovingSourceClass c.val)
    (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData)
    {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (a r : {u : ℝ // 0 < u})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (hscale : D.shell.dStar = A.s)
    (hpoints : movingFirstStepFermiPoints A.fastFamily y = D.shell.p)
    (hsymbol : ∀ k, D.shell.D k = physicalDressedDispersion (sourceFastSetup A.fastFamily y) k)
    (hlinear : ∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus
      (sourceFastSetup A.fastFamily y) q)
    (hmatrix : ∀ q, D.A q = physicalDispersionCoordinateMap (sourceFastSetup A.fastFamily y) q)
    (hprofile : ∀ q, D.shell.chi q = (sourceFastSetup A.fastFamily y).chi q)
    (hK : anchoredKernelNorm
      (movingFirstStepSignedKernel (hmsosEqualWeight_unitSplit Q) A.data L T 1 sites y) a c ≠ ⊤)
    (hinit : O.InitialFromCompensated
      (movingFirstStepPhysicalInteraction (hmsosEqualWeight_unitSplit Q) L T A.data y
        sites a c r D.shell.p hp hK).toJetKernel A.s.val y.val) :
    O.TiedToMatchedMemberAt hmsosEqualWeightSlopeSlice β hβ ξ hξ honeycombUnitWeights
      A.s A.b a c r A.constants A.data := by
  refine ⟨A.b_pos, A.witness, A.s_fast, A.b_fast, L, T, y, hc, A.support_scale,
    A.exterior_margin, A.weight, A.fast_rows, A.external_profile, congrArg Subtype.val hscale,
    hpoints, hsymbol, hlinear, hmatrix, hprofile, hp, ?_⟩
  have he := (hmsosEqualWeight_signedKernel_unitSplit Q A.data L T 1 sites y).symm
  have hK₀ : anchoredKernelNorm (movingFirstStepSignedKernel Q A.data L T 1 sites y) a c ≠ ⊤ :=
    he.symm ▸ hK
  have hinit₀ : O.InitialFromCompensated
      (movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
        D.shell.p hp hK₀).toJetKernel A.s.val y.val := by
    rw [movingFirstStep_initialJetKernel_eq_of_signedKernel_eq Q (hmsosEqualWeight_unitSplit Q)
      A.data y L T sites sites a c r D.shell.p hp hK₀ hK he]
    exact hinit
  exact CoefficientRgMatchedBulkFlowOutput.initialFromCompensated_allSplits_of_one (O := O)
    Q A.data y L T sites a c r hp hK₀ A.s.val y.val hinit₀

/-- The previous uniform scale-zero estimates hold for the exact marked and
bare kernels of the slope-indexed physical output, at the same value of the
source-free matching parameter and with the same constants. -/
theorem CoefficientRgHmsosInitialSourceBounds.of_unitSplit
    [LinearOrder FieldOccurrence] {β : ℝ} {hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ hmsosEqualWeightSlopeSlice.parameterRange}
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (e : TorusFirstTreesPlanarSourceEdge)
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {B : ℝ} {state free : SourceRGRawSourceSpace}
    (h : CoefficientRgHmsosInitialSourceBounds O
      (movingFirstStepBulkKernel (hmsosEqualWeight_unitSplit Q) K L T sites y)
      (movingFirstStepBareSingleEdge (hmsosEqualWeightFamily.slice β) β () K y L T sites e)
      e.toFirstSourceEdge B state free) :
    CoefficientRgHmsosInitialSourceBounds O
      (movingFirstStepBulkKernel Q K L T sites y)
      (movingFirstStepBareSingleEdge hmsosEqualWeightSlopeSlice β ξ K y L T sites e)
      e.toFirstSourceEdge B state free := by
  rw [← hmsosEqualWeight_bulkKernel_unitSplit Q, hmsosEqualWeight_bareSingleEdge_slopeSlice]
  exact h

/-! ## Statement

The physical first-step family in the member tie is `A.data` at `y`.
The six chart identities determine its cutoff, Fermi centers, symbol,
linearization, coordinate map and profile. One initial identity at
that choice, for one split and enumeration, entails the all-splits
and all-enumerations tie by equality of the signed kernels. The
compensation is the same term of the proof of Theorem 5.29 [`thm:matched-bulk-flow`] in both presentations.

The one-edge transport keeps the physical mark, signed coefficients,
free subtraction and source-free flow. It uses no new numerical
reserve and preserves the quantifier order of Lemma 5.30 [`lem:source-endpoints-localization`].
-/

end TiltedIsing.Impl.RG
