-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeStencilInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeMarkovAssembly
import Mathlib.Tactic

/-! # Selected spectral, stencil, site, fast-line, and weighted-leg inputs -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable
noncomputable local instance selectedMarkovOrbitDecidableEq (T : RGTorusShape) :
    DecidableEq (RGTorusEdgeOrbit T) := Classical.decEq _

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The requested site, seed, and chart contracts, together with the separately named stencil
cap and the selected analytic exports, give every spectral, stencil, determinant, site,
fast-line, and weighted-leg input of the connected-order Markov estimate on one joint datum. -/
theorem uvSectionLongNativeSelectedMarkovInputs_of_contracts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (η Msite siteRate Bsite : ℝ) (Nsite : ℕ) (lo : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η)
    (hSite : UVSectionLongNativeSiteBudget d η Msite siteRate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hChart : UVSectionLongNativeChartCaps d)
    (hStencil : UVSectionLongNativeStencilCaps d Nsite lo η hH hlo hη)
    {κline Ci Cg Mline a : ℝ}
    (ha : 0 ≤ a) (hFloor : a ≤ floorRate)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline)
    (hFastData : UVSectionLongNativeFastLineData d κline Ci Cg Mline)
    (hExternal : UVSectionLongNativeExternalRate d)
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap d a) :
    ∃ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)], Bool →
        TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
      (Mspec A₀ Lfast : ℝ) (Bw : ℝ≥0∞),
      let V := (Fintype.card X[d.T] : ℝ)
      let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ Mspec ∧
      V⁻¹ * (∑ χ : χs,
        ‖kasteleynSymbol (P.K d.i).weights
          (torusFirstStepActualModeMomentum d.G.twist χ) * symbol χ - 1‖) ≤ A₀ ∧
      (∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
        ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0) ∧
      (∀ x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        (∑' p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)],
          if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
            ENNReal.ofReal (Real.exp (siteRate * vacuumTorusInputSize p)) *
              ENNReal.ofReal
                (uvUnaryTorusPatchActivity d.Q d.hT (P.K d.i).weights d.G.twist
                  η Msite chart p)
          else 0) ≤
        ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) ∧
      (let f (q : HexCoord ⧸ Γ[d.T]) :=
        (Fintype.card X[d.T] : ℂ)⁻¹ * ∑ χ : χs, symbol χ * χ (-q)
       firstStepTorusWeightedNorm Γ[d.T] (a * Real.sqrt (s.val / 2)) f ≤ Lfast) ∧
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) a (s.val / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ Bw := by
  obtain ⟨chart, hdet, hsite, hsize, ⟨Mcore, hMcore, hspec⟩, _⟩ :=
    uvSectionLongNativeMarkovCore_of_threeContracts d η Msite siteRate Bsite Nsite
      hSite hSeed hChart
  obtain ⟨Mstencil, hMstencil, _, hstencil⟩ :=
    uvSectionLongNativeStencilInput_of_caps d Nsite lo η hH hlo hη hStencil hSeed
  let Lfast := firstStepPlanarWeightedNorm
      ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
      (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
    8 * ((Ci * 4 ^ jetMaxOrder) / (s.val / 2))
  have hfast := uvSectionLongNativeFastLine_of_selectedData d hFastRate hFastData
  obtain ⟨Bw, hBw⟩ := uvSectionLongNativeWeightedLeg_of_selectedCaps d ha hFloor hExternal
    hWeightedRate
  refine ⟨chart, Mcore, (η / 4) ^ 2, Lfast, Bw, ?_⟩
  dsimp only
  exact ⟨hspec, hstencil, hdet, hsite, hfast, hBw⟩

end TiltedIsing.Impl.RG.Packet3
