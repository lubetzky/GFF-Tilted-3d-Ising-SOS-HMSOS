-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSpectralInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs
import Mathlib.Tactic

/-! # The selector inputs on one long-native joint datum -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable
noncomputable local instance selectedInputsOrbitDecidableEq (T : RGTorusShape) :
    DecidableEq (RGTorusEdgeOrbit T) :=
  Classical.decEq _

local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The three selector contracts expose the exact chart, determinant and site mass, the torus
floor, and the spectral mass needed by the long-native Markov package. -/
theorem uvSectionLongNativeMarkovCore_of_threeContracts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (η Msite siteRate Bsite : ℝ) (Nsite : ℕ)
    (hSite : UVSectionLongNativeSiteBudget d η Msite siteRate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hChart : UVSectionLongNativeChartCaps d) :
    ∃ chart : ∀ p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)], Bool →
        TorusFirstTreesInputChart (torusFirstTreesInputPattern p),
      (∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
        ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0) ∧
      (∀ x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        (∑' p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)],
          if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
            ENNReal.ofReal (Real.exp (siteRate * vacuumTorusInputSize p)) *
              ENNReal.ofReal
                (uvUnaryTorusPatchActivity d.Q d.hT (P.K d.i).weights d.G.twist η Msite chart p)
          else 0) ≤
          ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) ∧
      Nsite ≤ d.T.scale ∧
      (∃ Mfast : ℝ, 0 < Mfast ∧
        let V := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
        let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice d.T) ℂ
        let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
        V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ Mfast) ∧
      (∃ I E₀ : ℝ, 0 < I ∧ 0 < E₀ ∧
        ‖(P.O d.i d.y).A.symm.toContinuousLinearMap‖ ≤ I ∧
        (∀ q, ‖iteratedFDeriv ℝ 2 (P.O d.i d.y).shell.D q‖ ≤ E₀) ∧
        E₀ * (2 * I)^2 * (P.O d.i d.y).shell.dStar.val ≤ 1/8 ∧
        (1 + 4 * I) * (P.O d.i d.y).shell.dStar.val ≤ 1/16 ∧
        (∀ i, ‖physicalTorusUVJetFactor d.G d.frame (P.O d.i d.y) 0 i - 1‖ ≤ 1/2) ∧
        ∀ j i, physicalTorusUVJetFactor d.G d.frame (P.O d.i d.y) j i ≠ 0) := by
  rcases hSite with ⟨chart, hdet, hsite⟩
  have hTscale := uvSectionLongNativeSeedFloor_torusScale d hSeed
  obtain ⟨I, E₀, hI, hE₀, hmap, hderiv, hcapD, hcapJ, hjet, hjetNonzero⟩ :=
    uvSectionLongNativeChartBounds_of_caps d hChart
  obtain ⟨Mfast, hMfast, hspec⟩ :=
    uvSectionLongNativeFastSample_spectralMass_of_chartCaps d hChart
  exact ⟨chart, hdet, hsite, hTscale, ⟨Mfast, hMfast, hspec⟩,
    ⟨I, E₀, hI, hE₀, hmap, hderiv, hcapD, hcapJ, hjet, hjetNonzero⟩⟩

end TiltedIsing.Impl.RG.Packet3
