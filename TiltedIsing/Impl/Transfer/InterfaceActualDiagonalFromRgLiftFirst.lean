-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRegimeKernel
public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTailFromRgLiftFirst

/-! # The physical interface GFF assembly with lift-first coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped InterfaceDiscreteMeasurable

/-- Statement (§6.5.1 [`sec:interface-rooting`]).
For the same admissible family and compact slope set as the marked input,
the eventual diagonal sector law at the *limiting* slope has the cylinders
of the physical image. The prescribed sector limit supplies the selected
planar law and includes every admissible winding. -/
def InterfaceRgSectorTransferStatementLiftFirst (families : InterfaceWitnessRgFamilies) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K)
    (hbase : InterfaceWitnessRgBaseFamilyLiftFirst U K (families U K hK)),
    let F := families U K hK
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : β ∈ F.betaRange)
      (θ₁ θ₂ : ℝ) (hθ : (θ₁, θ₂) ∈ K) (L : StationaryErgodicLozengeLaw),
      HmsosMixingLozengeLaw L →
      CoefficientRgPrescribedSectorLocalLimit F hβ θ₁ θ₂ (hbase.slopes hθ) L →
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L

end TiltedIsing.Impl.Transfer
