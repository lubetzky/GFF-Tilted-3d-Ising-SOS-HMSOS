-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationFamily
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPhysicalWitnessTail
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement

/-! # Physical coefficient-RG application clauses

These intermediate statements are derived proof ingredients. They carry sector, height, and marked-tail conclusions
from the general coefficient-RG proposition into the physical-model reductions
(Theorem 5.1 [`thm:coefficient-rg`]). The reductions derive them from the general
proposition and the relevant model application.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The prescribed-sector limit, mixing, diagonal height second moment, and joint finite-test GFF
limit on one law (Theorem 5.1 [`thm:coefficient-rg`]; Corollary 5.57 [`cor:height-covariance-limit`], and §6.1 [`sec:quantitative-coordinate-change`]). -/
def Diagonal (sector : ℝ → ℝ → ℝ → StationaryErgodicLozengeLaw → Prop) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → ∀ᶠ β : ℝ in atTop,
    ∃ ν, sector β x y ν ∧ HmsosMixingLozengeLaw ν ∧
      HmsosDiagonalHeightSecondMoment ν ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ L : Plane ≃ₗ[ℝ] Plane,
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ L

/-- Temperature-indexed image measures on the physical tori (§6.5.1 [`sec:interface-rooting`]; §6.6.4 [`sec:ising-rg-application`]). -/
abbrev Image := ℝ → ∀ {n a b : ℕ+}, 3 ≤ (n : ℕ) →
  Measure (RootingVolumeTorusTiling n a b)

/-- The effective-contact Ising image measure with the raw bubble-free weights (§6.6.4 [`sec:ising-rg-application`]). -/
noncomputable def bubbleImage : Image := by
  intro β n a b hn
  let mass (M : RootingVolumeTorusTiling n a b) : ℝ≥0∞ :=
    ∑' I : UnboundedBubbleFreeInterface n a b,
      if I.image = matchingSurface (physicalMatchingEquiv n a b M.1) then
        ENNReal.ofReal (Real.exp (-β * ((isingEnergy n I.val : ℝ) - torusArea n a b) +
          (interfaceContactFunctional isingEffectiveInterfaceContactFamily β
            (some (interfaceMatchingSectorOf n a b hn M.1))).U
            (interfacePhysicalContactFaces emptyInterfacePerturbation hn M.1 M.2 I.periodicSurface)))
      else 0
  exact (∑' M, mass M)⁻¹ • Measure.sum (fun M => mass M • Measure.dirac M)

/-- Cylinder convergence of the image law along every admissible winding (Theorem 5.1 [`thm:coefficient-rg`]; §6.5.1 [`sec:interface-rooting`], and §6.6.4 [`sec:ising-rg-application`]). -/
def Sector (P : Image) (β x y : ℝ) (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∀ Θ, IsAdmissibleWinding x y Θ →
    ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceKernelLawV),
      Tendsto (fun n : ℕ+ => if hn : 3 ≤ (n : ℕ) then
        P β (a := (Θ n).1) (b := (Θ n).2) hn
          {M | ∀ i ∈ C, interfaceJointBaseField M i = η i} else 0) atTop
        (𝓝 (interfaceLozengeBaseLaw ν {φ | ∀ i ∈ C, φ i = η i}))

/-- The prescribed-sector six-class witness tail for the image measure (Theorem 5.1 [`thm:coefficient-rg`]; §6.5.1 [`sec:interface-rooting`], and §6.6.4 [`sec:ising-rg-application`]). -/
def Tail (P : Image) : Prop :=
  ∀ K, CompactPositiveSlopes K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
        ((a : ℝ)/(n : ℝ), (b : ℝ)/(n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n a b))
          (s : ℕ), 1 ≤ s →
          ((P β hn) {M | interfaceWitnessEvent (interfaceSixClassFamily emptyInterfacePerturbation)
            β n a b x s (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}).toReal ≤
              C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))

/-- The diagonal limit and prescribed-sector witness tail for a fixed image (Theorem 5.1 [`thm:coefficient-rg`]; §6.5.1 [`sec:interface-rooting`], and §6.6.4 [`sec:ising-rg-application`]). -/
def AtImage (P : Image) : Prop := Diagonal (Sector P) ∧ Tail P

end TiltedIsing.Impl.Transfer.PhysicalRg

end
