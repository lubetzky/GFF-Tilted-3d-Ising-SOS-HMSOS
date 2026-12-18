-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CoefficientRgMarkedEnvelopeStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

/-- The temperature-indexed coefficient family and its optional marked collection (Definition 4.3 [`def:rg-admissible`]). -/
structure Family where
  D : TemperatureIndexedFamily (ℝ × ℝ)
  K : Set (ℝ × ℝ)
  range : K ⊆ D.parameterRange
  marks : Option (CoefficientRgMarkedEnvelopeFamily D)

/-- Eventual agreement with one bounded collection of shapes above a temperature-dependent size threshold (Definition 4.3 [`def:rg-admissible`]). -/
def FixedCollection (D : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∃ S : Set RGTorusShape, ∃ C : ℝ, (∀ T ∈ S, rgTorusShapeNorm T ≤ C) ∧
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ T : RGTorusShape, N ≤ (T.scale : ℕ) →
      (T ∈ (D.slice β).tori ↔ T ∈ S)

/-- Admission of compact positive slopes and their diagonal tori (Definition 4.3 [`def:rg-admissible`]). -/
def Admissible (F : Family) : Prop :=
  CompactPositiveSlopes F.K ∧ FixedCollection F.D ∧
    (∀ᶠ β : ℝ in atTop, β ∈ (F.D.slice β).betaRange) ∧
    CoefficientRgContainsDiagonalTori F.D F.K

/-- The prescribed-sector limit and its height limit (Theorem 5.1 [`thm:coefficient-rg`]), with the real-point moment from the covariance corollary (Corollary 5.57 [`cor:height-covariance-limit`]; §6.1 [`sec:quantitative-coordinate-change`]). -/
def SectorHeight (F : Family) : Prop :=
  ∀ x y : ℝ, ∀ hx : (x,y) ∈ F.K, ∀ᶠ β : ℝ in atTop,
    ∃ hb : β ∈ (F.D.slice β).betaRange, ∃ ν : StationaryErgodicLozengeLaw,
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) ν ∧
      HmsosMixingLozengeLaw ν ∧ HmsosDiagonalHeightSecondMoment ν ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ L

open scoped Classical
local instance fintypePerfectEdgeMatching (T : RGTorusShape) : Fintype (RGTorusPerfectEdgeMatching T) :=
  Fintype.ofFinite _

/-- The prescribed-sector bound for the supplied marked collection (Theorem 5.1 [`thm:coefficient-rg`]). -/
def WitnessTail (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
    ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ n a b : ℕ+, N ≤ (n : ℕ) →
    ∀ hx : ((a : ℝ)/n,(b : ℝ)/n) ∈ F.K, ∀ hd : (n,a,b) ∈ (F.D.slice β).diagonalTori,
      let D := F.D.slice β
      let T := coefficientRgSelectedDiagonalTorus D n a b hd
      let ht := coefficientRgSelectedDiagonalTorus_mem D n a b hd
      let hξ := coefficientRgSlopeMemSlice F.range hx β
      let k := coefficientRgDiagonalCounts n a b
      ∃ hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k,
        ∀ z s, 1 ≤ s →
          coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T ht k hk)
            (coefficientRgEnvelopeMarkedTailEvent (m.slice β) hb hξ T ht z s) ≤
              C * Real.exp (-c * max (s : ℝ) (D.fatSize β))

/-- The sector and height conclusions, and the tail bound for any supplied marked collection (Theorem 5.1 [`thm:coefficient-rg`]; Corollary 5.57 [`cor:height-covariance-limit`]). -/
def Conclusions (F : Family) : Prop :=
  SectorHeight F ∧ ∀ m, F.marks = some m → WitnessTail F m

/-- ASSUMED, not proved. The general admissible-family proposition (Theorem 5.1 [`thm:coefficient-rg`] and covariance corollary Corollary 5.57 [`cor:height-covariance-limit`]). -/
def CoefficientRgTheorem : Prop := ∀ F, Admissible F → Conclusions F

end
end TiltedIsing.Impl.RG.Weak51
end
