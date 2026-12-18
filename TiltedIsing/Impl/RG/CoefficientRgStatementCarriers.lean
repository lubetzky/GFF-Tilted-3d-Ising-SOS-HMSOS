-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTorusHeight
public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLaw
public import TiltedIsing.Impl.RG.HmsosRgTorusShape
public import TiltedIsing.Impl.RG.InteractingWitnessCount
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit

/-!
# Reusable carriers for the coefficient-RG statement

The law, height, local Sobolev, covariance, mixing, and marked-witness
carriers in this module reuse the definitions named in the source theorem.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Dimers
open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

local instance coefficientRgCylinderMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The diagonal torus supplied by the admissible family for given positive
periods, Definition 4.3 [`def:rg-admissible`]; Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] noncomputable def coefficientRgSelectedDiagonalTorus
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (n Θ₁ Θ₂ : ℕ+) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) : RGTorusShape :=
  Classical.choose (F.contains_diagonal (n, Θ₁, Θ₂) hdiag)

theorem coefficientRgSelectedDiagonalTorus_mem
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (n Θ₁ Θ₂ : ℕ+) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) :
    coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag ∈ F.tori :=
  (Classical.choose_spec (F.contains_diagonal (n, Θ₁, Θ₂) hdiag)).1

theorem coefficientRgSelectedDiagonalTorus_lattice
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (n Θ₁ Θ₂ : ℕ+) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) :
    rgPeriodLattice
        (coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag).basis =
      diagonalLattice n Θ₁ Θ₂ :=
  (Classical.choose_spec (F.contains_diagonal (n, Θ₁, Θ₂) hdiag)).2.2

/-- The density vector corresponding to the two diagonal winding slopes,
Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgDensity (θ₁ θ₂ : ℝ) : Fin 3 → ℝ
  | 0 => θ₁ / (1 + θ₁ + θ₂)
  | 1 => θ₂ / (1 + θ₁ + θ₂)
  | _ => 1 / (1 + θ₁ + θ₂)

/-- The exact orientation-count vector of the diagonal torus with periods
`(n, Θ₁, Θ₂)`, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgDiagonalCounts (n Θ₁ Θ₂ : ℕ+) : Fin 3 → ℕ :=
  fun i => if i = 0 then (n : ℕ) * (Θ₁ : ℕ)
    else if i = 1 then (n : ℕ) * (Θ₂ : ℕ) else (n : ℕ) * (n : ℕ)

/-- Convergence of the two integer winding slopes to the source density
parameter, Theorem 5.1 [`thm:coefficient-rg`]. -/
def CoefficientRgWindingsConverge (n Θ₁ Θ₂ : ℕ+ → ℕ+)
    (θ₁ θ₂ : ℝ) : Prop :=
  Tendsto (fun k : ℕ+ => ((Θ₁ k : ℕ) : ℝ) / (n k : ℕ)) atTop (𝓝 θ₁) ∧
  Tendsto (fun k : ℕ+ => ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) atTop (𝓝 θ₂)

/-- The rooted height law induced by the exact-sector matching law. The
diagonal lattice equality supplies the small-neighbour injectivity needed to
lift a torus matching to the planar rooted height, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgDiagonalSectorHeightLaw
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M =
        coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    PMF (ℤ × ℤ → ℤ) :=
  (coefficientRgSectorLaw F hβ hξ T hT
    (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk).map fun M =>
      rgTorusPerfectMatchingRootedHeight M (by
        intro v
        have hpos := quotientNeighbor_injective_positive n Θ₁ Θ₂
        rw [← hL] at hpos
        exact hpos v)

/-- The corresponding probability measure on rooted diagonal heights,
using the PMF measure rather than introducing a new normalization, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgDiagonalSectorHeightMeasure
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M =
        coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    Measure (ℤ × ℤ → ℤ) :=
  (coefficientRgDiagonalSectorHeightLaw F hβ hξ n Θ₁ Θ₂ T hT hL hk).toMeasure

/-- The sector height measure on the torus selected by the admissible family
for the prescribed periods, Definition 4.3 [`def:rg-admissible`]; Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgSelectedDiagonalSectorHeightMeasure
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori)
    (hk : ∃ M : RGTorusPerfectEdgeMatching
      (coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag),
        rgTorusPerfectMatchingOrientationCounts M =
          coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    Measure (ℤ × ℤ → ℤ) :=
  coefficientRgDiagonalSectorHeightMeasure F hβ hξ n Θ₁ Θ₂
    (coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag)
    (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
    (coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag) hk

/-- The finite orientation cylinder at a planar edge set, viewed in the
quotient edge-orbit matching carrier. -/
def coefficientRgTorusOrientationCylinder {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (S : Finset HexVertex)
    (η : {v : HexVertex // v ∈ S} → Fin 3) : Prop :=
  ∀ v : {v : HexVertex // v ∈ S},
    rgTorusPerfectMatchingOrientationAt M
      (quotientHex (rgPeriodLattice T.basis) v.1) = η v

/-- Finite event mass of a PMF, evaluated by summing its mass on the event. -/
noncomputable def coefficientRgPMFEventMass {α : Type} [Fintype α]
    (P : PMF α) (E : α → Prop) [DecidablePred E] : ℝ :=
  (∑ a : α, if E a then P a else 0).toReal

/-- Canonical completion probability of a fixed finite orientation cylinder. -/
noncomputable def coefficientRgCanonicalCylinderMass {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T)) (S : Finset HexVertex)
    (η : {v : HexVertex // v ∈ S} → Fin 3) : ℝ := by
  classical
  exact coefficientRgPMFEventMass P
    (fun M => coefficientRgTorusOrientationCylinder M S η)

/-- The canonical infinite-volume law for the interacting completion is a
local limit of the positive finite-volume canonical completion at the chosen
liquid weights. This is the interacting law used in sec:rg; it is distinct
from the frozen free-torus law, §5 [`sec:rg`]. -/
def CoefficientRgCanonicalInfiniteVolumeLaw
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∃ T : ℕ+ → RGTorusShape, ∃ hT : ∀ k, T k ∈ F.tori,
    Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop ∧
    ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
      ∀ (S : Finset HexVertex)
        (η : {v : HexVertex // v ∈ S} → Fin 3),
        Tendsto (fun k : ℕ+ =>
          coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne k)) S η) atTop
          (𝓝 (ν.measure.real {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
            ∀ v : {v : HexVertex // v ∈ S},
              M.val v.1 = η v}))

/-- The compact family of suitable positive liquid weights associated with
a compact set of interior densities. Its image compactness is the source's
fixed compact liquid-weight regime, Theorem 5.1 [`thm:coefficient-rg`]. -/
structure CoefficientRgCompactLiquidWeights (K : Set (ℝ × ℝ)) where
  weight : ∀ θ : ℝ × ℝ, θ ∈ K → LiquidHoneycombWeights
  range_compact : IsCompact
    (Set.range (fun θ : {x : ℝ × ℝ // x ∈ K} =>
      fun i : Fin 3 =>
        if i = 0 then (weight θ.1 θ.2).a
        else if i = 1 then (weight θ.1 θ.2).b
        else (weight θ.1 θ.2).c))

/-- Realification of the matched complex linear differential. The matrix
`AD` is exactly the source convention
`A_D p = (Re L₊(p), Im L₊(p))`, with
`L₊(p)=ℓ₁p₁+ℓ₂p₂`, §5.7.2 [`sec:height-covariance`]. -/
structure CoefficientRgMatchedLinearDispersion where
  ell : Fin 2 → ℂ
  AD : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)
  realification : ∀ p : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
    AD p i = if i = 0 then
      (∑ j : Fin 2, ell j * (p j : ℂ)).re else
      (∑ j : Fin 2, ell j * (p j : ℂ)).im

/-- The marked-collection tail event on the exact finite torus matching
carrier. It uses the optional source condition `it:rg-marked` through
`RGMarkedWitnessBounds`, Definition 4.4 [`def:rg-witness`]; Theorem 5.1 [`thm:coefficient-rg`]. -/
def coefficientRgMarkedTailEvent {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} (marked : RGMarkedWitnessBounds F)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) : Prop :=
  interactingWitnessEvent (marked.marked β ξ T hT) x s M.1

end

end TiltedIsing.Impl.RG

end
