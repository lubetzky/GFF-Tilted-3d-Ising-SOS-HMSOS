-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.CompleteHistory
public import TiltedIsing.Impl.Interface.ComponentRestrictedPatch
public import TiltedIsing.Impl.Interface.ExpandedFootprint
public import TiltedIsing.Impl.Tetris.PhaseTreeNodes

/-! # Three-stage histories over an arbitrary period lattice

`lem:interface-perturbed-auxiliary-sorting` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]) defines the
auxiliary histories on a matching sector by "the usual three inverse sorting steps" over the
matching's own period lattice `Γ_M`, and defines the expanded components and the energy "as in"
`prop:interface-perturbed-expanded-footprints`. Following,
`as in` means the identical construction with the lattice as a
parameter. This module copies, field for field, the physical carriers

* `AxisTorusDefect`, `combineAxisDefectFamily`, `twoStepHistory` (`Sos/TwoStepHistory.lean`),
* `CompleteInterfaceHistory` (`Interface/CompleteHistory.lean`),
* the footprint stack `historyFootprint`, `interfaceBaseFootprintComponents`
 (`Interface/HistoryFootprint.lean`, `Interface/BaseComponents.lean`),
* the isolated reconstructions and `interfaceExpandedFootprint`
 (`Interface/ComponentRestrictedPatch.lean`, `Interface/ExpandedFootprint.lean`),

with the physical period map `physicalPeriods n Θ₁ Θ₂` replaced by an arbitrary additive map
`P: Λ →+ Cube` (its range is the period lattice `Γ`), with the two physical admissibility clauses
`∃ M, σ ∈ tiltedConfigs n Θ₁ Θ₂ M` and `IsBubbleFree n Θ₁ Θ₂ M σ` replaced by their lattice-free
forms (`P`-periodicity together with vertical ends, resp. The plane no-bubble test of
`PlaneNoBubble`), and with the energy of a periodic configuration the number of orbits of
disagreeing bonds under `range P`. The recovery statements at `P = physicalPeriods n Θ₁ Θ₂`
are in `InterfacePerturbedAuxiliaryHistoryRecovery.lean`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

section Carriers

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube)

/-- The transverse period lattice in sorting direction `i` of the period map `P`. At
`P = physicalPeriods n Θ₁ Θ₂` it is `(axisPeriodMap n Θ₁ Θ₂ i).range` by definition. -/
abbrev CylAxisPeriods (i : Fin 3) : AddSubgroup Square :=
  ((axisProjection i).comp P).range

/-- The direction-`i` transverse quotient torus of the period map `P`. -/
abbrev CylAxisSquareTorus (i : Fin 3) := Square ⧸ CylAxisPeriods P i

/-- A configuration is `P`-periodic when every period translation fixes it. -/
def CylPeriodic (σ : Cube → Bool) : Prop := ∀ (t : Λ) (c : Cube), σ (c + P t) = σ c

/-- A surface of the cylinder `ℤ³/range P` with prescribed ends: `P`-periodic with vertical ends. -/
def CylSurface (σ : Cube → Bool) : Prop := CylPeriodic P σ ∧ HasVerticalEnds σ

/-- An interface of the cylinder: `P`-periodic and satisfying the plane no-bubble test
(vertical ends, and same-sign `∗`-paths to the corresponding vertical tail). -/
def CylInterface (σ : Cube → Bool) : Prop := CylPeriodic P σ ∧ PlaneNoBubble σ

/-- Star adjacency on the direction-`i` quotient torus, witnessed by adjacent lifted squares. -/
def CylAxisQuotientSqStarAdj (i : Fin 3) (q r : CylAxisSquareTorus P i) : Prop :=
  ∃ x y : Square,
    (QuotientAddGroup.mk x : CylAxisSquareTorus P i) = q ∧
      (QuotientAddGroup.mk y : CylAxisSquareTorus P i) = r ∧ SqStarAdj x y

/-- The lift of a quotient support to the covering transverse plane. -/
def cylAxisSupportLift (i : Fin 3) (D : Set (CylAxisSquareTorus P i)) : Set Square :=
  (QuotientAddGroup.mk : Square → CylAxisSquareTorus P i) ⁻¹' D

/-- Star-connectedness of a support on the quotient torus. -/
def CylAxisQuotientSqStarConnected (i : Fin 3) (D : Set (CylAxisSquareTorus P i)) : Prop :=
  ∀ q r, q ∈ D → r ∈ D →
    Relation.ReflTransGen
      (fun a b => a ∈ D ∧ b ∈ D ∧ CylAxisQuotientSqStarAdj P i a b) q r

/-- A one-step defect over `φ` on the cylinder of `P`; the field `supportLiftEq` identifies every
disagreement fiber with the lift of the (connected) quotient support. -/
structure CylAxisDefect (i : Fin 3) (φ : Cube → Bool) where
  configuration : Cube → Bool
  support : Set (CylAxisSquareTorus P i)
  periodicBubbleFree : CylInterface P configuration
  tetrisImage : tetris i configuration = φ
  supportLiftEq : axisDefectSupport i configuration φ = cylAxisSupportLift P i support
  connected : CylAxisQuotientSqStarConnected P i support

variable {P}

/-- Two defects of a family have disjoint, non-star-adjacent supports. -/
def CylAxisDefectFamilySeparated {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (CylAxisDefect P i φ)) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
    ∀ q ∈ d.support, ∀ r ∈ e.support,
      ¬ (q = r ∨ CylAxisQuotientSqStarAdj P i q r)

variable (P)

/-- The patch combination of a separated family: defect configurations on the lifts of their
supports, the reference elsewhere. -/
def combineCylAxisDefectFamily (i : Fin 3) (φ : Cube → Bool)
    (D : Finset (CylAxisDefect P i φ)) (hD : CylAxisDefectFamilySeparated D)
    (c : Cube) : Bool := by
  classical
  let q : CylAxisSquareTorus P i := QuotientAddGroup.mk (axisPlanePoint i c)
  by_cases h : ∃ d, d ∈ D ∧ q ∈ d.support
  · have hUnique : ∃! d, d ∈ D ∧ q ∈ d.support := by
      rcases h with ⟨d, hd, hq⟩
      refine ⟨d, ⟨hd, hq⟩, ?_⟩
      intro e he
      by_contra hne
      exact (hD d hd e he.1 (Ne.symm hne) q hq q he.2) (Or.inl rfl)
    exact (Classical.choose hUnique).configuration c
  · exact φ c

/-- A two-step history over a monotone reference `φ` of the cylinder (outer defects in direction
`0`, inner defects in direction `1`), copying `twoStepHistory`. The fields `outerTetris`,
`innerTetris` are the sorting-image conditions `tetris i σ = ·` of the physical carrier, or the
identity step (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "a step with `N_i(M)=0` is required to be the identity"); the
sorting map has no meaning along a direction without fibre ends, so the identity alternative is
needed for the sectors with an inactive direction. At the physical lattice the two alternatives
both imply the sorting condition (`twoStepHistoryCylEquiv`). -/
structure CylTwoStepHistory (φ : Cube → Bool) (hφMonotone : IsMonotoneSurface φ) where
  outerDefects : Finset (CylAxisDefect P 0 φ)
  outerSupportsNonempty : ∀ d ∈ outerDefects, d.support.Nonempty
  outerSeparated : CylAxisDefectFamilySeparated outerDefects
  intermediate : Cube → Bool
  intermediatePeriodic : CylSurface P intermediate
  intermediateHmsos : IsHMSOSSurface intermediate
  intermediateIsPatch : intermediate =
    combineCylAxisDefectFamily P 0 φ outerDefects outerSeparated
  outerTetris : tetris 0 intermediate = φ ∨ intermediate = φ
  innerDefects : Finset (CylAxisDefect P 1 intermediate)
  innerSupportsNonempty : ∀ d ∈ innerDefects, d.support.Nonempty
  innerSeparated : CylAxisDefectFamilySeparated innerDefects
  finalSurface : Cube → Bool
  finalPeriodic : CylSurface P finalSurface
  finalSos : IsSosInputSurface finalSurface
  finalIsPatch : finalSurface =
    combineCylAxisDefectFamily P 1 intermediate innerDefects innerSeparated
  innerTetris : tetris 1 finalSurface = intermediate ∨ finalSurface = intermediate

/-- A complete three-stage history on the cylinder of `P`, copying `CompleteInterfaceHistory`. -/
structure CylCompleteHistory (φ : Cube → Bool) (hφ : IsMonotoneSurface φ) where
  lower : CylTwoStepHistory P φ hφ
  verticalDefects : Finset (CylAxisDefect P 2 lower.finalSurface)
  verticalNonempty : ∀ d ∈ verticalDefects, d.support.Nonempty
  verticalSeparated : CylAxisDefectFamilySeparated verticalDefects
  interface : Cube → Bool
  interfaceAdmissible : CylInterface P interface
  interfaceIsPatch : interface = combineCylAxisDefectFamily P 2
    lower.finalSurface verticalDefects verticalSeparated
  verticalTetris : tetris 2 interface = lower.finalSurface

/-- The Ising energy of a configuration on the cylinder of `P`: the number of orbits under
translation by `range P` of disagreeing nearest-neighbour bonds (`isingEnergy` of the source,
with the fundamental box `[0,n)²` replaced by a quotient by the period lattice). -/
def cylEnergy (σ : Cube → Bool) : ℕ :=
  Set.ncard ((fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
    {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)})

variable {P}

/-- The excess `E(𝒳)` of a complete history: energy of the interface minus that of the reference
(`CompleteInterfaceHistory.excess` on the cylinder of `P`). -/
def CylCompleteHistory.excess {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    (X : CylCompleteHistory P φ hφ) : ℝ :=
  (cylEnergy P X.interface : ℝ) - cylEnergy P φ

/-- The excess of the lower two-step history. -/
def CylTwoStepHistory.excess {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    (h : CylTwoStepHistory P φ hφ) : ℝ :=
  ((cylEnergy P h.intermediate : ℝ) - cylEnergy P φ) +
    ((cylEnergy P h.finalSurface : ℝ) - cylEnergy P h.intermediate)

theorem CylCompleteHistory.excess_eq_stages {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    (X : CylCompleteHistory P φ hφ) :
    X.excess = X.lower.excess +
      ((cylEnergy P X.interface : ℝ) - cylEnergy P X.lower.finalSurface) := by
  unfold CylCompleteHistory.excess CylTwoStepHistory.excess
  ring

end Carriers

end
end TiltedIsing.Impl.Interface
end
