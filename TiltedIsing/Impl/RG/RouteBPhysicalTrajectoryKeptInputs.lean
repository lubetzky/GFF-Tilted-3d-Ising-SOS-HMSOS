-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueSectors
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneSuccessorSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuadratic

/-! # Remaining trajectory-side inputs of the n = 1 and n = 0 sectors (statements only)

Every definition is a `Prop`, the verbatim hypothesis of a downstream lemma on the kept tables at
depth `j`; the trajectory is to supply them in one go.  No proofs. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- Input (i): the `κ₁`-weighted raw-cut mass for `m` marks (one mark: `m = 1`; ordinary
cuts: `m = 0`, where `RouteBAllocatedCut 0 ≃ Σ r, FiniteWindowGroupedCutIndex r`).  This is the
internal `hAll` of `keptRawFibrePrice_of_activity` with `κ = 0` replaced by `κ₁ > 0`.
Consumers: `variation_secondMoment_of_steinerMass` (finite variation and second moments per cut),
the row-fibre mass `hMass` of `routeB_receiverAction_hasSum_of_signedCutFibres`
(via `receiverTrimFamily_mass_le`), and `markedContacts_summable_of_priceOne`'s trim branches. -/
@[expose] noncomputable def RouteBKeptWeightedRawCutMass (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (U : SelectedPlaneWords) (m : ℕ) : Prop :=
  ∃ κ₁ a : ℝ, 0 < κ₁ ∧ 0 < a ∧ ∀ col : Fin m → Fin 3,
    nativeJetPlaneFamilyMass (fun p : RouteBAllocatedCut m => (routeBPhysicalCutLabel col p).1)
      κ₁ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions
        (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
      (routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U) < ⊤

/-- Input (i), one mark.  Consumer: the unary sector `RouteBKeptUnaryRowSumActionStatement`
(`routeB_receiverAction_hasSum_of_signedCutFibres` hypothesis `hMass`, second moments for
`unaryCut_branches_alt`).  Needs `1 ≤ M`. -/
@[expose] noncomputable def RouteBKeptWeightedRawCutMassOne (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (U : SelectedPlaneWords) : Prop :=
  1 ≤ M → RouteBKeptWeightedRawCutMass D g j U 1

/-- Input (ii): the weighted ordinary (`n = 0`) raw-cut mass, over the ordinary cuts
`finiteWindowGroupedOrdinaryCutAt` indexed by `Σ r, FiniteWindowGroupedCutIndex r` at the
ordinary plane geometry `nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)`.
Consumers: the ordinary grouped read (`packet9RouteB_ordinaryCutLocal_eq_quadraticContacts`
integrability hypothesis `hm` via second moments) and the row mass of the ordinary trim rows. -/
@[expose] noncomputable def RouteBKeptWeightedOrdinaryCutMass (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∃ κ₁ a : ℝ, 0 < κ₁ ∧ 0 < a ∧
    nativeJetPlaneFamilyMass
      (fun q : Σ r, FiniteWindowGroupedCutIndex r => (finiteWindowGroupedCut q.2.1 q.2.2).degree)
      κ₁ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun q => (finiteWindowGroupedCut q.2.1 q.2.2).directions
        (fun k => selectedPlaneDirections ∘ (q.2.1 k).2))
      (fun q => finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U q.2) < ⊤

/-- Input (iii a): flavour neutrality of the ordinary cuts at the plane geometry (every cut is
neutral or vanishes).  Consumer: hypothesis `hNeutral` of
`packet9RouteB_ordinaryCutLocal_eq_quadraticContacts` and of its quartic analogue. -/
@[expose] noncomputable def RouteBKeptOrdinaryNeutral (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ q : Σ r, FiniteWindowGroupedCutIndex r,
    PlaneFlavourNeutral D (finiteWindowGroupedCut q.2.1 q.2.2).colors ∨
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2 = 0

/-- Input (iii b): quartic contact read of the degree-four ordinary cuts, the analogue for
`nativePositionQuarticContactSign` of `packet9RouteB_ordinaryCutLocal_eq_quadraticContacts`
(restored quartic contact amplitude `finiteWindowGroupedPlaneOrdinaryContact` at the labels
`.inr β`, alternated over `Perm (Fin 4)`; derivative lists of the quartic labels are empty).
Consumer: the local part of the ordinary sector at degree `4`. -/
@[expose] noncomputable def RouteBKeptOrdinaryQuarticContactRead (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ (q : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane), ∑ k, μ k = 0 →
    packet9RouteB_ordinaryCutLocal D g j U q
      (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) =
      ∑ β : Fin 4 → Bool × Bool,
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U (.inr β) q *
        (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
          ((if β = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 4, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (μ (.inl (π k))) []))

/-- Input (iii c): the restored ordinary contacts are summable over the ordinary cuts, for every
local label.  Consumer: `tsum` of the contacts inside the restored seed `a` of
`RouteBKeptOrdinaryStep` (it commutes with the alternation as in
`diracWeights_alternated_eq_of_hasSum`). -/
@[expose] noncomputable def RouteBKeptOrdinaryContactsSummable (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ lab : NativePositionLocalLabel 0,
    Summable (fun p : Σ r, FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U lab p)

/-- Input (iv): plane-`(j+1)` kernel and symbol data for the ordinary step from `Y` to `Y'`, the
verbatim `hMass`, `hW`, `hL`, `hTrim`, `hContact` of
`StagedOrdinaryGroupedPlaneStep.symbolInv_of_trim_and_contacts` (for the step of
`RouteBKeptOrdinaryStep`, restored seed `a` as there), for the coefficient sequence `c` and
kernel size data `κK ρK`.  The trajectory carries no jet kernel at present.
Consumer: `symbolInv_of_trim_and_contacts`, then
`packet9RouteB_ordinaryIncoming_conserved_of_symbolInv_and_groupedRead`. -/
@[expose] noncomputable def RouteBKeptOrdinarySymbolData (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (Y : SelectedPlaneWords) (κ ρ κK ρK : ℝ) (c : ℕ → ℂ) : Prop :=
  let X := finiteWindowOrdinaryAsPlaneWords (fun q => Y q.1 0 q.2.1 q.2.2)
  let z := nativeStepRatio D (g : ℂ)
  let ζ := 1 + z (j+1)
  let a := fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) ζ j X l p) -
      finiteWindowKineticContacts (z (j+1)) 0 l
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let f (p : I) := (K p).degree
  let col (p : I) := (K p).colors
  let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let Yc (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) X p.2
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
  let dirs : ∀ p : S, Fin (degree p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let row : ∀ p : S, VM (degree p) 0
    | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Yc b
    | .inr l => VectorMeasure.dirac 0 (a l)
  let R := stagedScale (j+1)
  nativeJetPlaneFamilyMass degree κ ρ R R dirs row < ⊤ ∧
  ∃ W L : JetKernel D.shell.p,
    W.FiniteAt κK ρK (infraredScale D.shell (j+1)) ∧ L.FiniteAt κK ρK (infraredScale D.shell (j+1)) ∧
    PlaneLeafSymbolInv D (fun p : TrimLabel f d trim => f p.1) (fun p => col p.1)
      (trimDirs f d trim) (trimRows f d Yc trim ζ) (j+1) c W ∧
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (fun l => VectorMeasure.dirac 0 (a l)) (j+1) c L

/-- Input (v): finite variation of the plane table at every one-input-free entry,
`IsFiniteMeasure (U f 0 β Fin.elim0).variation` (hypothesis `hB` of
`packet9RouteB_ordinaryIncoming_conserved_of_symbolInv_and_groupedRead`, at the table
`U = V` of the row-sum table). -/
@[expose] def RouteBKeptTableFiniteVariation (U : SelectedPlaneWords) : Prop :=
  ∀ (n : ℕ) (β : ReceiverLegs (n+2)), IsFiniteMeasure (U (n+2) 0 β Fin.elim0).variation

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
