-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReadInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedZeroImageRead
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ProjectedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
/-- Enumerate the source anchors in the quotient used by the stopped chart. -/
@[expose] noncomputable def stoppedSourceSites (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) : Fin (Fintype.card E) → (ℤ × ℤ) ⧸ Γ[T] :=
  (fun e : E => torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm

/-- The signed planar shell-zero chart restricted to zero relative source
image, with half-scale conversion and alternation at the native entry. -/
@[expose] noncomputable def stoppedZeroImageChartAtWeight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (weights : LiquidHoneycombWeights) {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) : SourcedJetChart Γ[p.T] :=
  let O := S.P.O p.i p.y
  let s := O.shell.dStar.val
  let H (m : ℕ) (e : Fin (m+1) → E) :=
    Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (v : VacuumPlanarTuple p.T (Subtype.val ∘ e) owner),
      {h : UVPlaneFastTupleHistory v.val.1 // 2 ≤ h.degree}
  let row (i : PhysicalT3RootedSourceIndex E H) :=
    physicalFieldBarePlanarSmoothChart (F.D.slice β) β p.ξ.val weights
      p.G p.frame O (Subtype.val ∘ i.2.1) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val
      (Nat.sub_add_cancel i.2.2.2.2.2.property) (stoppedSourceSites p.T E) κ ρ s hρ O.shell.dStar.property
  let keep : Set (PhysicalT3RootedSourceIndex E H) := {i | i.2.2.2.2.1.val.2 = 0}
  sourcedJetChartAlternating Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ (s/2) hρ
    (half_pos O.shell.dStar.property)
    (sourcedJetHalfCarry Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ s hκ hρ O.shell.dStar.property
      (∑' i : keep, physicalT3RootedSourceTerm row X i.val))

/-- The zero-image restart of the selected planar cutoff. -/
@[expose] noncomputable def S8SelectorPoint.stoppedZeroImageChart
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) : SourcedJetChart Γ[p.T] :=
  stoppedZeroImageChartAtWeight p (S.P.cut p.i).cutoff.weights X κ ρ hκ hρ

/-- The winding disc supplies the smooth planar mass. Intersect it with the
ordered word disc to identify the projected zero-image and running initial
polynomials on the selected point. -/
theorem s8Stopped_projectedOrigin_of_winding_and_scaleCaps_and_markedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hChartScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
      S.support.val pressure.val S.support.property hShort.pressure_pos).choose)
    (hBareScale : S.s.val ≤ (physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
      F W hL hP S.support.property).choose)
    (hProductionScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
      F W hL hP S.support.property).choose)
    {σ : NNReal} (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree σ ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (c : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
      (X : CoefficientRgFiniteSource E), ‖X‖ ≤ 1 / (2 * L * ((E.card : ℝ) + 1)) →
    let T := p.toNativeTrajectory hm c
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let s := O.shell.dStar.val
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    ∀ (rUV : ℝ) (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord)
      {κ ρ w C Bw : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ),
    ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ ρ s w C Bw hκ hρ O.shell.dStar.property →
    ∀ initial : SourcedJetChart Γ[p.T],
    sourcedJetChartDecode Γ[p.T] (stoppedSourceSites p.T E) 2 κ ρ (s/2) initial = (fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ[p.T] (z i, 0))) *
        planarSourcedPeriodization Γ[p.T] (fun _ a i => (χ (a i)).compAddMonoidHom (torusFirstStepModePeriodLattice p.T).subtype)
          (fun n => T.sourceField X (n + 2)) n a z) →
    let read := (ExteriorAlgebra.map (p.G.projection T.native 0)).toLinearMap.comp
      (sourcedJetChartPolynomial Γ[p.T] (stoppedSourceSites p.T E) κ ρ (s/2) (2 * p.G.modes)
        (fun a z => physicalT3SiteGenerator p.G A (a,z)))
    read (p.stoppedZeroImageChart X κ ρ hκ hρ) = read initial := by
  obtain ⟨L, hLPos, hInputs⟩ := s8Stopped_zeroImageReadInputs_of_scaleCaps_and_markedBudget
    S hW hL hP hShort hG hChartScale hBareScale hProductionScale hσ hB hMarked
  refine ⟨L, hLPos, ?_⟩
  filter_upwards [hInputs] with β hInputs
  intro Nseed p hm c E X hX T O A s χ rUV o κ ρ w C Bw hκ hρ hDisc hWind
    initial hDecode read
  obtain ⟨hWord, hImage⟩ := hInputs p hm c X hX
  have hWeight : (S.P.cut p.i).cutoff.weights = (S.P.K p.i).weights := by
    rw [S.P.cut_eq p.i, S.P.weight_eq p.i]
    rfl
  obtain ⟨_, hBudget, _⟩ := hWind
  let H (m : ℕ) (e : Fin (m+1) → E) :=
    Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (v : VacuumPlanarTuple p.T (Subtype.val ∘ e) owner),
      {h : UVPlaneFastTupleHistory v.val.1 // 2 ≤ h.degree}
  let budget (weights : LiquidHoneycombWeights) :=
    PhysicalT3RootedSourceBudget (1 / (2 * ((E.card : ℝ) + 1) * C))
      (Bw * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (fun e : E => torusFirstStepModeCoordinates e.val.1))))
      (fun i : PhysicalT3RootedSourceIndex E H =>
        physicalFieldBarePlanarSmoothChart (F.D.slice β) β p.ξ.val weights p.G p.frame O
          (Subtype.val ∘ i.2.1) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val
          (Nat.sub_add_cancel i.2.2.2.2.2.property) (stoppedSourceSites p.T E) κ ρ s hρ
          O.shell.dStar.property)
  have hBudgetCut : budget (S.P.cut p.i).cutoff.weights := hBudget
  have hBudgetK : budget (S.P.K p.i).weights := Eq.mp (congrArg budget hWeight) hBudgetCut
  have hOrigin := T.zeroImage_projectedRead_eq_runningOrigin_of_production
    p.G p.frame (stoppedSourceSites p.T E) κ ρ s hκ hρ O.shell.dStar.property X hDisc initial
      hBudgetK hWord (fun I hI hEven j => (hImage I hI hEven j).1)
      (fun I hI hEven j => (hImage I hI hEven j).2) rfl hDecode
  have hChart : p.stoppedZeroImageChart X κ ρ hκ hρ =
      stoppedZeroImageChartAtWeight p (S.P.K p.i).weights X κ ρ hκ hρ :=
    congrArg (fun weights => stoppedZeroImageChartAtWeight p weights X κ ρ hκ hρ) hWeight
  exact (congrArg read hChart).trans hOrigin

end TiltedIsing.Impl.RG.Packet3
