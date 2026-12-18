-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueCoupling
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryTransfer
public import TiltedIsing.Impl.RG.RouteBCalibrationOrderComparison
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders
import all TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders

/-! # The calibration order comparison from the kept trajectory

FINAL TARGET of the physical-trajectory glue: `RouteBCalibrationOrderComparisonOnMember`, the
premise `∀ j, RouteBCalibrationOrderComparisonAt …` of both consumers, on the words chosen by the
physical producer.  It follows (`routeB_calibrationOrderComparisonOnMember_of_keptGlue`) from the
receiver certificate at every depth and from `RouteBKeptPhysicalGlueOn`, which is the kept
trajectory of `routeB_keptTrajectory_withWitnessesAndPlaneVariation_on_shortLag` together with
the colour-diagonal glue of its consecutive plane tables. -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.RG.Packet3
open scoped ENNReal NNReal SchwartzMap Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The kept trajectory of `RouteBKeptPhysicalLogOrdersWithPlaneVariationOn`, with in addition the
colour-diagonal glue of its consecutive plane tables, given the smallness of the step ratio at
every depth. -/
@[expose] def RouteBKeptPhysicalGlueOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (κ κ' ρ B : ℝ) : Prop :=
  ∀ i (g : ℝ), |g| < d → ∀ cap, 2 ≤ cap →
    let D := packet7C3SelectedChart P i
    ∃ T : RouteBKeptTrajectory D g κ κ' ρ B cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0),
      RouteBKeptSeedRead D g cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) (T.plane 0) ∧
      (∀ j m (hm : 0 < m), m ≤ cap →
        (∑' o : Packet9MarkedOccurrence m,
          (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j (T.plane j) o).variation Set.univ) < ⊤ ∧
        (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
          (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
            ∂(T.plane j f n β col).variation) < ⊤) ∧
        RouteBPhysicalWitnessAt D g (Z i g) j m hm (T.period j) (T.plane j)) ∧
      ∀ M, M ≤ cap → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
        ∀ j, RouteBColourGlueAt D g j M (T.plane j) (T.plane (j+1))

/-- The kept trajectory with glue is a kept trajectory with plane variation. -/
theorem RouteBKeptPhysicalGlueOn.toPlaneVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    {P : VacuumPacketOneMember W support s b} {d : ℝ}
    {Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ} {κ κ' ρ B : ℝ}
    (h : RouteBKeptPhysicalGlueOn P d Z κ κ' ρ B) :
    RouteBKeptPhysicalLogOrdersWithPlaneVariationOn P d Z κ κ' ρ B := by
  intro i g hg cap hcap
  obtain ⟨T, hSeed, hAll, -⟩ := h i g hg cap hcap
  exact ⟨T, hSeed, hAll⟩

/-- FINAL TARGET. On the member `P`, for the words `Y` chosen by the physical producer
`hPhysical`, the calibration order comparison holds at every depth `j`, for every receiver
certificate: a state `T` starting at the pinned reference seed, with the localized receiver rows and
successor at every depth. -/
@[expose] def RouteBCalibrationOrderComparisonOnMember
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersOn P d Z) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d) (m : ℕ)
    (κ₁ ρ₁ C : ℝ) (T Uord : State) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant)^r •
        V f m hf χ α r).variation univ) ≠ ⊤),
    V.PinnedViaUV (packet7C3SelectedChart P i) →
    T 0 = packet9RouteBReferencePlaneSeed (packet7C3SelectedChart P i) g c V hfin →
    (∀ j, RouteBReceiverLocalizedAt (packet7C3SelectedChart P i) g κ₁ ρ₁ C (m+1) T Uord j) →
    ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ) (j : ℕ),
      RouteBCalibrationOrderComparisonAt (packet7C3SelectedChart P i) g j
        (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose T c a k band

/-- The final target from the kept glue (the receiver certificate enters through the hypotheses of
`RouteBCalibrationOrderComparisonOnMember`). -/
theorem routeB_calibrationOrderComparisonOnMember_of_keptGlue
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) (κ κ' ρ B : ℝ)
    (hKept : RouteBKeptPhysicalGlueOn P d Z κ κ' ρ B)
    (hPhysical : RouteBPhysicalLogOrdersOn P d Z) :
    RouteBCalibrationOrderComparisonOnMember P d Z hPhysical := by
  classical
  intro i g hg m κ₁ ρ₁ C T Uord c V hfin hV hT hLoc a k band j
  let D := packet7C3SelectedChart P i
  have hcap : m + 1 ≤ max 2 (m+1) := le_max_right _ _
  obtain ⟨Tk, hSeed, hAll, hGlue⟩ := hKept i g hg (max 2 (m+1)) (le_max_left _ _)
  have hz : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2 := fun j => (hLoc j).1
  have h0 : RouteBStrongConservedExteriorAction D g 0 (m+1) c (Tk.plane 0)
      (prepared D g 0 (T 0)) := routeB_strongConservedExteriorAction_zero_of_pinnedSeed D g c V hV hfin (Tk.plane 0) T
    hT (m := m) hSeed.1 (fun f n he hf hn hnm c' hc' β col =>
      hSeed.2 V hfin hV c' hc' f n β col he hf hn (hnm.trans hcap))
  have hStrong : ∀ j, RouteBStrongConservedExteriorAction D g j (m+1) c (Tk.plane j)
      (prepared D g j (T j)) := routeB_strongAction_allDepths D g κ₁ ρ₁ C (m+1) c (fun j => Tk.plane j) T Uord
    hLoc h0 (fun j => routeBPhysicalGlueAt_of_colourGlue D g c j (m+1) (hz j)
      (hGlue (m+1) hcap hz j))
  have hWitness := (hAll j (m+1) (Nat.succ_pos m) hcap).2.2
  let J : Fin (m+1) → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun l ω =>
    packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
  let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
  dsimp only [RouteBCalibrationOrderComparisonAt]
  intro hJ n hn
  refine (routeB_physicalProducer_order_eq_of_witness P d Z hPhysical i g hg j (m+1)
    (Nat.succ_pos m) (Tk.period j) (Tk.plane j) hWitness J band hJ n).trans ?_
  obtain ⟨-, -, -, -, -, hPlane, -⟩ := hLoc j
  have hSum : Summable (routeBMarkedTestedPlaneHistory D g anchor J j (Tk.plane j)) :=
    (summable_testedPlaneHistory D g anchor J hJ j (Tk.plane j)
      (hAll j (m+1) (Nat.succ_pos m) hcap).1).of_norm
  have key := routeB_calibrationOrderComparison_of_conservedExteriorAction D g j (hz j) le_rfl
    (Tk.plane j) T c a k band (routeBConservedExteriorAction_of_strong D g j (m+1) c _ _ (hStrong j))
    hSum
    (fun shape ω => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (Tk.plane j) shape (packet9MarkedChiralityColour ∘ ω))
    (fun shape col => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (routeBReceiverAlternated (prepared D g j (T j))) shape col)
    (hPlane m rfl a k).2
  exact key hJ n hn

/-- What remains for the canonical member: the ShortLag producer carries the glue on the kept
trajectory of `routeB_keptTrajectory_withWitnessesAndPlaneVariation_on_shortLag`. -/
@[expose] def RouteBKeptGlueOnShortLagStatement
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) : Prop :=
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  let hε : 0 < ε := by dsimp [ε]; positivity
  let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let hSelected (F : Family) (hF : Admissible F) :=
    packet8_shortLagSelected_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
  ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
  let sel := (hSelected F hF).choose.hRun.selection
  ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧
    ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalGlueOn sel.P d Z κ κ' ρ B

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
