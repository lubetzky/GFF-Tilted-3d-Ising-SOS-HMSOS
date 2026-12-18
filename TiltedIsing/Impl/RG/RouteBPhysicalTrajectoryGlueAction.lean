-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGroupedStep
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryStrongAction
import all TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves

/-! # The action-level glue of the physical trajectory

The leaf comparison at depth `j` is the equality of exterior actions with the sign `(-1)^n`
(`routeBLeafComparison_iff_action`), so tables with the same action are interchangeable in it.
The receiver certificate `RouteBReceiverSuccessor` gives the grouped table of the receiver
(`routeB_receiverSuccessor_groupedTable`), and the grouped step closes the induction on the
depth (`routeB_strongAction_allDepths`). The physical side enters through the predicate
`RouteBPhysicalGlueAt`. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Two tables have the same exterior action at all conserving momenta of source degree at most
`M`, with the band clause of the leaf comparison at depth `j` on the source-free quadratic
degree. -/
@[expose] noncomputable def RouteBSameActionOnBand (D : AdaptedInfraredCutoffData) (j M : ℕ)
    (A A' : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 →
      (n = 0 → f = 2 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
      receiverAction D A co α μ = receiverAction D A' co α μ

/-- Two tables have the same exterior action at all conserving momenta of source degree at most
`M`. -/
@[expose] noncomputable def RouteBSameAction (D : AdaptedInfraredCutoffData) (M : ℕ)
    (A A' : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 → receiverAction D A co α μ = receiverAction D A' co α μ

/-- The leaf comparison is the signed equality of exterior actions. -/
theorem routeBLeafComparison_iff_action (D : AdaptedInfraredCutoffData) (j M : ℕ)
    (X R : SelectedPlaneWords) :
    RouteBLeafComparison D j M X R ↔
      ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
        ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
          ∑ l, μ l = 0 →
          (n = 0 → f = 2 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
          receiverAction D X co α μ =
            (-1 : ℂ)^n * receiverAction D R co (routeBFlipColours α) μ := by
  have hf (f : ℕ) : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast f.factorial_ne_zero
  constructor
  · intro h f n he hf2 hn co α μ hμ hband
    have h1 := h he hf2 hn co α μ hμ hband
    have hL := routeB_averagedSeedLeaf_eq_action D X co α μ
    have hR : routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord R β co)
        co α μ = (f.factorial : ℂ)⁻¹ * receiverAction D R co (routeBFlipColours α) μ :=
      packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D R co (fun i => (α i).1)
        (fun i => (α i).2) μ (fun _ => complexMeasure_isFiniteMeasure_variation _)
    change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord
      (fun f n β co => X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co) β co) co α μ = _
        at h1
    rw [hL, hR] at h1
    refine mul_left_cancel₀ (inv_ne_zero (hf f)) ?_
    rw [h1]
    ring
  · intro h f n he hf2 hn co α μ hμ hband
    have h1 := h he hf2 hn co α μ hμ hband
    have hL := routeB_averagedSeedLeaf_eq_action D X co α μ
    have hR : routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord R β co)
        co α μ = (f.factorial : ℂ)⁻¹ * receiverAction D R co (routeBFlipColours α) μ :=
      packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D R co (fun i => (α i).1)
        (fun i => (α i).2) μ (fun _ => complexMeasure_isFiniteMeasure_variation _)
    change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord
      (fun f n β co => X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co) β co) co α μ = _
    rw [hL, hR, h1]
    ring

/-- Tables with the same action can be exchanged in the leaf comparison. -/
theorem routeBLeafComparison_congr (D : AdaptedInfraredCutoffData) (j M : ℕ)
    {X X' R R' : SelectedPlaneWords} (hX : RouteBSameActionOnBand D j M X' X)
    (hR : RouteBSameAction D M R R') (h : RouteBLeafComparison D j M X R) :
    RouteBLeafComparison D j M X' R' := by
  rw [routeBLeafComparison_iff_action] at h ⊢
  intro f n he hf2 hn co α μ hμ hband
  rw [hX he hf2 hn co α μ hμ hband, h he hf2 hn co α μ hμ hband,
    hR he hf2 hn co (routeBFlipColours α) μ hμ]

/-- The grouped table of the receiver: the witness of `RouteBReceiverSuccessor` is a grouped
leaf table of the prepared receiving table, and its preparation has the action of the next
state. At positive source degree the tables coincide; at degree zero the certificate's action
conjunct is used. -/
theorem routeB_receiverSuccessor_groupedTable (D : AdaptedInfraredCutoffData) (g : ℝ)
    (M j : ℕ) (B U next : SelectedPlaneWords)
    (hz : (1 + nativeStepRatio D g (j+1)) ≠ 0) (h : RouteBReceiverSuccessor D g M j B U next) :
    ∃ VB, RouteBGroupedLeafTable D g j M B VB ∧
      RouteBSameAction D M (prepared D g (j+1) VB) (prepared D g (j+1) next) := by
  classical
  obtain ⟨W, hW, hV⟩ := h
  refine ⟨W, ?_, ?_⟩
  · intro f n hf he hn β col p hp
    have ha : ((1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) : ℂ) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero hz)
    obtain ⟨_, _, _, _, _, _, hSum, _⟩ := hW f n hf he hn β col
    have h2 := (hSum p hp).mul_left (((1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) : ℂ)⁻¹)
    have e : (((1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) : ℂ)⁻¹) *
        (receiverLeaf D (prepared D g (j+1) W f n β col) (selectedPlaneDirections ∘ β) p -
          receiverLeaf D (selectedP180KineticSubtraction D g (j+1) f n β col)
            (selectedPlaneDirections ∘ β) p) =
        receiverLeaf D (W f n β col) (selectedPlaneDirections ∘ β) p := by
      rw [prepared_eq_add, receiverLeaf_add', receiverLeaf_smul']
      field_simp
      ring
    rw [e] at h2
    refine h2.congr_fun fun d => ?_
    unfold routeBGroupedWickTerm
    exact (inv_mul_cancel_left₀ ha _).symm
  · intro f n he hf hn co α μ hμ
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (hV f hf he co).2 α μ hμ |>.symm
    · have hEq (β : ReceiverLegs f) : next f n β co = W f n β co :=
        (hW f n hf he hn β co).2.2.2.2.2.1 hpos
      unfold receiverAction receiverAlt
      refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
      dsimp only
      have : prepared D g (j+1) next f n β co = prepared D g (j+1) W f n β co := by
        simp only [prepared, hEq]
      rw [this]

/-- The physical glue at depth `j`: the coupled physical table at depth `j` has a grouped leaf
table whose preparation at depth `j+1` has, on the band, the exterior action of the coupled
physical table at depth `j+1`. -/
@[expose] noncomputable def RouteBPhysicalGlueAt (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (j M : ℕ) (Y Y' : SelectedPlaneWords) : Prop :=
  ∃ VX, RouteBGroupedLeafTable D g j M (routeBScalarCoupledWords Y (packet9ChiralityTransport D c)) VX ∧
    RouteBSameActionOnBand D (j+1) M
      (routeBScalarCoupledWords Y' (packet9ChiralityTransport D c)) (prepared D g (j+1) VX)

/-- One step of the induction on the depth. -/
theorem routeB_leafComparison_succ_of_glue (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (hz1 : ‖nativeStepRatio D g (j+1)‖ ≤ 1 / 2)
    (X X' B U next : SelectedPlaneWords) (hL : RouteBLeafComparison D j M X B)
    (hGlue : ∃ VX, RouteBGroupedLeafTable D g j M X VX ∧
      RouteBSameActionOnBand D (j+1) M X' (prepared D g (j+1) VX))
    (hRec : RouteBReceiverSuccessor D g M j B U next) :
    RouteBLeafComparison D (j+1) M X' (prepared D g (j+1) next) := by
  obtain ⟨VX, hX, hXact⟩ := hGlue
  have hne : (1 + nativeStepRatio D g (j+1)) ≠ 0 := by
    intro h0
    have : nativeStepRatio D g (j+1) = -1 := by linear_combination h0
    rw [this] at hz1
    norm_num at hz1
  obtain ⟨VB, hB, hBact⟩ := routeB_receiverSuccessor_groupedTable D g M j B U next hne hRec
  rw [routeBLeafComparison_iff_action]
  intro f n he hf2 hn co α μ hμ hband
  have hstep := (routeBLeafComparison_iff_action D (j+1) M (prepared D g (j+1) VX)
    (prepared D g (j+1) VB)).mp (fun {f n} he hf2 hn co α μ hμ hband =>
      routeBGroupedWickStep_of_smallRatio D g j M hz X B VX VB hL hX hB he hf2 hn co α μ hμ hband)
    he hf2 hn co α μ hμ hband
  rw [hXact he hf2 hn co α μ hμ hband, hstep, hBact he hf2 hn co (routeBFlipColours α) μ hμ]

/-- The strong conserved exterior action at every depth, from the receiver certificate and the
physical glue at every depth. -/
theorem routeB_strongAction_allDepths (D : AdaptedInfraredCutoffData) (g κ ρ C : ℝ) (M : ℕ)
    (c : Fin 3 → Fin 2 → ℂ) (Y : ℕ → SelectedPlaneWords) (T Uord : State)
    (hLoc : ∀ j, RouteBReceiverLocalizedAt D g κ ρ C M T Uord j)
    (h0 : RouteBStrongConservedExteriorAction D g 0 M c (Y 0) (prepared D g 0 (T 0)))
    (hGlue : ∀ j, RouteBPhysicalGlueAt D g c j M (Y j) (Y (j+1))) :
    ∀ j, RouteBStrongConservedExteriorAction D g j M c (Y j) (prepared D g j (T j)) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨hz, -, -, -, -, -, hRec⟩ := hLoc j
    obtain ⟨hz1, -, -, -, -, -, -⟩ := hLoc (j+1)
    rw [routeB_strong_iff_leafComparison] at ih ⊢
    exact routeB_leafComparison_succ_of_glue D g j M hz hz1 _ _ _ _ _ ih (hGlue j) hRec

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
