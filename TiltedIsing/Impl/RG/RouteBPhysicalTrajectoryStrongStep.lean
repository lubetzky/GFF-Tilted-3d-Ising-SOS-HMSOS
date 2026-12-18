-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryStrongBand
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationAlternated
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationCoupling

/-! # The strong step: statement

`RouteBLeafComparison` is the strong conserved action for an arbitrary table `X` in place of the
coupled physical words, `routeB_strong_iff_leafComparison` identifies the two. The grouped Wick
leaf table of a vertex-input table is `RouteBGroupedLeafTable`, and `RouteBGroupedWickStep` is the
statement of the step: leaf comparison at depth `j` for vertex inputs passes to the
grouped successors (prepared at depth `j+1`) at depth `j+1`. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The leaf comparison at depth `j` between a vertex-input table `X` (flipped and alternated)
and a receiving table `R` (projected). -/
@[expose] noncomputable def RouteBLeafComparison (D : AdaptedInfraredCutoffData) (j M : ℕ)
    (X R : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 →
      (n = 0 → f = 2 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
      routeBOrderedSeedLeaf D (routeBReceiverAlternated (routeBFlipWords X)) co α μ =
        (-1 : ℂ)^n * routeBOrderedSeedLeaf D
          (fun _ _ β co => routeB_projectedReceivingWord R β co) co α μ

/-- The strong conserved action is the leaf comparison for the coupled physical words. -/
theorem routeB_strong_iff_leafComparison (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (c : Fin 3 → Fin 2 → ℂ) (Y R : SelectedPlaneWords) :
    RouteBStrongConservedExteriorAction D g j M c Y R ↔
      RouteBLeafComparison D j M (routeBScalarCoupledWords Y (packet9ChiralityTransport D c)) R := by
  have hCoupled : routeBReceiverAlternated (routeBFlipWords
      (routeBScalarCoupledWords Y (packet9ChiralityTransport D c))) =
      routeBConservedLeafWords D c Y :=
    (routeB_receiverAlternated_coupledWords (routeBFlipWords Y) (packet9ChiralityTransport D c))
  unfold RouteBStrongConservedExteriorAction RouteBLeafComparison
  rw [hCoupled]

/-- The grouped Wick term of one selected shape with retained legs `β`: the summand of the
localized receiver successor, without the outgoing divisor. -/
@[expose] noncomputable def routeBGroupedWickTerm (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (B : SelectedPlaneWords) {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3)
    (p : Slots f n → Plane) (d : SelectedPlaneShape (m := n) β) : ℂ :=
  (∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
    (p (.inl i)) (selectedPlaneDirections (β i))) *
    (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
      ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
        (selectedPlaneVertexInput d B col) p σ))

/-- `V` is the grouped successor table of the vertex inputs `B` at depth `j`: at conserving
momenta its leaves are the sums of the grouped Wick terms over the selected shapes. -/
@[expose] noncomputable def RouteBGroupedLeafTable (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j M : ℕ) (B V : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, 2 ≤ f → Even f → n ≤ M → ∀ (β : ReceiverLegs f) (col : Fin n → Fin 3)
    (p : Slots f n → Plane), ∑ a, p a = 0 →
    HasSum (fun d : SelectedPlaneShape (m := n) β => routeBGroupedWickTerm D g j B β col p d)
      (receiverLeaf D (V f n β col) (selectedPlaneDirections ∘ β) p)

/-- The step: the leaf comparison of vertex-input tables at depth `j` passes to their grouped
successors, prepared at depth `j+1`, at depth `j+1`. -/
@[expose] noncomputable def RouteBGroupedWickStep (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j M : ℕ) (X B VX VB : SelectedPlaneWords) : Prop :=
  RouteBLeafComparison D j M X B → RouteBGroupedLeafTable D g j M X VX →
    RouteBGroupedLeafTable D g j M B VB →
    RouteBLeafComparison D (j+1) M (prepared D g (j+1) VX) (prepared D g (j+1) VB)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
