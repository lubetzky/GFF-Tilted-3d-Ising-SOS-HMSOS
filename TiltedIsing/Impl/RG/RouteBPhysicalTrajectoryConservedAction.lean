-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAllocationExit
public import TiltedIsing.Impl.RG.RouteBSelectedConservedHighOrdinarySeed
public import TiltedIsing.Impl.RG.RouteBSelectedScalarConservedAllocation
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryBand
public import TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves
import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileJetRows
import TiltedIsing.Impl.RG.RouteBSelectedScalarConservedAllocation
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationAlternated
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationCoupling
import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders

/-! # The conserved exterior action at depth `j` and the signed allocation

`RouteBConservedExteriorAction D g j M c Y R` is the leaf-level statement of the conserved
predecessor comparison at depth `j`: the jet-summed leaf of the coupled, flipped and alternated
physical words `Y` equals `(-1)^n` times that of the projected receiving words of `R`, for all
even field degrees `f ≥ 2`, source degrees `n ≤ M` and neutral incoming momenta; at source degree
zero only on the neutral shell-`j` band. The band is delivered by the routed-line nonvanishing
guard through `routeB_routedOrdinarySeed_mem_band_depth`. -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference Packet7R1 TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Flip the second flavour bit of every field leg. -/
@[expose] def routeBFlipWords (W : SelectedPlaneWords) : SelectedPlaneWords :=
  fun f n β co => W f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co

/-- The coupled, flipped and alternated physical words entering the leaf comparison. -/
@[expose] noncomputable def routeBConservedLeafWords (D : AdaptedInfraredCutoffData)
    (c : Fin 3 → Fin 2 → ℂ) (Y : SelectedPlaneWords) : SelectedPlaneWords :=
  routeBScalarCoupledWords (routeBReceiverAlternated (routeBFlipWords Y))
    (packet9ChiralityTransport D c)

/-- The neutral-band admissibility of the field legs of a source-free vertex at depth `j`:
a flavour-neutral label word has a conserving lattice lift with the prescribed retained momenta
in the strict shell-`j` band. -/
@[expose] def RouteBLeafBandAdmissible (D : AdaptedInfraredCutoffData) (j : ℕ) {f : ℕ}
    (α : Fin f → Bool × Bool) (q : Fin f → ReferenceSamplingPlane) : Prop :=
  PlaneFlavourNeutral D α →
    ∃ (b : Fin f → Fin 4) (u : Fin f → ℝ × ℝ),
      planeColourOfLabel D ∘ b = α ∧
      (∀ i, planeRetainedMomenta b u (.inl i) = q i) ∧
      (∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) ∧
      (∑ i, infraredPhysicalMomenta D.shell.p b u i) = 0

/-- The conserved exterior-action identity at depth `j`. -/
@[expose] noncomputable def RouteBConservedExteriorAction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (c : Fin 3 → Fin 2 → ℂ)
    (Y R : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 →
      (n = 0 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
      routeBOrderedSeedLeaf D (routeBConservedLeafWords D c Y) co α μ =
        (-1 : ℂ)^n * routeBOrderedSeedLeaf D
          (fun _ _ β co => routeB_projectedReceivingWord R β co) co α μ

/-- The conserved exterior action at depth `j` gives the signed allocation at depth `j`. -/
theorem routeB_scalarSignedProfileAllocation_of_conservedExteriorAction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m M : ℕ} (hM : m + 1 ≤ M)
    (Y : SelectedPlaneWords) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (h : RouteBConservedExteriorAction D g j M c Y (prepared D g j (T j))) :
    RouteBScalarSignedProfileAllocation (m := m) D g j Y T c := by
  classical
  simp only [RouteBScalarSignedProfileAllocation]
  intro key col κ hκ profile
  let R := prepared D g j (T j)
  let coupling := packet9ChiralityTransport D c
  let X := routeBScalarCoupledWords Y coupling
  let Yavg := routeBReceiverAlternated (routeBFlipWords Y)
  let Xavg := routeBReceiverAlternated (routeBFlipWords X)
  have hFlip : routeBFlipWords X = routeBScalarCoupledWords (routeBFlipWords Y) coupling := rfl
  have hCoupled : Xavg = routeBScalarCoupledWords Yavg coupling :=
    (congrArg routeBReceiverAlternated hFlip).trans
      (routeB_receiverAlternated_coupledWords (routeBFlipWords Y) coupling)
  refine (routeB_scalarProfileAllocation_eq_alternated D g j hz key κ hκ profile X col).trans ?_
  change (∑' s : {s : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
    routeBMarkedScalarAllocation s = key}, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ profile
      (selectedPlaneVertexInput s.val Xavg col) σ) = _
  rw [hCoupled]
  apply routeB_scalarProfileAllocation_eq_of_signedJetRows D g j key κ profile Yavg R c col
  intro z σ
  let s := z.val.val
  apply routeB_scalarProfileJetRow_eq_of_conservedPredecessors D g j hz s κ profile Yavg R c col σ hκ
  intro hc hm G p P k hLine v μ hμ
  let α (l : Fin (s.fields v)) := (s.legs v l).1
  let colour (i : Fin (s.sources v)) := col (s.sourceSlots.symm ⟨v,i⟩)
  change routeBOrderedSeedLeaf D (routeBScalarCoupledWords Yavg coupling) colour α μ =
    (-1 : ℂ)^(s.sources v) * routeBOrderedSeedLeaf D
      (fun _ _ β co => routeB_projectedReceivingWord R β co) colour α μ
  have he := s.fields_even v
  have hf : 2 ≤ s.fields v := by
    obtain ⟨b, hb⟩ := he
    have hpos := s.fields_positive v
    omega
  have hslots : s.sources v ≤ m+1 := by
    have hinj := s.sourceSlots.symm.injective.comp
      (show Function.Injective (fun i : Fin (s.sources v) => (⟨v,i⟩ : Σ v, Fin (s.sources v))) by
        intro i l h
        cases h
        rfl)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  refine h he hf (hslots.trans hM) colour α μ hμ ?_
  intro hn₀ hα
  exact ⟨labelOfColour D ∘ α,
    fun i => jetLabelSign (labelOfColour D (α i)) • referenceWickAngularMomentum (μ (.inl i)),
    routeB_routedOrdinarySeed_mem_band_depth D g j s.pick s.sourceSlots σ (p k) κ
      (selectedPlaneBlackColour s) v hn₀ α hα hLine hμ⟩

/-- The conserved exterior action at depth `j` gives the order-total comparison of
`RouteBCalibrationOrderComparisonAt` (unfolded) at depth `j`. -/
theorem routeB_calibrationOrderComparison_of_conservedExteriorAction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m M : ℕ} (hM : m + 1 ≤ M)
    (Y : SelectedPlaneWords) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ)
    (h : RouteBConservedExteriorAction D g j M c Y (prepared D g j (T j))) :
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
    let tested := routeBTestedPlaneOccurrence D g j U a k
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    Summable (routeBMarkedTestedPlaneHistory D g anchor J j Y) →
    (∀ (s : Shape) ω, routeBReceiverHistoryIntegrable D g j Y s
      (packet9MarkedChiralityColour ∘ ω)) →
    (∀ (s : Shape) col, routeBReceiverHistoryIntegrable D g j U s col) →
    Summable (fun o => ‖tested o‖) →
    Packet9FourierSupportedIn band J →
      ∀ n, 0 < n → routeBMarkedTestedPlaneOrder D g anchor J j Y n =
        ∑' o : {o // o.2.r + 1 = n}, tested o.val := by
  classical
  intro J U anchor tested Shape hSum hHist hReceiver hTested _ n hn
  have hAlloc := routeB_scalarSignedProfileAllocation_of_conservedExteriorAction D g j hz hM Y T c h
  let read := routeBMarkedTestedPlaneHistory D g anchor J j Y
  let physicalKey (o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}) :=
    routeBMarkedScalarAllocation o.val.2.2.1
  let testedKey (o : {o : (Fin (m+1) → Fin 3) × Shape // o.2.r + 1 = n}) :=
    routeBMarkedScalarAllocation o.val.2
  have hPhys : Summable (fun o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} =>
      read o.val) := hSum.comp_injective Subtype.val_injective
  change (∑' o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}, read o.val) = _
  calc
    (∑' o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}, read o.val) =
        ∑' key, ∑' o : {o // physicalKey o = key}, read o.val.val :=
      (hPhys.hasSum.tsum_fiberwise physicalKey).tsum_eq.symm
    _ = ∑' key, ∑' o : {o // testedKey o = key}, tested o.val.val := by
      refine tsum_congr fun key => ?_
      refine routeB_testedScalarOrderAllocation_eq_of_signedProfileAllocation D g j n hz anchor Y
        (prepared D g j (T j)) c a k key hSum (fun d ω => hHist d.val ω) (fun d col => hReceiver d.val col) ?_
      intro col p
      let μ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (Fin.cons (-∑ i, p i) p)
      have hμ : ∑ i, μ i = 0 := by
        simp [μ, Fintype.sum_sum_type, Fin.sum_univ_succ]
      exact hAlloc key col μ hμ _
    _ = ∑' o : {o : (Fin (m+1) → Fin 3) × Shape // o.2.r + 1 = n}, tested o.val :=
      ((hTested.of_norm.comp_injective Subtype.val_injective).hasSum.tsum_fiberwise
        testedKey).tsum_eq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
