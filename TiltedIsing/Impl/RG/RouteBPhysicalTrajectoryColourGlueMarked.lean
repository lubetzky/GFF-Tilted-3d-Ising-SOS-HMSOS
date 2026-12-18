-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueSectors
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectorySharedPredecessor
public import TiltedIsing.Impl.RG.RouteBKeptTrajectory
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
public import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries

/-! # The colour glue at source degree at least two

On the kept trajectory, the setwise row-sum table of the rows `selectedPlaneOccurrenceRow` of
`plane j` is a grouped leaf table at source degrees `n ≥ 2`, and its preparation has on the band
the action of `plane (j+1)` (`routeB_markedSuccessorAction_eq_of_sharedPredecessor`).  The three
trajectory inputs are named predicates in the binder form of that theorem. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Trajectory input `hPrice`: cutoff-free absolute summability of the raw cuts in each fibre. -/
@[expose] noncomputable def RouteBKeptRawCutPrice (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j M : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ {n f : ℕ} (_hf : 0 < f) (col : Fin (n+2) → Fin 3), n + 2 ≤ M →
    let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
    let z := nativeStepRatio D g (j+1)
    ∀ β : ReceiverLegs f, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
      ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤

/-- Trajectory input `hDegree`: finite input activity in every source degree up to `M`. -/
@[expose] noncomputable def RouteBKeptInputActivity (κ ρ : ℝ) (j M : ℕ)
    (U : SelectedPlaneWords) : Prop :=
  ∀ k ≤ M, (∑' k', ∑' v : (Fin k' → SelectedPlaneLeg) × (Fin k → Fin 3),
    boundedSourceInputActivity M κ ρ 1 j U ⟨k',k,v⟩) < ⊤

/-- The input activity is monotone in the cap. -/
theorem routeBKeptInputActivity_mono {κ ρ : ℝ} {j M M' : ℕ} {U : SelectedPlaneWords}
    (hM : M ≤ M') (h : RouteBKeptInputActivity κ ρ j M' U) :
    RouteBKeptInputActivity κ ρ j M U := by
  intro k hk
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k' => ENNReal.tsum_le_tsum fun v => ?_)
    (h k (hk.trans hM))
  unfold boundedSourceInputActivity
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1,h1.2.1,h1.2.2.trans hM⟩ h2
  · exact bot_le
  · exact le_rfl

/-- Trajectory input `hMass`: finite total variation of the occurrence rows in the source
degrees `n` with `S n`. -/
@[expose] noncomputable def RouteBKeptRowMass (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ} (hf : 0 < f), S n → n ≤ M → ∀ (β : ReceiverLegs f) (col : Fin n → Fin 3),
    (∑' d : SelectedPlaneShape (m := n) β,
      (selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)).variation univ) < ⊤

/-- The setwise row-sum table: its entries are the setwise sums of the occurrence rows. -/
theorem exists_rowSumTable (S : ℕ → Prop) (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (U : SelectedPlaneWords) (h : RouteBKeptRowMass S D g j M U) :
    ∃ V : SelectedPlaneWords, ∀ {f n : ℕ} (hf : 0 < f), S n → n ≤ M →
      ∀ (β : ReceiverLegs f) (col : Fin n → Fin 3) (E : Set _), MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := n) β =>
          selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (V f n β col E) := by
  classical
  have key (f n : ℕ) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
      ∃ v : VM f n, ∀ (hf : 0 < f), S n → n ≤ M → ∀ E, MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := n) β =>
          selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (v E) := by
    by_cases hc : 0 < f ∧ S n ∧ n ≤ M
    · obtain ⟨v,hv⟩ := TiltedIsing.Impl.RG.exists_receivingWord_of_historyMass
        (fun d : SelectedPlaneShape (m := n) β =>
          selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hc.1⟩))
        (h hc.1 hc.2.1 hc.2.2 β col).ne
      exact ⟨v, fun hf hS hn E hE => hv E hE⟩
    · exact ⟨0, fun hf hS hn => (hc ⟨hf,hS,hn⟩).elim⟩
  choose V hV using key
  exact ⟨V, fun hf hS hn β col E hE => hV _ _ β col hf hS hn E hE⟩

/-- The exterior action depends only on the entries of the table at the fixed colour. -/
theorem receiverAction_congr_table (D : AdaptedInfraredCutoffData) {f n : ℕ}
    (A A' : SelectedPlaneWords) (col : Fin n → Fin 3)
    (h : ∀ β : ReceiverLegs f, A f n β col = A' f n β col)
    (α : Fin f → Bool × Bool) (μ : Slots f n → Plane) :
    receiverAction D A col α μ = receiverAction D A' col α μ := by
  unfold receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
  dsimp only
  rw [h β]

/-- `V` has, in the source degrees `n` with `S n`, the setwise row sums of the occurrence rows
of `U` as entries. -/
@[expose] noncomputable def RouteBRowSumProp (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (U V : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ} (hf : 0 < f), S n → n ≤ M →
    ∀ (β : ReceiverLegs f) (col : Fin n → Fin 3) (E : Set _), MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := n) β =>
        selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (V f n β col E)

/-- The action half of the glue: every row-sum table prepares to the action of `Y'`. -/
@[expose] noncomputable def RouteBRowSumAction (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (U Y' : SelectedPlaneWords) : Prop :=
  ∀ V : SelectedPlaneWords, RouteBRowSumProp S D g j M U V →
    RouteBSameActionOnBandOn S D (j+1) M Y' (prepared D g (j+1) V)

/-- The leaf half of the glue is automatic: a row-sum table is a grouped leaf table, for every
set `S` of source degrees (history integrability from the input activity). -/
theorem routeB_colourGlueOn_of_rowSumAction
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κI > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ : ℝ) (j M : ℕ)
      (S : ℕ → Prop) (U Y' : SelectedPlaneWords),
      0 ≤ κ → κ ≤ κI → 0 < ρ → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
      RouteBKeptInputActivity κ ρ j M U →
      RouteBKeptRowMass S (packet7C3SelectedChart P i) g j M U →
      RouteBRowSumAction S (packet7C3SelectedChart P i) g j M U Y' →
      RouteBColourGlueOn S (packet7C3SelectedChart P i) g j M U Y' := by
  classical
  obtain ⟨κI,hκI,HI⟩ := packet9RouteB_historyIntegrable_of_jointDegreeSums P
  refine ⟨κI,hκI,?_⟩
  intro i g κ ρ j M S U Y' hκ0 hκ hρ hz hAct hRow hAction
  obtain ⟨V,hV⟩ := exists_rowSumTable S (packet7C3SelectedChart P i) g j M U hRow
  refine ⟨V,?_,hAction V hV⟩
  intro f n hn hf he hnM β col p hp
  have hfp : 0 < f := by omega
  exact packet9ReferenceSuccessorSymbol_hasSum_of_occurrences (packet7C3SelectedChart P i) g j hz
    β U col (.inl ⟨0,hfp⟩) (V f n β col) p hp (hRow hfp hn hnM β col).ne
    (fun E hE => hV hfp hn hnM β col E hE) (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
    (fun d => (HI i g j M κ ρ U hκ0 hκ hρ hz hAct β col hnM (.inl ⟨0,hfp⟩) d).1)

/-- The colour glue at source degrees `n ≥ 2`, on the kept trajectory, given the three named
trajectory inputs at depth `j`. -/
theorem routeB_colourGlue_ge_two
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
      (a : Fin 3 → Bool → ℂ)
      (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
      κ ≤ κ₀ → M ≤ cap → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
      RouteBKeptRawCutPrice (packet7C3SelectedChart P i) g j M (T.plane j) →
      RouteBKeptInputActivity κ ρ j M (T.plane j) →
      RouteBKeptRowMass (2 ≤ ·) (packet7C3SelectedChart P i) g j M (T.plane j) →
      RouteBColourGlueOn (2 ≤ ·) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1)) := by
  classical
  obtain ⟨κs,hκs,Hs⟩ := routeB_markedSuccessorAction_eq_of_sharedPredecessor P
  obtain ⟨κI,hκI,HI⟩ := routeB_colourGlueOn_of_rowSumAction P
  refine ⟨min κs κI, lt_min hκs hκI, ?_⟩
  intro i g κ κ' ρ B cap a T j M hκ hMcap hz hPrice hAct hRow
  obtain ⟨hκpos,-,hρ,-⟩ := T.rows j
  refine HI i g κ ρ j M _ _ _ hκpos.le (hκ.trans (min_le_right _ _)) hρ hz hAct hRow ?_
  intro V hV f n hn he hf hnM co α μ hμ hband
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have hfp : 0 < f := by omega
  have hlt : k + 2 < cap + 1 := by omega
  let Yt : SelectedPlaneWords := fun f' m' β c' =>
    if h : m' = k + 2 then
      (by subst h; exact T.marked j ⟨k+2,hlt⟩ co ⟨f',β,c'⟩)
    else 0
  have hYt (β : ReceiverLegs f) : T.plane (j+1) f (k+2) β co = Yt f (k+2) β co := by
    simpa only [Yt, dif_pos] using T.marked_diagonal j ⟨k+2,hlt⟩ (by simp) ⟨f,β,co⟩
  rw [receiverAction_congr_table _ _ Yt co hYt]
  refine Hs i g j κ ρ M k hκpos.le (hκ.trans (min_le_left _ _)) hρ
    hnM hz hfp (T.plane j) Yt V co α μ hμ (hPrice (f := f) hfp co hnM) ?_ hAct ?_ ?_
  · have e : (fun q : SectorWord (k+2) => Yt q.1 (k+2) q.2.1 q.2.2) =
        T.marked j ⟨k+2,hlt⟩ co := by
      funext q
      simp only [Yt, dite_true]
    rw [e]
    exact T.marked_signed j ⟨k+2,hlt⟩ (by simp) co
  · exact fun β => hRow hfp hn hnM β co
  · exact fun β E hE => hV hfp hn hnM β co E hE

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
