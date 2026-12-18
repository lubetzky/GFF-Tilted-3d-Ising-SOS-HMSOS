-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryLocalCases
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryDecomp
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueMarked
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs
public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticReceiverMatch
public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuartic
public import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreMass
import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import TiltedIsing.Impl.Reference.PlaneMassMoments
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The ordinary row-sum action on the kept trajectory

PROVEN UNDER FURTHER ASSUMPTIONS: the named trajectory inputs of the kept ordinary step
(occurrence mass, weighted cut mass, neutrality, summable contacts) and the thresholds of the two
generated ordinary conserved-cut lemmas. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The exterior action only reads the entries of a table at its own receiving degree. -/
theorem receiverLocalAction_congr_table (D : AdaptedInfraredCutoffData) {f n : ℕ}
    (A A' : SelectedPlaneWords) (col : Fin n → Fin 3)
    (h : ∀ β : ReceiverLegs f, A f n β col = A' f n β col)
    (α : Fin f → Bool × Bool) (μ : Slots f n → Plane) :
    receiverLocalAction D A col α μ = receiverLocalAction D A' col α μ := by
  unfold receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
  dsimp only
  rw [h β]

/-- Restriction of a sum over the cuts to the cuts of a given degree. -/
theorem hasSum_restrict_degree {f : ℕ} (F : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ) (c : ℂ)
    (h0 : ∀ q, (finiteWindowGroupedCut q.2.1 q.2.2).degree ≠ f → F q = 0) (h : HasSum F c) :
    HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
      (finiteWindowGroupedCut q.2.1 q.2.2).degree = f} => F q.val) c :=
  (Function.Injective.hasSum_iff (f := F) (g := Subtype.val) Subtype.val_injective
    (fun q hq => h0 q fun hd => hq ⟨⟨q, hd⟩, rfl⟩)).mpr h

/-- Degree two of the local match. -/
theorem ordLocalMatch_two (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hNeu : RouteBKeptOrdinaryNeutral D g j U)
    (hmom : ∀ (q : Σ r, FiniteWindowGroupedCutIndex r)
      (k l : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0),
      Integrable (fun x => ‖x k - x l‖)
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2).variation)
    (hCS : RouteBKeptOrdinaryContactsSummable D g j U)
    (hVm : ∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖)
      (V 2 0 β Fin.elim0).variation)
    (hCutL : HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
        (finiteWindowGroupedCut q.2.1 q.2.2).degree = 2} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
      (receiverLocalAction D V Fin.elim0 α μ)) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 2},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) (ordX U) (ordSeed D g j (ordX U)) 2 α μ
          ⟨.inr l.1, l.2⟩ =
      receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  have hC : ∀ l, HasSum (fun p => finiteWindowGroupedPlaneOrdinaryContact D
      (nativeStepRatio D (g : ℂ) j) 1 j U (.inl l) p) _ := fun l => (hCS (.inl l)).hasSum
  have hRaw := packet9RouteB_generatedQuadraticLocal_eq_of_cutSums D g j U V α μ hμ _
    hNeu hmom hC hCutL
  exact ordLocal_two D g j (ordX U) V α μ _ hC hVm hRaw

/-- Degree four of the local match. -/
theorem ordLocalMatch_four (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane)
    (hCS : RouteBKeptOrdinaryContactsSummable D g j U)
    (hVm : ∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖)
      (V 4 0 β Fin.elim0).variation)
    (hCutL : HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
        (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
      (receiverLocalAction D V Fin.elim0 α μ)) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 4},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) (ordX U) (ordSeed D g j (ordX U)) 4 α μ
          ⟨.inr l.1, l.2⟩ =
      receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  have hC4 := (hCS (.inr nativePositionLocalQuarticColors)).hasSum
  have hAll := hasSum_restrict_degree (f := 4)
    (fun p => nativePositionQuarticContactSign α nativePositionLocalQuarticColors *
      finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D (g : ℂ) j) 1 j U
        (.inr nativePositionLocalQuarticColors) p) _
    (fun q hd => by
      rw [mul_eq_zero]
      exact Or.inr (ordContact_quartic_off_degree D _ _ j U _ q hd)) (hC4.mul_left _)
  have hRaw : receiverLocalAction D V Fin.elim0 α μ =
      nativePositionQuarticContactSign α nativePositionLocalQuarticColors *
        ∑' p, finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D (g : ℂ) j) 1 j U
          (.inr nativePositionLocalQuarticColors) p :=
    hCutL.unique (hAll.congr_fun fun q =>
      (packet9RouteB_ordinaryCutLocal_eq_quarticContact D g j U q.val q.property α μ))
  exact ordLocal_four D g j (ordX U) V α μ _ hC4 hVm hRaw

/-- The restored Dirac rows read the prepared local action, in every receiving degree. -/
theorem ordLocalMatch (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hNeu : RouteBKeptOrdinaryNeutral D g j U)
    (hmom : ∀ (q : Σ r, FiniteWindowGroupedCutIndex r)
      (k l : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0),
      Integrable (fun x => ‖x k - x l‖)
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2).variation)
    (hCS : RouteBKeptOrdinaryContactsSummable D g j U)
    (hVm : ∀ (β : ReceiverLegs f) a b, Integrable (fun x => ‖x a - x b‖)
      (V f 0 β Fin.elim0).variation)
    (hCutL : HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
        (finiteWindowGroupedCut q.2.1 q.2.2).degree = f} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
      (receiverLocalAction D V Fin.elim0 α μ)) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = f},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) (ordX U) (ordSeed D g j (ordX U)) f α μ
          ⟨.inr l.1, l.2⟩ =
      receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  rcases eq_or_ne f 2 with rfl | h2
  · exact ordLocalMatch_two D g j U V α μ hμ hNeu hmom hCS hVm hCutL
  rcases eq_or_ne f 4 with rfl | h4
  · exact ordLocalMatch_four D g j U V α μ hCS hVm hCutL
  exact ordLocal_other D g j (ordX U) V h2 h4 α μ

/-- The alternated action of the ordinary successor, on the receiving band. -/
theorem routeB_ordinaryAction_core
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ ρ : ℝ) (M : ℕ), 0 < κ →
      κ ≤ (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose →
      κ ≤ (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose → 0 < ρ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/2 →
      ∀ (U Y' V : SelectedPlaneWords),
      RouteBKeptOrdinaryStep D g j U Y' →
      RouteBKeptInputActivity κ ρ j M U →
      RouteBKeptOrdinaryOccurrenceMass D g j κ U →
      RouteBKeptWeightedOrdinaryCutMass D g j U →
      RouteBKeptOrdinaryNeutral D g j U →
      RouteBKeptOrdinaryContactsSummable D g j U →
      RouteBRowSumProp (· = 0) D g j M U V →
      RouteBSameActionOnBandOn (· = 0) D (j+1) M Y' (prepared D g (j+1) V) := by
  have HR := (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose_spec.2
  have HL := (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose_spec.2
  intro i g j κ ρ M hκ hκR' hκL' hρ D hz hz1 U Y' V hstep hAct hOcc hW hNeu hCS hV
  intro f n hn hfe hf2 hnM co α μ hμ hband
  subst hn
  have hco : co = Fin.elim0 := Subsingleton.elim _ _
  subst hco
  have hfpos : 0 < f := zero_lt_two.trans_le hf2
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by positivity
  obtain ⟨a, ha, hmass⟩ := hOcc
  have hIn : ∀ p : SelectedScalarInputWord,
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U p.1.val 0 p.2 Fin.elim0).variation) < ⊤ :=
    fun p => packet9RouteB_jointDegreeSum_spatial_lt_top U κ ρ hρ j M p.1.val 0 p.1.2.2 p.1.2.1
      (Nat.zero_le _) (hAct 0 (Nat.zero_le _)) p.2 Fin.elim0
  have hSet := occurrence_fibre_hasSum D g j U V
    (fun {f} hf β col E hE => hV hf rfl (Nat.zero_le _) β col E hE)
  -- the table `ordV V` carries the setwise sums
  have hCutR := HR i g j κ a hκ hκR' ha hz U (fun q => ordV V q.1 0 q.2.1 q.2.2) hfpos α μ hμ
    hIn hmass hSet
  have hCutL := HL i g j κ a hκ hκL' ha hz U (ordV V) hfpos α μ hμ hIn hmass hSet
  obtain ⟨κ₁, a₁, hκ₁, ha₁, hmass₁⟩ := hW
  -- first moments of the table
  have massW := packet9RouteB_groupedPlaneMass_lt_top_of_setwise κ a R hκ.le ha hR
    (fun x : (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0 =>
      (⟨x.2.1.val, x.2.2.1, x.1⟩ : SectorWord 0))
    (fun t => t.2.1.property) _
    (fun x => selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0, x.2.1.property⟩))
    (fun _ => rfl) hmass (fun q => ordV V q.1 0 q.2.1 q.2.2) hSet
  have hVm : ∀ {n : ℕ} (hn : 0 < n) (β : ReceiverLegs n) (k l : Slots n 0),
      Integrable (fun x => ‖x k - x l‖) ((ordV V) n 0 β Fin.elim0).variation := by
    intro n hn β k l
    haveI : Nonempty (Slots n 0) := ⟨.inl ⟨0, hn⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ R hκ.le hR _
      (packet9RouteB_planeRow_spatial_lt_top _ κ a R ha hR _ _ massW ⟨n, β, Fin.elim0⟩) k l
  have hmom : ∀ (q : Σ r, FiniteWindowGroupedCutIndex r)
      (k l : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0),
      Integrable (fun x => ‖x k - x l‖)
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2).variation := by
    intro q k l
    haveI : Nonempty (Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0) :=
      ⟨.inl ⟨0, (ordCut q).degree_pos⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ₁ R hκ₁.le hR _
      (ordCut_steinerMass_lt_top D g j U κ₁ a₁ ha₁ hmass₁ q) k l
  -- the decomposition of the action
  have hstep' : StagedOrdinaryGroupedPlaneStep D (nativeStepRatio D (g : ℂ) j)
      (1 + nativeStepRatio D (g : ℂ) (j+1)) j (ordX U) (ordSeed D g j (ordX U))
      (fun q => Y' q.1 0 q.2.1 q.2.2) := hstep
  have hD := ordRows_actionDecomp D g j (ordX U) Y' (ordV V) (ordSeed D g j (ordX U)) hz1
    ⟨κ₁, a₁, hκ₁, ha₁, hmass₁⟩ hstep' α μ hμ hCutR
  have hPrep := packet9RouteB_preparedExteriorRemainder_eq D g (j+1) (ordV V) Fin.elim0 α μ
    (fun β k l => hVm hfpos β k l)
  have hnd : nativeDivisor D g (j+1) = 1 + nativeStepRatio D (g : ℂ) (j+1) := rfl
  rw [hnd] at hPrep
  have hconv : receiverAction D (prepared D g (j+1) V) Fin.elim0 α μ =
      receiverAction D (prepared D g (j+1) (ordV V)) Fin.elim0 α μ :=
    receiverAction_congr_table D _ _ Fin.elim0 (fun β => by
      unfold prepared
      rw [ordV_pos V hfpos β Fin.elim0]) α μ
  -- the local part
  have hLocal : ∑' l : {l : NativePositionLocalLabel 0 //
      nativePositionLocalWordLabels.degree 0 l = f},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) (ordX U) (ordSeed D g j (ordX U)) f α μ
          ⟨.inr l.1, l.2⟩ =
      receiverLocalAction D (prepared D g (j+1) (ordV V)) Fin.elim0 α μ := by
    exact ordLocalMatch D g j U (ordV V) α μ hμ hNeu hmom hCS (fun β k l => hVm hfpos β k l) hCutL
  rw [hconv, hD, hLocal]
  linear_combination (-1 : ℂ) * hPrep

/-- The ordinary row-sum action, with the named trajectory inputs. -/
@[expose] def RouteBKeptOrdinaryRowSumActionStatementWithInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
    κ ≤ (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose →
    κ ≤ (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose →
    M ≤ cap → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
    ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2 →
    RouteBKeptOrdinaryOccurrenceMass (packet7C3SelectedChart P i) g j κ (T.plane j) →
    RouteBKeptWeightedOrdinaryCutMass (packet7C3SelectedChart P i) g j (T.plane j) →
    RouteBKeptOrdinaryNeutral (packet7C3SelectedChart P i) g j (T.plane j) →
    RouteBKeptOrdinaryContactsSummable (packet7C3SelectedChart P i) g j (T.plane j) →
    RouteBKeptInputActivity κ ρ j M (T.plane j) →
    RouteBKeptRowMass (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) →
    RouteBRowSumAction (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1))

theorem routeB_ordinaryRowSumAction_withInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    RouteBKeptOrdinaryRowSumActionStatementWithInputs P := by
  intro i g κ κ' ρ B cap a T j M hκR hκL hM hz hz1 hOcc hW hNeu hCS hAct hRow V hV
  obtain ⟨hκpos, -, hρ, -⟩ := T.rows j
  exact routeB_ordinaryAction_core P i g j κ ρ M hκpos hκR hκL hρ hz hz1 (T.plane j)
    (T.plane (j+1)) V (T.ordinary j) hAct hOcc hW hNeu hCS hV

/-- The colour glue in source degree zero on the kept trajectory, with the named trajectory
inputs and the thresholds of the two generated ordinary lemmas and of the leaf half. -/
theorem routeB_colourGlueOn_ordinary_withInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ)
    (hκR : κ ≤ (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose)
    (hκL : κ ≤ (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose)
    (hκI : κ ≤ (routeB_colourGlueOn_of_rowSumAction P).choose)
    (hM : M ≤ cap)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    (hz1 : ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2)
    (hOcc : RouteBKeptOrdinaryOccurrenceMass (packet7C3SelectedChart P i) g j κ (T.plane j))
    (hW : RouteBKeptWeightedOrdinaryCutMass (packet7C3SelectedChart P i) g j (T.plane j))
    (hNeu : RouteBKeptOrdinaryNeutral (packet7C3SelectedChart P i) g j (T.plane j))
    (hCS : RouteBKeptOrdinaryContactsSummable (packet7C3SelectedChart P i) g j (T.plane j))
    (hAct : RouteBKeptInputActivity κ ρ j M (T.plane j))
    (hRow : RouteBKeptRowMass (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j)) :
    RouteBColourGlueOn (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1)) := by
  obtain ⟨hκpos, -, hρ, -⟩ := T.rows j
  exact (routeB_colourGlueOn_of_rowSumAction P).choose_spec.2 i g κ ρ j M _ _ _ hκpos.le hκI hρ hz
    hAct hRow (routeB_ordinaryRowSumAction_withInputs P i g κ κ' ρ B cap a T j M hκR hκL hM hz hz1
      hOcc hW hNeu hCS hAct hRow)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
