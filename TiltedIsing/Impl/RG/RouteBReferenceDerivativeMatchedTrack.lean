-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinaryReceiver
public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinarySuccessor
import TiltedIsing.Impl.RG.RouteBReferenceSplitSeedFibre
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre

/-! # The matched ordinary track and generated ordinary successors on one chart -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem derivativeTrackReceiver_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {b support : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (baseDirs : ∀ m t k, (base.2.directions m t k).length ≤ 2)
    (hCount : ∀ j, Countable ((nativePositionTrackLabels base j).1 0)) :
    ∃ κ₁ > 0, ∃ θ > 0, ∃ Γ₁ ≥ 1,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (κ ρ : ℝ)
        (v : NativePositionWords base.2) (U V W : SelectedPlaneWords),
      let D := packet7C3SelectedChart P i
      let L (k : ℕ) := (nativePositionTrackLabels base k).2
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let dirs (k : ℕ) := nativePositionTrackLabels_directions_length_le_two base
        baseDirs k 0
      let label (k : ℕ) (l : (nativePositionTrackLabels base k).1 0) : SectorWord 0 :=
        let q := nativePositionGroupedWordIndex (L k) (dirs k) l
        ⟨q.1.val,q.2,Fin.elim0⟩
      let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
      let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
      let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
      let E (k : ℕ) := nativeJetPlaneFamilyMass ((L k).degree 0) κ ρ (R k) (R k)
        ((L k).directions 0) (Y k 0)
      0 < κ → κ ≤ κ₁ → 20 * Real.sqrt Γ₁ ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/4 →
      E j < ⊤ → ENNReal.ofReal θ * E j ≤ 1/2 → E (j+1) < ⊤ →
      (∀ l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) →
      (∀ l, nativePositionShellTaylorContacts (L j) (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 l -
          nativePositionKineticContacts D g (j+1) 0 l = nativePositionPrescribedContacts D g 1 (j+1) 0 l) →
      (∀ q S, MeasurableSet S → HasSum (fun t : label j ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (Y j 0 t.val)) S) (U q.1 0 q.2.1 q.2.2 S)) →
      (∀ q S, MeasurableSet S → HasSum (fun t : label (j+1) ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (Y (j+1) 0 t.val)) S) (V q.1 0 q.2.1 q.2.2 S)) →
      nativeJetPlaneFamilyMass (fun x => (p x).1) κ (3*ρ/4) (R j) (R j)
        (fun x => selectedPlaneDirections ∘ (p x).2.1) row < ⊤ →
      (∀ q S, MeasurableSet S → HasSum (fun t : p ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (row t.val)) S) (W q.1 0 q.2.1 q.2.2 S)) →
      ∀ f, 2 ≤ f → Even f → ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), (∑ k, μ k) = 0 →
        receiverAction D V Fin.elim0 α μ = receiverAction D (prepared D g (j+1) W) Fin.elim0 α μ := by
  obtain ⟨κ₁,hκ₁,θ,hθ,Γ₁,hΓ₁,H⟩ := packet9RouteB_selectedOrdinaryReceiver_eq_of_activity_and_setwise P
  refine ⟨κ₁,hκ₁,θ,hθ,Γ₁,hΓ₁,?_⟩
  intro i g j κ ρ v U V W D L Y R dirs label I p row E hκ hcap hρ hz hE hsmall hNext hN hC hU hV hW hsW
  let : Countable ((nativePositionTrackLabels base j).1 0) :=
    hCount j
  let : Countable (NativePositionShellLabel (L j) (C := NativePositionLocalLabel) 0) :=
    hCount (j+1)
  have hNextScale : R (j+1) = R j/2 := by
    simp only [R, pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]
  dsimp only [E] at hNext
  rw [hNextScale] at hNext
  simp only [Y, nativePositionPlaneTrack, Nat.zero_add] at hNext hV
  intro f hf he α μ hμ
  exact H i g j κ ρ hκ hcap hρ hz (L j) (Y j) U V W (dirs j) (dirs (j+1))
    hE hsmall hNext hW hN hC hU hV hsW hf he α μ hμ

/-- The grouped derivative-Dirac track and the raw generated successors
have the same prepared ordinary receiver at every conserved momentum.
The activity and chart prices are fixed before reducing the coupling ball. -/
theorem packet9RouteB_selectedDerivativeMatchedTrack_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (cap G : ℝ), 0 < cap →
      ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders), F.PinnedViaUV D →
          ∃ U : PlaneContract.State,
            (∀ c hfin (q : SelectedScalarInputWord) col,
              U 0 q.1.val 0 q.2 col =
                prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) q.1.val 0 q.2 col) ∧
            ∀ j M : ℕ,
              ‖nativeStepRatio D g j‖ ≤ 1/9 ∧
              (∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨
                U j q.1 0 q.2.1 q.2.2 = 0) ∧
              (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
                boundedSourceInputActivity M κ ρ 1 j (U j) ⟨f,0,p⟩) ≤ ENNReal.ofReal (B*‖g‖) ∧
              ∃ W : SelectedPlaneWords,
                (∀ f (hf : 0 < f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3)
                  (E : Set (Pos f 0)), MeasurableSet E →
                  HasSum (fun d : SelectedPlaneShape (m := 0) β =>
                    selectedPlaneOccurrenceRow d D g j (U j) col (.inl ⟨0,hf⟩) E) (W f 0 β col E)) ∧
                ∀ f, 2 ≤ f → Even f → ∀ col : Fin 0 → Fin 3,
                  (∀ β, IsFiniteMeasure (prepared D g (j+1) W f 0 β col).variation) ∧
                  ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), (∑ k, μ k) = 0 →
                    receiverAction D (U (j+1)) col α μ =
                      receiverAction D (prepared D g (j+1) W) col α μ := by
  obtain ⟨Sa,hSa,Ha⟩ := packet9RouteB_selectedDerivativeOrdinaryTrack_of_proposition10 support hsupport hPrinted
  obtain ⟨Sb,hSb,Hb⟩ := routeB_selectedNativeGuards_of_proposition10 support hsupport hPrinted
  refine ⟨min Sa Sb,lt_min hSa hSb,?_⟩
  intro W b s P hs cap G hcap
  obtain ⟨κ₁,hκ₁,θ,hθ,Γ₁,hΓ₁,H⟩ := derivativeTrackReceiver_of_activity P packet9RouteBDerivativeSeedBase
    packet9RouteB_derivativeSeedBase_directions_le_two (fun j => packet9RouteB_derivativeTrackLabels_countable j 0)
  obtain ⟨t,Γ₂,κ₂,ht,hΓ₂,hκ₂,HS⟩ := packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum P
  obtain ⟨κ,hκ,hκcap,ρ,hρ₁,hρΓ,d,B,hd,hB,hTrack⟩ := Ha P (hs.trans (min_le_left ..))
    (min cap (min κ₁ κ₂)) (max G (max Γ₁ Γ₂)) (lt_min hcap (lt_min hκ₁ hκ₂))
  obtain ⟨dGuard,hdGuard,hGuard⟩ := Hb P (hs.trans (min_le_right ..))
  let T := max θ t
  have hT : 0 < T := hθ.trans_le (le_max_left ..)
  let δ := min (min d dGuard) ((1/2)/(T*B))
  have hδ : 0 < δ := lt_min (lt_min hd hdGuard) (div_pos (by norm_num) (mul_pos hT hB))
  have hΓ (x : ℝ) (hx : x ≤ max G (max Γ₁ Γ₂)) : 20 * Real.sqrt x ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by norm_num)).trans hρΓ
  have hρ₂ : 16 * Real.sqrt Γ₂ ≤ ρ := by
    have := hΓ Γ₂ ((le_max_right Γ₁ Γ₂).trans (le_max_right G _))
    linarith [Real.sqrt_nonneg Γ₂]
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  refine ⟨κ,hκ,hκcap.trans (min_le_left ..),ρ,hρ₁,hΓ G (le_max_left ..),δ,B,hδ,hB,?_⟩
  intro i g hg D F hF
  have hgTrack : ‖g‖ < d := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgGuard : ‖g‖ < dGuard := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hSmall : T * (B*‖g‖) < 1/2 := by
    have h := (lt_div_iff₀ (mul_pos hT hB)).mp (hg.trans_le (min_le_right ..))
    simpa only [mul_assoc, mul_comm ‖g‖ (T*B)] using h
  have hz j : ‖nativeStepRatio D g j‖ ≤ 1/9 :=
    ((hGuard i g hgGuard).2.2.2 j).1.trans (by norm_num)
  obtain ⟨_,v,hAtom,hBare,hRun⟩ := hTrack i g hgTrack F hF
  let base := packet9RouteBDerivativeSeedBase
  let L (j : ℕ) := (nativePositionTrackLabels base j).2
  let Y := nativePositionPlaneTrack base D g 1 0 v
  let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
  let dirs (j : ℕ) := nativePositionTrackLabels_directions_length_le_two base
    packet9RouteB_derivativeSeedBase_directions_le_two j 0
  let (j : ℕ) (m : Fin 2) : Countable ((nativePositionTrackLabels base j).1 m) :=
    packet9RouteB_derivativeTrackLabels_countable j m
  have hMass (j : ℕ) : nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
      ((L j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B*‖g‖) := (hRun j).2.2.2.1
  choose U hU hPrice using fun j => packet9RouteB_groupedOrdinaryTrack_of_planeMass
    (L j) (dirs j) (Y j) κ ρ j 0 hκ.le hρ ((hMass j).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨U,?_,?_⟩
  · intro c hfin q col
    exact packet9RouteB_groupedDerivativeSeed_eq_prepared D g c F hfin v hAtom (hBare c hfin)
      (U 0) (hU 0) q col
  intro j M
  let p (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
    let q := nativePositionGroupedWordIndex (L j) (dirs j) l
    ⟨q.1.val,q.2,Fin.elim0⟩
  have hNeutral := finiteWindowPreparedFibre_neutral_or_zero_of_setwise D p (Y j 0)
    (fun q => U j q.1 0 q.2.1 q.2.2) (hRun j).2.2.2.2.1 (hU j)
  have hP : (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      boundedSourceInputActivity M κ ρ 1 j (U j) ⟨f,0,p⟩) ≤ ENNReal.ofReal (B*‖g‖) := by
    have h := (hPrice j).trans (hMass j)
    simpa only [boundedSourceInputActivity, Nat.zero_le, and_true] using h
  refine ⟨hz j,hNeutral,hP,?_⟩
  have htSmall : t * (B * ‖g‖) < 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right θ t) (by positivity)).trans_lt hSmall
  obtain ⟨W,hOcc,hW,_⟩ := HS i g κ ρ (B*‖g‖) j M hκ.le
    (hκcap.trans ((min_le_right ..).trans (min_le_right ..))) (hz j) (hz (j+1))
    hρ hρ₂ (by positivity) htSmall (U j) hP
  refine ⟨W,hW,?_⟩
  intro f hf he col
  refine ⟨fun β => complexMeasure_isFiniteMeasure_variation _,?_⟩
  intro α μ hμ
  obtain rfl : col = Fin.elim0 := Subsingleton.elim _ _
  have hSmall' : ENNReal.ofReal θ * nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
      ((L j).directions 0) (Y j 0) ≤ 1/2 := by
    refine (mul_le_mul' le_rfl (hMass j)).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    calc
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (le_max_left θ t) (show 0 ≤ B*‖g‖ by positivity)).trans hSmall.le)
      _ = 1/2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
  exact H i g j κ ρ v (U j) (U (j+1)) W hκ
    (hκcap.trans ((min_le_right ..).trans (min_le_left ..)))
    (hΓ Γ₁ ((le_max_left Γ₁ Γ₂).trans (le_max_right G _))) ((hz j).trans (by norm_num))
    ((hMass j).trans_lt ENNReal.ofReal_lt_top) hSmall' ((hMass (j+1)).trans_lt ENNReal.ofReal_lt_top)
    (hRun j).2.2.2.2.1 (hRun j).2.2.2.2.2 (hU j) (hU (j+1)) hOcc.1 hOcc.2 f hf he α μ hμ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
