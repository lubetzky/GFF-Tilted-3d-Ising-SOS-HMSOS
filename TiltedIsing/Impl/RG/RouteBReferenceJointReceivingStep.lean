-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceJointHistoryGuards
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryStateSplice
public import TiltedIsing.Impl.RG.RouteBReferencePlaneStateNeutral
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The joint ordinary and positive-source receiving step -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "activity" => boundedSourceInputActivity

/-- The positive-source recurrence can be spliced with the prepared
ordinary table. The generated ordinary word is pinned by its setwise
read, and the same preparation retains the positive-order activity. -/
theorem packet9RouteB_jointReceivingStep_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ > 0, ∃ Γ ≥ 1, ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g κ ρ C₀ : ℝ) (j M : ℕ),
      let D := packet7C3SelectedChart P i
      0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ‖nativeStepRatio D g j‖ ≤ 1/9 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 →
      0 ≤ C₀ → θ * C₀ < 1/2 →
      ∀ (B U V W₀ : SelectedPlaneWords),
      (∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = U f 0 β col) →
      (∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
        ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B f n β col = 0) →
      (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        activity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) →
      (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        activity M κ ρ 1 j B ⟨f,0,p⟩) ≤ ENNReal.ofReal C₀ →
      (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        activity M κ ρ 1 (j+1) V ⟨f,0,p⟩) < ⊤ →
      (∀ q : SectorWord 0, ¬ PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) → V q.1 0 q.2.1 q.2.2 = 0) →
      (∀ f (hf : 0 < f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3)
        (E : Set (Pos f 0)), MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := 0) β =>
          selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (W₀ f 0 β col E)) →
      ∃ T W : SelectedPlaneWords,
        (∀ f, 2 ≤ f → Even f → ∀ β col, W f 0 β col = W₀ f 0 β col) ∧
        (∀ f β col, prepared D g (j+1) T f 0 β col = V f 0 β col) ∧
        (∀ f n, 0 < n → ∀ β col, T f n β col = W f n β col) ∧
        (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
          activity M κ ρ 1 (j+1) (prepared D g (j+1) T) ⟨f,n,p⟩) < ⊤) ∧
        (∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
          ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → prepared D g (j+1) T f n β col = 0) ∧
        (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) (col : Fin n → Fin 3),
          (∑' d : SelectedPlaneShape (m := n) β,
            (selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,hf⟩)).variation Set.univ) < ⊤) ∧
        (∀ n ≤ M, ∀ f (hf : 0 < f) (β : ReceiverLegs f) (col : Fin n → Fin 3)
          (E : Set (Pos f n)), MeasurableSet E →
          HasSum (fun d : SelectedPlaneShape (m := n) β =>
            selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,hf⟩) E) (W f n β col E)) := by
  obtain ⟨C,Γ,κG,hC,hΓ,hκG,HG⟩ := packet9RouteB_generatedPreparedSuccessor_and_rowMass_of_degreeSums P
  obtain ⟨_,κI,_,hκI,HI⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  let θ := 2*(16*C/Γ)
  have hθ : 0 < θ := by dsimp [θ]; positivity [zero_lt_one.trans_le hΓ]
  refine ⟨θ,hθ,Γ,hΓ,min κG κI,lt_min hκG hκI,?_⟩
  intro i g κ ρ C₀ j M D hκ hcap hρ hΓρ hz hz' hC₀ hSmall B U V W₀ hOrd hBN hMass hCap hV hVN hW₀
  let A (m : ℕ) := ∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
    activity M κ ρ 1 j B ⟨f,m,p⟩
  let cap (m : ℕ) := if m = 0 then C₀ else (A m).toReal
  have hcapm (m : ℕ) : 0 ≤ cap m := by
    by_cases hm : m = 0 <;> simp [cap, hm, hC₀, ENNReal.toReal_nonneg]
  have hCapm (m : ℕ) (hm : m ≤ M) : A m ≤ ENNReal.ofReal (cap m) := by
    by_cases hzero : m = 0
    · subst m
      simpa only [cap, ite_true] using hCap
    · have hA : A m ≠ ⊤ := (hMass m hm).ne
      simp only [cap, ite_eq_right hzero, ENNReal.ofReal_toReal hA, le_refl]
  have hRatio : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  obtain ⟨W,hW,hRowMass,hWmass⟩ := HG i g κ ρ j M hκ (hcap.trans (min_le_left ..)) hRatio hz'
    hρ hΓρ B cap hcapm (by simpa only [cap, ite_true] using hSmall) hCapm
  have hDiv : nativeDivisor D g (j+1) ≠ 0 :=
    nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz'.trans (by norm_num))
  obtain ⟨T,hT₀,hTPos⟩ := packet9RouteB_exists_splicedState_of_divisor_ne_zero D g (j+1) V W hDiv
  have hWOrd (f : ℕ) (hf : 2 ≤ f) (he : Even f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3) :
      W f 0 β col = W₀ f 0 β col := by
    have hf' : 0 < f := zero_lt_two.trans_le hf
    apply VectorMeasure.ext
    intro E hE
    have hw := hW 0 (Nat.zero_le M) f hf' β col E hE
    have hrow (d : SelectedPlaneShape (m := 0) β) :=
      packet9RouteB_ordinaryOccurrenceRow_eq_of_words D g j B U hOrd d col (.inl ⟨0,hf'⟩)
    exact (hw.congr_fun (fun d => congrArg (fun ν => ν E) (hrow d).symm)).unique
      (hW₀ f hf' β col E hE)
  have hHist (f n : ℕ) (he : Even f) (hf : 2 ≤ f) (hn : n ≤ M) (β : ReceiverLegs f)
      (col : Fin n → Fin 3) : IsFiniteMeasure (B f n β col).variation ∧
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(B f n β col).variation) < ⊤ :=
    ⟨complexMeasure_isFiniteMeasure_variation _,
      packet9RouteB_jointDegreeSum_spatial_lt_top B κ ρ hρ j M f n (zero_lt_two.trans_le hf) he hn
        (hMass n hn) β col⟩
  refine ⟨T,W,hWOrd,hT₀,fun f n hn β col => (hTPos f n hn β col).1,?_,?_,hRowMass,hW⟩
  · intro n hn
    rcases n with _ | n
    · simpa only [boundedSourceInputActivity, hT₀] using hV
    · have H (f : ℕ) (β : ReceiverLegs f) (col : Fin (n+1) → Fin 3) :=
        (hTPos f (n+1) (by omega) β col).2
      simpa only [boundedSourceInputActivity, H] using hWmass (n+1) hn
  · intro f n hf he hn β col hβ
    by_cases hzero : n = 0
    · subst n
      rw [hT₀]
      exact hVN ⟨f,β,col⟩ hβ
    · have hn' : 0 < n := Nat.pos_of_ne_zero hzero
      rw [(hTPos f n hn' β col).2]
      apply packet9RouteBReference_prepared_eq_zero_of_not_neutral D g (j+1) W β col hβ
      apply packet9RouteBReference_generatedWord_eq_zero_of_not_neutral D g j M B hRatio
        (fun f n hf he hn β col => (hHist f n he hf hn β col).1) hBN hf hn β col _ hβ
      · intro d
        exact (HI i g j M κ B hκ (hcap.trans (min_le_right ..)) hRatio hHist β col
          (.inl ⟨0,zero_lt_two.trans_le hf⟩) hn d).1
      · exact hW n hn f (zero_lt_two.trans_le hf) β col

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
