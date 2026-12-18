-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedPreparedSuccessor
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedPreparedSuccessor

/-! # Quantitative recurrence for the untrimmed, zero-source successor -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The actual outgoing zero-source word table with its setwise recurrence and
an explicit bound on its next-shell activity at the same field price.
The polynomial uses the incoming ordinary activity alone. The construction
retains the weighted mass of the occurrence rows before grouping. -/
theorem packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ t Γ κ₀ : ℝ, 0 < t ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A C : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/9 →
        ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 → 0 < A → 16*Real.sqrt Γ ≤ A →
        0 ≤ C → t*C < 1/2 → ∀ (U : SelectedPlaneWords),
        (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
          boundedSourceInputActivity M κ A 1 j U ⟨f,0,v⟩) ≤ ENNReal.ofReal C →
        ∃ V : SelectedPlaneWords,
          (let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
           let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
           let μ (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
           let R := ((2 : ℝ)^j)⁻¹
           nativeJetPlaneFamilyMass (fun x => (p x).1) κ (3*A/4) R R
             (fun x => selectedPlaneDirections ∘ (p x).2.1) μ < ⊤ ∧
           ∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
             (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (μ x.val)) E)
             (V q.1 0 q.2.1 q.2.2 E)) ∧
          (∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin 0 → Fin 3)
            (F : Set (Pos f 0)), MeasurableSet F →
            HasSum (fun d : SelectedPlaneShape (m := 0) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) F) (V f 0 β col F)) ∧
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,0,v⟩) ≤
            ENNReal.ofReal (8*C + 512*t*C^2 + 8*A^2*‖nativeStepRatio D g (j+1)‖) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := packet9RouteB_generatedOccurrenceWords_and_rowMass_of_degreeSums P
  let t := 2*(16*B/Γ)
  have ht : 0 < t := by dsimp [t]; positivity [zero_lt_one.trans_le hΓ]
  refine ⟨t,Γ,κ₀,ht,hΓ,hκ₀,?_⟩
  intro i g κ A C j M D hκ hCap hz hz' hA hRes hC hSmall U hU
  let a := 3*A/4
  let R := ((2 : ℝ)^j)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hReserve : a+4*Real.sqrt Γ ≤ A := by dsimp [a]; linarith
  have hGram : Γ ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith [Real.sqrt_nonneg Γ]) _
  have hSlice (m : ℕ) (hm : m ≤ 0) :
      (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          boundedSourceInputActivity 0 κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal C := by
    have h : m = 0 := by omega
    subst m
    simpa only [boundedSourceInputActivity, zero_le, and_true] using hU
  obtain ⟨δ,hδ,_,hTable⟩ := H i (g : ℂ) κ a A j 0 hκ hCap (hz.trans (by norm_num))
    ha hReserve (by dsimp [a]; linarith) hGram U (fun _ => C) (fun _ => hC) hSmall hSlice
  let E := ∑' p, boundedSourceInputActivity 0 κ A δ j U p
  have hE : E ≤ ENNReal.ofReal C := by
    unfold E
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    rw [ENNReal.tsum_comm]
    rw [tsum_eq_single 0 (fun m hm => by
      simp [boundedSourceInputActivity, hm])]
    simpa only [boundedSourceInputActivity, zero_le, and_true, pow_zero, mul_one] using hU
  obtain ⟨hRow,v,hRead,hMass⟩ := hTable 0 le_rfl
  let V : SelectedPlaneWords := fun f m =>
    match m with
    | 0 => fun β col => v ⟨f,β,col⟩
    | _+1 => fun _ _ => 0
  have hV (f : ℕ) (β : Fin f → SelectedPlaneLeg) (col : Fin 0 → Fin 3) :
      V f 0 β col = v ⟨f,β,col⟩ := rfl
  refine ⟨V,⟨hRow,fun q E hE => ?_⟩,?_,?_⟩
  · rw [hV]
    exact hRead q E hE
  · intro f hf β col F hF
    rw [hV]
    exact generatedOccurrenceFibre_hasSum hf β col
      (fun x => selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩))
      F (v ⟨f,β,col⟩ F) (hRead ⟨f,β,col⟩ F hF)
  have hMass' : nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ a R R
      (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ 2*E + 128*(ENNReal.ofReal t*E^2) := by
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      show (32 : ℝ≥0∞)*2^(0+2 : ℕ) = 128 by norm_num] using hMass
  have hWordMass : (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        boundedSourceInputActivity M κ a 1 j V ⟨f,0,v⟩) ≤
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ a R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v := by
    unfold nativeJetPlaneFamilyMass
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun w => ?_
    unfold boundedSourceInputActivity
    dsimp only
    split
    · simp only [hV, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, add_zero, mul_pow]
      rfl
    · exact bot_le
  refine (packet9RouteBReference_preparedDegreeSum_next_le_of_quarterReserve
    D g j M 0 κ A hκ hA.le hz' V).trans ?_
  simp only [pow_zero, mul_one, ite_true]
  calc
    _ ≤ 4 * (2 * ENNReal.ofReal C + 128*(ENNReal.ofReal t * (ENNReal.ofReal C)^2)) +
        ENNReal.ofReal (8*A^2*‖nativeStepRatio D g (j+1)‖) := by
      rw [ENNReal.ofReal_ofNat]
      gcongr
      exact (hWordMass.trans hMass').trans (by gcongr)
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (512 : ℝ)) ht.le),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (512 : ℝ)), ENNReal.ofReal_pow hC]
      simp only [ENNReal.ofReal_ofNat]
      ring

/-- The ordinary successor with the original setwise read and activity bound. -/
theorem packet9RouteB_generatedOrdinarySuccessor_of_degreeSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ t Γ κ₀ : ℝ, 0 < t ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A C : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/9 →
        ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 → 0 < A → 16*Real.sqrt Γ ≤ A →
        0 ≤ C → t*C < 1/2 → ∀ (U : SelectedPlaneWords),
        (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
          boundedSourceInputActivity M κ A 1 j U ⟨f,0,v⟩) ≤ ENNReal.ofReal C →
        ∃ V : SelectedPlaneWords,
          (∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin 0 → Fin 3)
            (F : Set (Pos f 0)), MeasurableSet F →
            HasSum (fun d : SelectedPlaneShape (m := 0) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) F) (V f 0 β col F)) ∧
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,0,v⟩) ≤
            ENNReal.ofReal (8*C + 512*t*C^2 + 8*A^2*‖nativeStepRatio D g (j+1)‖) := by
  obtain ⟨t,Γ,κ₀,ht,hΓ,hκ₀,H⟩ := packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum P
  refine ⟨t,Γ,κ₀,ht,hΓ,hκ₀,?_⟩
  intro i g κ A C j M D hκ hCap hz hz' hA hRes hC hSmall U hU
  obtain ⟨V,_,hRows,hBound⟩ := H i g κ A C j M hκ hCap hz hz' hA hRes hC hSmall U hU
  exact ⟨V,hRows,hBound⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
