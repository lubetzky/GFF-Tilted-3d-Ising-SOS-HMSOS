-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingUntrimmedMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.W4MarkedAnalyticDataProof

/-! # Native input prices for the untrimmed receiving rows -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem planeFamilyMass_mono_degreePrice {I : Type*} {m : ℕ} (deg : I → ℕ)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    {κ a A s r : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hs : 0 < s) :
    nativeJetPlaneFamilyMass deg κ a s r dirs U ≤ nativeJetPlaneFamilyMass deg κ A s r dirs U := by
  unfold nativeJetPlaneFamilyMass
  refine ENNReal.tsum_le_tsum fun l => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  gcongr

private theorem finiteSteinerIntegral_of_planeFamilyMass {I : Type*} {m : ℕ} (deg : I → ℕ)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    {κ ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (h : nativeJetPlaneFamilyMass deg κ ρ R R dirs U < ⊤) (l : I) :
    (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U l).variation) < ⊤ := by
  have hRow := (ENNReal.le_tsum (f := fun l =>
    ENNReal.ofReal (ρ ^ (deg l) * (Real.sqrt R) ^ (deg l) *
      R ^ (ordinaryJetOrder (dirs l) + m) / R ^ 2) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U l).variation) l).trans_lt h
  exact ENNReal.lt_top_of_mul_ne_top_right hRow.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- One native spatial cap and an incoming degree reserve control the
carry and Wick variation and neutrality on every receiving shell. -/
theorem routeB_receivingUntrimmedData_of_incomingMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L),
      (∀ m l k, (L.directions m l k).length ≤ 2) → PlaneRowsNeutral D L U →
      ∀ a A : ℝ, 0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E₀ := nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0) (U 0)
      E₀ < ⊤ → ENNReal.ofReal θ * E₀ ≤ 1/2 →
      nativeJetPlaneFamilyMass (L.degree 1) κ (2*A) R R (L.directions 1) (U 1) < ⊤ →
      let deg := nativePositionMarkedUntrimmedDegree L
      let col := nativePositionMarkedUntrimmedColors L
      let dirs := nativePositionMarkedUntrimmedDirections L
      let M := nativePositionMarkedUntrimmedRows L D g j U
      (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) ∧
      (∀ l k, (dirs l k).length ≤ 2) ∧ nativeJetPlaneFamilyMass deg κ a R R dirs M < ⊤ := by
  obtain ⟨θ, Γ, capW, hθ, hΓ, hcW, hWick⟩ := selectedPositionMarkedWickCoefficient_mass_lt_top P
  obtain ⟨capH, hcH, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨θ, Γ, min capW capH, hθ, hΓ, lt_min hcW hcH, ?_⟩
  intro i g j D R hz κ hκ hc I L U hDirs hNeu a A ha hA haA haA' hΓA E₀ hE₀ hSmall hE₁
    deg col dirs M
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hHalf : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hζ : ‖(nativeDivisor D g j)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num)
  have hWin (m : Fin 2) (l : I m) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤ := by
    fin_cases m
    · exact finiteSteinerIntegral_of_planeFamilyMass _ _ _ hA hR hE₀ l
    · exact finiteSteinerIntegral_of_planeFamilyMass _ _ _ (by positivity) hR hE₁ l
  have hNorm (r : ℝ) (hr : 0 ≤ r) (hrA : r ≤ A) :
      nativeJetPlaneFamilyMass (L.degree 1) κ r R R (L.directions 1)
        (fun l => (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • U 1 l) < ⊤ :=
    (markedFamilyMass_normalize_le _ κ r R R hr hR _ _ _ hζ).trans_lt
      ((planeFamilyMass_mono_degreePrice (L.degree 1) (L.directions 1) (U 1)
        (mul_nonneg (by norm_num) hr) (by linarith) hR).trans_lt hE₁)
  have hW := hWick i g j hHalf κ hκ (hc.trans (min_le_left ..)) L U hDirs hWin
    a A ha hA haA haA' hΓA hE₀ (hNorm A hA.le le_rfl) hSmall
  refine ⟨?_, routeB_markedUntrimmed_directions_length_le_two L hDirs,
    routeB_markedUntrimmedMass_lt_top_of_carry_and_wick L U D g j κ a R
      (hNorm a ha.le (by linarith [Real.sqrt_nonneg Γ])) hW⟩
  apply routeB_markedUntrimmed_neutral_of_historyMass L U D g j hHalf hNeu
  intro t
  let _ : ∀ v, IsFiniteMeasure (U _ (t.1.2 v)).variation :=
    fun _ => complexMeasure_isFiniteMeasure_variation _
  exact hHistory i g j hHalf κ hκ (hc.trans (min_le_right ..)) t.2.val 0
    (fun v => L.directions _ (t.1.2 v)) (fun v => hDirs _ (t.1.2 v))
    (fun v => ⟨.inl ⟨0, L.positive _ (t.1.2 v)⟩⟩) (fun v => U _ (t.1.2 v)) _
    (fun v => hWin _ (t.1.2 v))

end TiltedIsing.Impl.Reference.Packet7R1
