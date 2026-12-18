-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
public import TiltedIsing.Impl.Reference.PositionPlaneSubsetWeights
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Retained-selection engineering weights on the shared torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The weighted torus history charge converts to the common
retained-selection budget. The changed-vertex sum can be substituted
for the product of input masses before this conversion. -/
theorem NativePositionRetainedSubset.engineeringMass_le_of_historyMass
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (hq : r ≤ K.pairs)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i l, (dirs i l).length ≤ 2)
    (a B G R Γ : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : 0 < R)
    (hΓ : 16*G ≤ Γ) (inputMass weightMass : ℝ≥0∞) (factor : ℂ) :
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞)
    weightMass ≤ inputMass * (trees * (‖factor‖ₑ * ENNReal.ofReal (B/R)^r *
      ENNReal.ofReal ((G*R)^(K.pairs-r)) * ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))) →
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) * weightMass ≤
      inputMass * (‖factor‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
      (trees * ENNReal.ofReal (a^K.degree * (16*B)^r * Γ^(K.pairs-r))) := by
  intro d e trees hMass
  let F := (a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))
  let C := (B/R)^r * (G*R)^(K.pairs-r) * (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)
  let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
  let M := a^K.degree * (16*B)^r * Γ^(K.pairs-r)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hCost : F * C ≤ E * M := by
    refine (K.planeCost_le dirs hDirs hq a B G R ha hB hG hR).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hE
    exact pow_le_pow_left₀ (by positivity) hΓ _
  have hMass' : weightMass ≤ inputMass * (trees * (‖factor‖ₑ * ENNReal.ofReal C)) := by
    unfold C
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    simpa only [mul_assoc] using hMass
  calc
    _ ≤ ENNReal.ofReal F * (inputMass * (trees * (‖factor‖ₑ * ENNReal.ofReal C))) :=
      mul_le_mul' le_rfl hMass'
    _ = inputMass * (‖factor‖ₑ * trees * ENNReal.ofReal (F*C)) := by
      rw [ENNReal.ofReal_mul (q := C) hF]
      ac_rfl
    _ ≤ inputMass * (‖factor‖ₑ * trees * ENNReal.ofReal (E*M)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hCost))
    _ = _ := by
      rw [ENNReal.ofReal_mul (q := M) hE]
      change _ = inputMass * (‖factor‖ₑ * ENNReal.ofReal E) * (trees * ENNReal.ofReal M)
      ac_rfl

/-- The normalized logarithm factors and contracted derivatives of a
torus subset use the same engineering budget for a tuple and for the
signed replacement of one vertex at a time. -/
theorem selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a : ℝ), 0 ≤ a →
        let T := (packet7InitialRadius D / 2) * L
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let M (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
        let Wout (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂μ.variation
        let C := (‖factor‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
              ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
        let row := fun U : Inputs =>
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          IsFiniteMeasure (row U).variation ∧ Wout (row U) ≤ (∏ k, M k (U k)) * C) ∧
        (∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
          Wout (row U - row V) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap r m f src β K root dirs hDirs hEven keepSource
    inputScale orderFactor a ha T factor Inputs M Wout C row
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hMass, hDiff⟩ := hBound i g j hz hL κ hκ hcap K root dirs hDirs hEven
    keepSource inputScale orderFactor
  by_cases hq : r ≤ K.pairs
  · let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    have hConvert (input : ℝ≥0∞) (ν : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ)
        (h : (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂ν.variation) ≤
          input * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
            (‖factor‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))))) :
        Wout ν ≤ input * C := by
      have hc := K.engineeringMass_le_of_historyMass hq dirs hDirs a B G R Γ ha hB.le
        (by dsimp [G]; positivity) hR (le_max_right _ _) input _ factor h
      simpa only [C, mul_assoc] using hc
    constructor
    · intro U _
      exact ⟨(hMass U).1, hConvert _ _ (hMass U).2⟩
    · intro U V _ _
      exact hConvert _ _ (hDiff U V)
  · let A := K.occurrences
    let : IsEmpty (JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
      ⟨fun H => by
        have hLength : H.1.val.toList.length = r :=
          wickSpanningTrees_toList_length H.1.val H.1.property
        have hPairs : H.1.val.toList.length ≤ K.pairs := contractionHistory_le H.2.val
        omega⟩
    have hZero (U : Inputs) : row U = 0 := by
      unfold row NativePositionRetainedSubset.coefficient
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hOut : Wout 0 = 0 := by
      simp only [Wout, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
    constructor
    · intro U _
      exact ⟨(hMass U).1, by rw [hZero, hOut]; exact zero_le⟩
    · intro U V _ _
      rw [hZero, hZero, sub_zero, hOut]
      exact zero_le

end TiltedIsing.Impl.Reference.Packet7R1
