-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
public import TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic

/-! # Pretrim contact budgets for connected torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Summing the actual contractions of a connected tuple at a local
label preserves the pretrim branching budget and the signed replacement
of a single vertex. -/
theorem selectedPositionTorusConnectedTupleContact_difference_enorm_le_of_inputMass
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
        [Fact (0 < (R/2)*((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} (m : Fin 2)
        (β : ∀ i, Fin (f i) → Bool × Bool) (_hr : 0 < r)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m.val → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
        let T := (packet7InitialRadius D / 2) * L
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let M (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
        let Wout (K : NativePositionRetainedSubset f β)
            (μ : VectorMeasure ((Fin K.degree ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂μ.variation
        let C := (‖factor‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))
        let row := fun (K : NativePositionRetainedSubset f β) (U : Inputs) =>
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation],
        (∀ i, M i (U i) < ⊤) → (∀ i, M i (V i) < ⊤) →
        ∀ (ζ : ℂ) (l : NativePositionLocalLabel m),
        let contact (Y : Inputs) (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) :=
          nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
            (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
            K.val.colors ζ (row K.val Y) l
        let contactCost := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
          ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
        (∑' K, ‖contact U K‖ₑ) ≤ contactCost * ((∏ k, M k (U k)) * C) ∧
        (∑' K, ‖contact V K‖ₑ) ≤ contactCost * ((∏ k, M k (V k)) * C) ∧
        (∑' K, ‖contact U K - contact V K‖ₑ) ≤ contactCost *
          ((∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) ∧
        ‖(∑' K, contact U K) - (∑' K, contact V K)‖ₑ ≤ contactCost *
          ((∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBudget⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ _ κ hκ hcap r f src m β hr root dirs hDirs hEven keepSource
    inputScale orderFactor a A ha hReserve T factor Inputs M Wout C row U V _ _ hU hV
    ζ l contact contactCost
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hSingle, hDiff⟩ := hBudget i g j hz hL κ hκ.le hcap β hr root dirs hDirs hEven
    keepSource inputScale orderFactor a A ha.le hReserve
  have hDrop (price : NativePositionRetainedSubset f β → ℝ≥0∞) :
      (∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}, price K.val) ≤ ∑' K, price K :=
    ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective price
  have hSingleBound (Y : Inputs) [∀ i, IsFiniteMeasure (Y i).variation] :
      (∑' K, ‖contact Y K‖ₑ) ≤ contactCost * ((∏ k, M k (Y k)) * C) := by
    have hY := hSingle Y
    letI := hY.1
    calc
      _ ≤ ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
          contactCost * Wout K.val (row K.val Y) := by
        apply ENNReal.tsum_le_tsum
        intro K
        exact nativePositionContactAmplitudeT_enorm_le_engineeringMass
          (K.val.trim dirs (nativePositionSourceDegree_le m)) T κ R a hR hκ ha K.val.colors ζ
          (row K.val Y) l
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl ((hDrop _).trans hY.2)
  have hDelta :
      (∑' K, ‖contact U K - contact V K‖ₑ) ≤ contactCost *
        ((∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
    letI := (hSingle U).1
    letI := (hSingle V).1
    calc
      _ ≤ ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
          contactCost * Wout K.val (row K.val U - row K.val V) := by
        apply ENNReal.tsum_le_tsum
        intro K
        rw [← nativePositionContactAmplitudeT_sub (K.val.trim dirs (nativePositionSourceDegree_le m))
          T R hR K.val.colors ζ (row K.val U) (row K.val V) l]
        exact nativePositionContactAmplitudeT_enorm_le_engineeringMass
          (K.val.trim dirs (nativePositionSourceDegree_le m)) T κ R a hR hκ ha K.val.colors ζ
          (row K.val U - row K.val V) l
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl ((hDrop _).trans (hDiff U V))
  have hSummable (Y : Inputs) [∀ i, IsFiniteMeasure (Y i).variation] (hY : ∀ k, M k (Y k) < ⊤) :
      Summable (contact Y) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((hSingleBound Y).trans_lt ?_).ne
    have hProduct : (∏ k, M k (Y k)) < ⊤ :=
      lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (fun k _ => (hY k).ne))
    have hCost : contactCost < ⊤ := by
      unfold contactCost
      finiteness
    have hC : C < ⊤ := by
      unfold C
      finiteness
    exact ENNReal.mul_lt_top hCost (ENNReal.mul_lt_top hProduct hC)
  refine ⟨hSingleBound U, hSingleBound V, hDelta, ?_⟩
  rw [← (hSummable U hU).tsum_sub (hSummable V hV)]
  exact enorm_tsum_le_tsum_enorm.trans hDelta

end TiltedIsing.Impl.Reference.Packet7R1
