-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
public import TiltedIsing.Impl.Reference.PositionTorusTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

/-! # Post-trim torus budget at one connected logarithm order -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem torusPretrim_family_mass_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (T κ ρ R : ℝ) [Fact (0 < R*T)]
    (hρ : 0 ≤ ρ) (hR : 0 < R) (d : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass f T κ ρ (R/2) R dirs (fun i => d^(f i/2) • U i) ≤
      ENNReal.ofReal (4/R^2 * R^m) *
        ∑' i, ENNReal.ofReal ((ρ * Real.sqrt (‖d‖/2) * Real.sqrt R)^(f i) *
          R^(ordinaryJetOrder (dirs i))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U i).variation := by
  unfold nativeJetFamilyMass nativeJetMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (nativePositionPretrim_weight_le (f i) m (ordinaryJetOrder (dirs i)) (hf i) ρ R hρ hR d)) le_rfl

/-- The connected torus tuple bound survives the shared Taylor trim and
the outgoing field divisor. The signed version uses the same trim on
both tuples and charges the variation of the changed vertex. -/
theorem selectedPositionTorusConnectedTuple_trimmedMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (hr : 0 < r) (hm : m ≤ 1)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let M (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂μ.variation
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        let rows (U : Inputs) (l : NativePositionTrimFamilyLabel trim) :=
          l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
            (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
            root dirs keepSource hm U inputScale orderFactor ζ l.2
        let mass := nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        let C := (8 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
          (ENNReal.ofReal (4/R^2 * R^m) *
            ((‖factor‖ₑ *
              ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
              ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))))
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          mass (rows U) ≤ (∏ k, M k (U k)) * C) ∧
        (∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
          (∀ i, M i (U i) < ⊤) → (∀ i, M i (V i) < ⊤) → 0 < ρ → ζ ≠ 0 →
          mass (rows U - rows V) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ := selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap r m f src β hr hm root dirs hDirs hEven keepSource
    inputScale orderFactor ζ ρ A hρ hReserve factor Inputs M trim rows mass C
  have hR : 0 < R := by dsimp [R]; positivity
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν (U : Inputs) (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
  let σ := nativePositionTrimGeometryT (T L) R hR
  let E := ‖factor‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
    ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))
  let weight (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  let spatial (K : NativePositionRetainedSubset f β)
      (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l) ∂μ.variation
  obtain ⟨hMass, hDiff⟩ := hTuple i g j hz hL κ hκ.le hcap β hr root dirs hDirs hEven keepSource
    inputScale orderFactor a A (by dsimp [a]; positivity) hReserve
  have hPre (U : ∀ K : NativePositionRetainedSubset f β,
      VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) (I : ℝ≥0∞)
      (hU : (∑' K, weight K * spatial K (U K)) ≤ I * E) :
      (8 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass (fun K => K.degree) (T L) κ ρ (R/2) R
          (fun K => K.directions dirs) (fun K => (ζ⁻¹^(K.degree/2)) • U K) ≤ I * C := by
    refine (mul_le_mul' le_rfl (torusPretrim_family_mass_le _ (fun K => K.degree_even) _
      (T L) κ ρ R hρ hR ζ⁻¹ U)).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hU)).trans_eq ?_
    unfold C E
    ac_rfl
  have hFiniteSpatial (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
      (hU : ∀ i, M i (U i) < ⊤) (hρ' : 0 < ρ) (hζ : ζ ≠ 0)
      (K : NativePositionRetainedSubset f β) : spatial K (ν U K) < ⊤ := by
    have h := (hMass U).2
    change (∑' K, weight K * spatial K (ν U K)) ≤ (∏ i, M i (U i)) * E at h
    have hE : E < ⊤ := by
      unfold E
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    have hK := (ENNReal.le_tsum K).trans_lt (h.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top
      (fun i _ => hU i)) hE))
    refine ENNReal.lt_top_of_mul_ne_top_right hK.ne (ENNReal.ofReal_ne_zero_iff.mpr ?_)
    have : 0 < ‖ζ⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hζ)
    dsimp [a]
    positivity
  constructor
  · intro U _
    have hTrim := nativePositionTrimFamily_torus_mass_le trim (fun K => K.degree_pos)
      (T L) κ ρ R hR hκ hρ ζ (ν U) (hMass U).1
    exact hTrim.trans (hPre _ _ (hMass U).2)
  · intro U V _ _ hU hV hρ' hζ
    haveI : ∀ K, IsFiniteMeasure (ν U K).variation := (hMass U).1
    haveI : ∀ K, IsFiniteMeasure (ν V K).variation := (hMass V).1
    have hTrim := nativePositionTrimFamily_torus_difference_mass_le trim (fun K => K.degree_pos)
      (T L) κ ρ R hR hκ hρ ζ (ν U) (ν V)
      (hFiniteSpatial U hU hρ' hζ) (hFiniteSpatial V hV hρ' hζ)
    exact hTrim.trans (hPre _ _ (hDiff U V))

end TiltedIsing.Impl.Reference.Packet7R1
