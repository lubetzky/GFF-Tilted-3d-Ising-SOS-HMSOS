-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
public import TiltedIsing.Impl.Reference.PositionTorusTrimDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Tactic

/-! # Signed carry variation in the fixed torus weights -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Subtracting torus carry rows commutes with the shared Taylor trim.
The resulting Lipschitz bound uses the incoming mass of the signed
difference at the original weights. -/
theorem nativePositionTorusCarry_trimmedDifferenceMass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ) (hDiv : ‖ζ⁻¹ * d‖ ≤ 2)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation) < ⊤)
    (hV : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) :
    let F (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :=
      nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ
        (fun i => d^(f i/2) • W i)
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (F U - F V) ≤
      (32 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass f T κ ρ R R dirs (U - V) := by
  intro F
  let weight {i : I} (x : (Fin (f i) ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (R*T) κ (R • x)
  have hFinite {i : I} (W : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
      (hW : (∫⁻ x, weight x ∂W.variation) < ⊤) : IsFiniteMeasure W.variation := by
    let _ : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0, hf i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt hW
  have hScaled {i : I} (W : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
      (hW : (∫⁻ x, weight x ∂W.variation) < ⊤) :
      (∫⁻ x, weight x ∂((d^(f i/2)) • W).variation) < ⊤ := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hW
  have hSub : F (U - V) = F U - F V := by
    funext l
    simp only [F, nativePositionTrimFamily, Pi.sub_apply, smul_sub]
    let _ := hFinite _ (hScaled _ (hU l.1))
    let _ := hFinite _ (hScaled _ (hV l.1))
    rw [(trim l.1).torus_measure_sub_of_weighted T κ R hR hκ
      (d^(f l.1/2) • U l.1) (d^(f l.1/2) • V l.1)
      (hScaled _ (hU l.1)) (hScaled _ (hV l.1)), smul_sub]
  rw [← hSub]
  exact nativePositionTorusCarry_trimmedMass_le trim hf hEven T κ ρ R hκ hρ hR d ζ hDiv
    (U - V) (fun i => by
      let _ := hFinite _ (hU i)
      let _ := hFinite _ (hV i)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le)

end TiltedIsing.Impl.Reference.Packet7R1
