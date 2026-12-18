-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry
public import TiltedIsing.Impl.Reference.PositionTorusCarryDifference

/-! # Signed torus carry with a separate relevant-input cost -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed carry contracts the irrelevant input at the small-disc
rate. The trimmed relevant input is charged separately, at the same
outgoing spatial and engineering weights. -/
theorem nativePositionTorusCarry_trimmedDifferenceMass_le_of_smallDisc
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ) (hDiv : ‖ζ⁻¹ * d‖ ≤ 201/200)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation) < ⊤)
    (hV : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) :
    let F (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :=
      nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ
        (fun i => d^(f i/2) • W i)
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (F U - F V) ≤
      ∑' i, (if 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m) then (51/100 : ℝ≥0∞)
        else 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) *
        nativeJetMass T κ ρ R R (dirs i) (U i - V i) := by
  intro F
  unfold nativeJetFamilyMass
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro i
  let G := nativePositionTrimGeometryT T R hR
  let scaled (W : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) := d^(f i/2) • W
  change (∑' b : (trim i).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim i).directions b)
    ((ζ⁻¹ ^ (f i/2)) • (trim i).measure G (scaled (U i)) b -
      (ζ⁻¹ ^ (f i/2)) • (trim i).measure G (scaled (V i)) b)) ≤ _
  by_cases hi : 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m)
  · have hTrim : trim i = .keep hi := by
      cases trim i <;> first | rfl | omega
    rw [hTrim, ite_eq_left hi]
    have h := nativePositionTorusIrrelevantCarry_mass_le_of_smallDisc (I := Unit)
      (fun _ => hf i) (fun _ => hEven i) (fun _ => hi) T κ ρ R hκ.le hρ hR d ζ hDiv
      (fun _ => U i - V i)
    dsimp only at h
    unfold nativeJetFamilyMass at h
    rw [ENNReal.tsum_sigma', tsum_fintype, Fintype.sum_unique] at h
    change (∑' _ : Unit, nativeJetMass T κ ρ (R/2) (R/2) (dirs i)
      ((ζ⁻¹ ^ (f i/2)) • scaled (U i - V i))) ≤ _ at h
    change (∑' _ : Unit, nativeJetMass T κ ρ (R/2) (R/2) (dirs i)
      ((ζ⁻¹ ^ (f i/2)) • scaled (U i) - (ζ⁻¹ ^ (f i/2)) • scaled (V i))) ≤ _
    simp only [tsum_fintype, Fintype.sum_unique] at h ⊢
    rw [← smul_sub, ← smul_sub]
    exact h
  · simp only [ite_eq_right hi]
    have h := nativePositionTorusCarry_trimmedDifferenceMass_le (I := Unit)
      (fun _ => trim i) (fun _ => hf i) (fun _ => hEven i) T κ ρ R hκ hρ hR d ζ
      (hDiv.trans (by norm_num)) (fun _ => U i) (fun _ => V i) (fun _ => hU i) (fun _ => hV i)
    dsimp only at h
    unfold nativeJetFamilyMass at h
    rw [ENNReal.tsum_sigma'] at h
    simpa only [tsum_fintype, Fintype.sum_unique, nativePositionTrimFamily, Pi.sub_apply] using h

end TiltedIsing.Impl.Reference.Packet7R1
