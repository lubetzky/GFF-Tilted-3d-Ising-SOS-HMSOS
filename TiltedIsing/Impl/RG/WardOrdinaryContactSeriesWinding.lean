-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryContactAmplitudeWinding
public import TiltedIsing.Impl.Reference.LatticeContactLimit
import TiltedIsing.Impl.RG.WardQuadraticContactScale
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed difference of the summed local amplitudes costs the
same weighted pretrim series as the Taylor branches. -/
theorem wardOrdinaryContactSeries_windingMass_le_of_summable
    {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (raw : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (T R κ κ' ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ') (hρ : 0 ≤ ρ) (ζ : ℂ)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i).variation) < ⊤)
    (hV : ∀ i, (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(V i).variation) < ⊤)
    (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let G := nativePositionTrimGeometryT T R hR
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let A i := nativePositionContactAmplitude (m := 0) (trim i) G (raw i) ζ (U i) l
    let B i := nativePositionContactAmplitude (m := 0) (trim i) nativePositionTrimGeometryP (raw i) ζ (V i) l
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    Summable A → Summable B →
    ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) out) * ‖(∑' i, A i)-(∑' i, B i)‖ₑ ≤
      48 * ENNReal.ofReal (4/R^2) * ∑' i,
        ENNReal.ofReal ((a*Real.sqrt R)^(f i)*R^(ordinaryJetOrder (dirs i))) *
          ((∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i-V i).variation) +
            3 * (wind * (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(V i).variation))) := by
  intro out G a A B wind hA hB
  rw [← hA.tsum_sub hB]
  refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hSlots : Nonempty (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
  have h := wardOrdinaryContact_atomWindingMass_le T R κ κ' ρ hR hκ hκ' hρ
    (hf i) (raw i) (trim i) ζ (U i) (V i) (hU i) (hV i) l
  change nativeJetMass (m := 0) T κ ρ (R/2) (R/2) out (VectorMeasure.dirac 0 (A i-B i)) ≤ _ at h
  rw [nativeJetMass_dirac_contact hSlots] at h
  simpa only [nativeJetContactWeight, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max, Nat.add_zero]
    using h

/-- Changing the input rows inside the same torus shell changes the
summed ordinary contact by a constant times the signed pretrim mass.
The constant is independent of the shell radius. -/
theorem wardOrdinaryContactSeries_differenceMass_le_of_summable
    {I : Type*} (f : I → ℕ) (raw : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (T R κ ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let G := nativePositionTrimGeometryT T R hR
    let A (Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ) i :=
      nativePositionContactAmplitude (m := 0) (trim i) G (raw i) ζ (Y i) l
    Summable (A U) → Summable (A V) →
    ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) out) * ‖(∑' i, A U i)-(∑' i, A V i)‖ₑ ≤
      6144 * nativeJetFamilyMass f T κ (ρ/2) R R dirs (U-V) := by
  intro out G A hU hV
  rw [← hU.tsum_sub hV, nativeJetFamilyMass]
  refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hD : f i = nativePositionLocalWordLabels.degree 0 l
  · have hSlots : Nonempty (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) :=
      ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
    have h := wardOrdinaryContact_atomMass_le_of_difference T R κ ρ (ρ/2) hR hκ hρ.le
      (half_pos hρ) (raw i) (trim i) ζ (U i) (V i) l
    change nativeJetMass (m := 0) T κ ρ (R/2) (R/2) out
      (VectorMeasure.dirac 0 (A U i-A V i)) ≤ _ at h
    rw [nativeJetMass_dirac_contact hSlots] at h
    have hDegree : nativePositionLocalWordLabels.degree 0 l ≤ 4 := by
      change (((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕ (Fin 4 → Bool × Bool)) at l
      rcases l with p | p
      · exact (by decide : (2 : ℕ) ≤ 4)
      · exact le_rfl
    have hf₄ : f i ≤ 4 := hD.trans_le hDegree
    have hPrice : ENNReal.ofReal ((ρ/(ρ/2))^(f i)) ≤ 16 := by
      rw [show ρ/(ρ/2) = 2 by field_simp [hρ.ne'], ← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_right₀ (by norm_num) hf₄).trans_eq (by norm_num)
    have hDiv : ‖ζ⁻¹^(f i/2)‖ₑ ≤ 4 := by
      rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      exact ((pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
        (pow_le_pow_right₀ (by norm_num) (show f i/2 ≤ 2 by omega))).trans_eq (by norm_num)
    exact (by
      simpa only [nativeJetContactWeight, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max,
        Nat.add_zero, Pi.sub_apply] using h :
      _ ≤ 96*ENNReal.ofReal ((ρ/(ρ/2))^(f i))*‖ζ⁻¹^(f i/2)‖ₑ*
        nativeJetMass T κ (ρ/2) R R (dirs i) ((U-V) i)).trans
          (mul_le_mul' ((mul_le_mul' (mul_le_mul' le_rfl hPrice) hDiv).trans_eq (by norm_num)) le_rfl)
  · simp only [A, nativePositionContactAmplitude, dite_eq_right hD, Pi.sub_apply,
      sub_self, enorm_zero, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.WardMerger
