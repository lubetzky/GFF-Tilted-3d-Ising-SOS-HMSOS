-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryContactSeriesWinding
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The pretrim absolute and signed budgets justify all three ordinary
contact series, including the planar series on the moving prefix. -/
theorem wardOrdinaryContactSeries_summable_of_pretrimMass
    {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (raw : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (T R κ κ' ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation] :
    let G := nativePositionTrimGeometryT T R hR
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let w i := ENNReal.ofReal ((a*Real.sqrt R)^(f i)*R^(ordinaryJetOrder (dirs i)))
    let x i := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i).variation
    let d i := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i-V i).variation
    let y i := ∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(V i).variation
    (∑' i, w i*x i) < ⊤ → (∑' i, w i*d i) < ⊤ → (∑' i, w i*y i) < ⊤ →
    ∀ l : NativePositionLocalLabel 0,
      let A i := nativePositionContactAmplitude (m := 0) (trim i) G (raw i) ζ (U i) l
      let B i := nativePositionContactAmplitude (m := 0) (trim i) nativePositionTrimGeometryP (raw i) ζ (V i) l
      Summable A ∧ Summable B ∧ Summable (fun i => A i-B i) := by
  intro G a w x d y hx hd hy l A B
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hw (i : I) : w i ≠ 0 := by unfold w; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hX (i : I) : x i < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun i => w i*x i) i).trans_lt hx).ne (hw i)
  have hY (i : I) : y i < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun i => w i*y i) i).trans_lt hy).ne (hw i)
  let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹^(2 : ℕ)‖ₑ * (24*(1 + 2 * ENNReal.ofReal (1/R))) *
    ENNReal.ofReal ((min ((a*Real.sqrt R)^2) ((a*Real.sqrt R)^4) * min 1 R)⁻¹)
  have hA : Summable A := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hBound : (∑' i, ‖A i‖ₑ) ≤ C*(∑' i, w i*x i) := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i =>
        nativePositionContactAmplitudeT_enorm_le_engineeringMass (m := 0) (trim i)
          T κ R a hR hκ ha (raw i) ζ (U i) l
    exact (hBound.trans_lt (ENNReal.mul_lt_top (by dsimp only [C]; finiteness) hx)).ne
  let out := nativePositionLocalWordLabels.directions 0 l
  let p := ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) out)
  have hp : p ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact lt_of_lt_of_le (by positivity [half_pos hR]) (le_max_right _ _)
  let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
    ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
  have hDiff : Summable (fun i => A i-B i) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hBound : p*(∑' i, ‖A i-B i‖ₑ) ≤
        48*ENNReal.ofReal (4/R^2)*((∑' i, w i*d i)+3*(wind*(∑' i, w i*y i))) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, mul_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      have hSlots : Nonempty (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) :=
        ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
      have h := wardOrdinaryContact_atomWindingMass_le T R κ κ' ρ hR hκ.le hκ' hρ.le
        (hf i) (raw i) (trim i) ζ (U i) (V i) (hX i) (hY i) l
      change nativeJetMass (m := 0) T κ ρ (R/2) (R/2) out
        (VectorMeasure.dirac 0 (A i-B i)) ≤ 48*ENNReal.ofReal (4/R^2)*(w i*(d i+3*(wind*y i))) at h
      rw [nativeJetMass_dirac_contact hSlots] at h
      dsimp only [p, nativeJetContactWeight]
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
      refine h.trans_eq ?_
      simp only [mul_add]
      ac_rfl
    exact (ENNReal.lt_top_of_mul_ne_top_right (hBound.trans_lt (by dsimp only [wind]; finiteness)).ne hp).ne
  have hB : Summable B := by
    have h := hA.sub hDiff
    exact h.congr fun i => by simp only [sub_sub_cancel]
  exact ⟨hA, hB, hDiff⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
