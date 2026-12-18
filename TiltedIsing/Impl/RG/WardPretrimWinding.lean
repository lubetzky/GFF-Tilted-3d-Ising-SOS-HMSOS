-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTrimFamilyWinding
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The normalized Wick output comparison consumes the same pretrim
weights as the positive ordinary winding series and the planar
absolute history estimate. -/
theorem wardTrimFamily_windingMass_le_of_pretrim (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
        (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (hf : ∀ i, Even (f i))
        (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
        (t r ρ : ℝ) [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
        (hr : 0 < r) (hρ : 0 ≤ ρ) (ζ : ℂ)
        (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
      (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i).variation) < ⊤) →
      (∀ i, (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) < ⊤) →
      let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
      let w (i : I) := ENNReal.ofReal ((a*Real.sqrt r)^(f i)*r^(ordinaryJetOrder (dirs i)))
      let A := nativePositionTrimFamily trim (nativePositionTrimGeometryT t r hr) ζ U
      let B := nativePositionTrimFamily trim nativePositionTrimGeometryP ζ V
      nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        t κ ρ (r/2) (r/2) (fun b => (trim b.1).directions b.2) (A-B) ≤
        C * ENNReal.ofReal (4/r^2*r^m) *
          ((∑' i, w i * ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i-V i).variation) +
            ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t))) *
              ∑' i, w i * ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) := by
  obtain ⟨C, hC, hTrim⟩ := wardTrimFamily_windingMass_le κ κ' hκ hκ'
  refine ⟨C, hC, ?_⟩
  intro I f m dirs trim hf hSlots t r ρ _ _ _ hr hρ ζ U V _ _ hU hV a w A B
  let s := r/2
  let price (i : I) := ‖ζ⁻¹^(f i/2)‖ₑ *
    ENNReal.ofReal (ρ^(f i) * (Real.sqrt s)^(f i) * s^(ordinaryJetOrder (dirs i)+m)/s^2)
  let factor := ENNReal.ofReal (4/r^2*r^m)
  let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t)))
  let J (i : I) := ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i-V i).variation
  let W (i : I) := ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation
  have hPrice (i : I) : price i ≤ factor*w i := by
    dsimp only [price, factor, w, s, a]
    rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_comm ..).le.trans
      (nativePositionPretrim_weight_le (f i) m (ordinaryJetOrder (dirs i)) (hf i) ρ r hρ hr ζ⁻¹)
  have hSum (x : I → ℝ≥0∞) : (∑' i, price i*x i) ≤ factor*(∑' i, w i*x i) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => (mul_le_mul' (hPrice i) le_rfl).trans_eq (mul_assoc _ _ _)
  refine (hTrim trim hSlots t r ρ hr hρ ζ U V hU hV).trans ?_
  change C*(∑' i, price i*J i) + C*(wind*(∑' i, price i*W i)) ≤
    C*factor*((∑' i, w i*J i)+wind*(∑' i, w i*W i))
  rw [mul_add]
  exact (add_le_add (mul_le_mul' le_rfl (hSum J))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hSum W)))).trans_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger
