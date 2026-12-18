-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryCarryLimit
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic

/-! # Signed summation of ordinary carry contacts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The carry contact series of fixed ordinary words converges in the
period to the signed plane contact series. The summable majorant is the
ordinary weighted plane mass at the observation shell. -/
theorem nativePositionOrdinaryCarryContacts_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I)
    (U : NativePositionWords labels) [∀ i, IsFiniteMeasure (U 0 i).variation]
    (R κ A : ℝ) (hR : 0 < R) (hκ : 0 < κ) (hA : 0 < A)
    (T : ι → {T : ℝ // 0 < T}) (hT : Tendsto (fun L => (T L).val) l atTop)
    (ζ : ℂ) (lab : NativePositionLocalLabel 0)
    (hMass : nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0) < ⊤) :
    Tendsto (fun L =>
      haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      haveI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
      ∑' i, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        (nativePositionTrimGeometryT (T L).val R hR) (labels.colors 0 i) ζ (U 0 i) lab)
      l (𝓝 (∑' i, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors 0 i) ζ (U 0 i) lab)) := by
  let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1 / R))) *
    ENNReal.ofReal ((min ((A * Real.sqrt R)^2) ((A * Real.sqrt R)^4) * min 1 R)⁻¹)
  let w (i : I 0) := (A * Real.sqrt R)^(labels.degree 0 i) *
    R^(ordinaryJetOrder (labels.directions 0 i))
  let mass (i : I 0) := ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 i).variation
  let price (i : I 0) := ENNReal.ofReal (w i / R^2) * mass i
  have hPrice : (∑' i, price i) < ⊤ := by
    simpa only [nativeJetPlaneFamilyMass, price, w, mass, mul_pow, Fin.val_zero, add_zero] using hMass
  have hC : C ≠ ⊤ := by dsimp [C]; finiteness
  have hEnv : (∑' i, (C * ENNReal.ofReal (R^2)) * price i) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hPrice.ne
  refine tendsto_tsum_of_enorm_le_envelope _ _ _ hEnv (Eventually.of_forall fun L i => ?_) (fun i => ?_)
  · have : Fact (0 < (T L).val) := ⟨(T L).property⟩
    have : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    have : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    have : Nonempty (Fin (labels.degree 0 i) ⊕ Fin (0 : Fin 2).val) :=
      ⟨.inl ⟨0, labels.positive 0 i⟩⟩
    have hTor : (∫⁻ x, referenceUV_torusSteinerWeight (R * (T L).val) κ (R • x)
        ∂(U 0 i).variation) ≤ mass i :=
      lintegral_mono fun x =>
        referencePlanar_torusSteinerWeight_le_planar _ κ hκ.le (R • x)
    refine (nativePositionContactAmplitudeT_enorm_le_engineeringMass
      (nativePositionCarryTrim labels i) (T L).val κ R A hR hκ hA
      (labels.colors 0 i) ζ (U 0 i) lab).trans ?_
    calc
      _ ≤ C * (ENNReal.ofReal (w i) * mass i) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hTor)
      _ = (C * ENNReal.ofReal (R^2)) * price i := by
        dsimp only [price]
        rw [mul_assoc C, ← mul_assoc (ENNReal.ofReal (R^2)),
          ← ENNReal.ofReal_mul (sq_nonneg R)]
        congr 2
        field_simp
  · have hMeasure : mass i < ⊤ := by
      have hp : ENNReal.ofReal (w i / R^2) ≠ 0 := by
        unfold w
        positivity
      have hi := (ENNReal.le_tsum (f := price) i).trans_lt hPrice
      exact lt_top_iff_ne_top.mpr fun ht => by
        dsimp only [price] at hi
        rw [ht, ENNReal.mul_top hp] at hi
        exact lt_irrefl _ hi
    exact nativePositionOrdinaryCarryContact_tendsto (nativePositionCarryTrim labels i)
      T hT hR hκ.le (U 0 i) hMeasure (labels.colors 0 i) ζ lab

end TiltedIsing.Impl.Reference.Packet7R1
