-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVMarkedScalarModesCompact
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedIterated
import Mathlib.Tactic

/-! # Finite-cutoff tested mass from the compact smoothed limit -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- Compare every smoothed coefficient with the compact UV limit. The same
comparison at the empty band bounds the mass of the limit itself. -/
theorem packet9UV_compactSmoothedPairBound
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    Packet9UVCompactSmoothedPairBound K hpos := by
  obtain ⟨κ, hκ, γ, hγ, A, hA, H⟩ :=
    nativeUVC3TopSmoothedSeries_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro w hwK T _ hT hT₁ χ F _ hF
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G := ENNReal.ofReal γ
  let X top M r := nativeUVC3TopSmoothed T w hT (hpos hwK) top M r χ
  obtain ⟨U, hU⟩ := H w hwK T hT hT₁ χ
  have hWeight (x : ℝ × ℝ) : 1 ≤ ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg x]))
      (Real.one_le_exp (by positivity))
  have hError (top M r) : G^r * (U r - X top M r).variation univ ≤ A := by
    refine (mul_le_mul' le_rfl ?_).trans ((ENNReal.le_tsum r).trans ((hU top M).trans ?_))
    · rw [← lintegral_one]
      exact lintegral_mono hWeight
    · exact mul_le_of_le_one_right'
        (pow_le_one₀ (by norm_num) (by norm_num [ENNReal.div_le_iff]))
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 (hpos hwK) le_rfl
  have hMass (r : ℕ) : G^r * (U r).variation univ ≤ A := by
    have hZero : X unit 0 r = 0 := smoothed_unit_empty w T hT (hpos hwK)
      (hPot T hT hT₁).continuous r χ
    simpa only [hZero, sub_zero] using hError unit 0 r
  have hTotal : A + A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA, hA⟩
  refine ⟨(A + A).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro top M r
  have hVar : (X top M r).variation univ ≤
      (U r).variation univ + (U r - X top M r).variation univ := by
    conv_lhs => rw [show X top M r = U r + -(U r - X top M r) by abel]
    simpa only [Measure.add_apply, VectorMeasure.variation_neg] using
      (VectorMeasure.variation_add_le (μ := U r) (ν := -(U r - X top M r)) univ)
  have hPair : ‖∫ᵛ y, F y ∂[B; X top M r]‖ₑ ≤ (X top M r).variation univ := by
    refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
    simp only [B, ContinuousLinearMap.opENorm_mul, one_mul]
    rw [← lintegral_one]
    exact lintegral_mono fun x => by rw [← ofReal_norm, ← ENNReal.ofReal_one]; gcongr; exact hF x
  have h := (mul_le_mul' le_rfl (hPair.trans hVar)).trans
    ((mul_add _ _ _).le.trans (add_le_add (hMass r) (hError top M r)))
  have hFin : G^r * ‖∫ᵛ y, F y ∂[B; X top M r]‖ₑ ≠ ⊤ := ne_top_of_le_ne_top hTotal h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, G, ENNReal.toReal_ofReal hγ.le,
    toReal_enorm, mul_comm] using (ENNReal.toReal_le_toReal hFin hTotal).mpr h

end TiltedIsing.Impl.RG.Weak51
