-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVHigherScalarPairControl
public import TiltedIsing.Impl.RG.UVQuadraticModePeriod
public import TiltedIsing.Impl.RG.UVMarkedScalarModes
import all TiltedIsing.Impl.RG.UVHigherScalarPairControl

public import TiltedIsing.Impl.RG.UVNativeHigherScalarMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceVanishing
import Mathlib.Tactic

/-! # Weighted cutoff control of higher marked scalar coefficients -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- Bounded tests of higher scalar orders preserve the joint coupling and source
fugacities as the width and period vary. Restoration costs only the torus area. -/
theorem packet9UV_higherScalarPair_control_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ b > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (w : ℝ) (hwK : w ∈ K),
      let hw : 0 < w := hpos hwK
      ∀ {T : ℝ} (hT : 0 < T) [Fact (0 < T)] (_ : 1 ≤ T)
        (top : NativeUVC3TopDilation) (q : ℕ) (χ : Fin (q+3) → Bool)
        (F : ((Fin 0 ⊕ Fin (q+3)) → ℝ × ℝ) → ℂ), Measurable F → (∀ y, ‖F y‖ ≤ 1) →
        let H (M r : ℕ) := ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT
            (nativeUVTorusPotential T w hT hw) top 0 M χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]
        (∀ M r, ENNReal.ofReal b^(q+3) * ENNReal.ofReal γ^r * ‖H M r‖ₑ ≤
            ENNReal.ofReal ((volume : Measure (ReferenceUVSquareTorus T)).real univ) * C) ∧
        ∀ r, ∃ z : ℂ, Tendsto (fun M => H M r) atTop (𝓝 z) := by
  classical
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, hC, h⟩ := packet9UVNativeHigherScalar_jointMass_on_compact
    K hK hpos ε hε hsmall
  refine ⟨b, hb, γ, hγ, C, hC, ?_⟩
  intro w hwK hw T hT _ hT₁ top q χ F hF hFn H
  let R := (volume : Measure (ReferenceUVSquareTorus T)).real univ
  let Ω := (Fin 0 ⊕ Fin (q+3)) → ℝ × ℝ
  let W (M r : ℕ) (χ : Fin (q+3) → Bool) (α : Fin 0 → Bool × Bool) :=
    nativeUVC3TopCoefficient T w hT hw top 0 M r χ α (.inr 0)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let Test := fun y : Ω => ∫ a : ReferenceUVSquareTorus T,
    F (referenceUV_restoreLift T (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (a,y))
  obtain ⟨hTest, hTestn⟩ := c3RestoredTest_measurable_bounded T F hF 1 hFn
  have hn (x : Ω) : ‖Test x‖ ≤ R := by simpa only [one_mul] using hTestn x
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := (hPot T hT hT₁).continuous
  have hRead (M r : ℕ) : H M r = ∫ᵛ x, Test x ∂[B; W M r χ Fin.elim0] := by
    let : Nonempty (Fin (r+(q+3))) := ⟨⟨0, by omega⟩⟩
    let : IsFiniteMeasure (W M r χ Fin.elim0).variation :=
      topCoefficient_finiteVariation T hT w hw hv top 0 M χ Fin.elim0 (.inr 0)
    unfold H
    have hr := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
      T hT w hw hv top 0 M χ Fin.elim0 (.inr 0)
    simp only [Nat.cast_zero] at hr
    rw [hr]
    exact referenceUV_restoreCoefficient_complexPair T _ F hF 1 hFn
  let G (r : ℕ) := ENNReal.ofReal b^(q+3) * ENNReal.ofReal γ^r
  have hBound (μ : VectorMeasure Ω ℂ) :
      ‖∫ᵛ x, Test x ∂[B; μ]‖ₑ ≤ ENNReal.ofReal R * μ.variation univ := by
    refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
    simp only [B, ContinuousLinearMap.opENorm_mul, one_mul]
    rw [← lintegral_const]
    exact lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hn x)
  have hAbs (M r : ℕ) : G r * (W M r χ Fin.elim0).variation univ ≤ C := by
    have hOrder := scalarOrder_le_mass T κ hκ.le (ENNReal.ofReal γ) (by omega)
      (W M) r χ
    have hMass := (ENNReal.le_tsum q).trans (h w hwK T hT hT₁ top M).1
    refine le_trans ?_ hMass
    dsimp only [G]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl hOrder
  refine ⟨fun M r => ?_, ?_⟩
  · rw [hRead]
    exact (mul_le_mul' le_rfl (hBound _)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (hAbs M r))
  · obtain ⟨_, _, _, _, _, _, hLimit⟩ := packet9UV_higherScalarPair_control hT hT₁ hw ε hε hsmall
    exact (hLimit top q χ F hF hFn).2

end TiltedIsing.Impl.RG.Weak51
