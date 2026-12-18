-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeHigherScalarMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Weighted cutoff control of higher marked scalar coefficients -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

private theorem scalarOrder_le_mass (T : ℝ) [Fact (0 < T)] (κ : ℝ) (hκ : 0 ≤ κ)
    (γ : ℝ≥0∞) {m : ℕ} (hm : 0 < m)
    (W : ℕ → (Fin m → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin m) → ℝ × ℝ) ℂ) (r : ℕ) (χ : Fin m → Bool) :
    γ^r * (W r χ Fin.elim0).variation univ ≤ referenceUV_uvScalarSeries T κ γ W := by
  classical
  let : Nonempty (Fin 0 ⊕ Fin m) := ⟨.inr ⟨0, hm⟩⟩
  let H (χ : Fin m → Bool) (α : Fin 0 → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(W r χ α).variation
  unfold referenceUV_uvScalarSeries
  apply le_trans ?_ (ENNReal.le_tsum r)
  apply mul_le_mul' le_rfl
  change _ ≤ ∑ χ, ∑ α, H χ α
  have h0 : (W r χ Fin.elim0).variation univ ≤ H χ Fin.elim0 := by
    rw [← lintegral_one]
    exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ)
  exact h0.trans ((Finset.single_le_sum (f := H χ) (fun _ _ => zero_le) (Finset.mem_univ _)).trans
    (Finset.single_le_sum (f := fun χ => ∑ α, H χ α) (fun _ _ => zero_le) (Finset.mem_univ _)))

/-- Bounded tests of the full higher scalar coefficients have joint
source and coupling majorants and converge at each fixed admissible
period. The tests may resolve the full signed contact mass. -/
theorem packet9UV_higherScalarPair_control
    {T w : ℝ} (hT : 0 < T) [Fact (0 < T)] (hT₁ : 1 ≤ T) (hw : 0 < w)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ b > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (top : NativeUVC3TopDilation) (q : ℕ) (χ : Fin (q+3) → Bool)
        (F : ((Fin 0 ⊕ Fin (q+3)) → ℝ × ℝ) → ℂ), Measurable F → (∀ y, ‖F y‖ ≤ 1) →
        let H (M r : ℕ) := ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT
            (nativeUVTorusPotential T w hT hw) top 0 M χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]
        (∀ M r, ENNReal.ofReal b^(q+3) * ENNReal.ofReal γ^r * ‖H M r‖ₑ ≤ C) ∧
        ∀ r, ∃ z : ℂ, Tendsto (fun M => H M r) atTop (𝓝 z) := by
  classical
  let K : Set ℝ := {w}
  have hK : K ⊆ Ioi 0 := fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hw
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, hC, h⟩ := packet9UVNativeHigherScalar_jointMass_on_compact
    K isCompact_singleton hK ε hε hsmall
  let R := (volume : Measure (ReferenceUVSquareTorus T)).real univ
  refine ⟨b, hb, γ, hγ, ENNReal.ofReal R * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩
  intro top q χ F hF hFn H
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
  have hG₀ (r) : G r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb).ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne')
  have hGtop (r) : G r ≠ ⊤ := by dsimp [G]; finiteness
  have hBound (μ : VectorMeasure Ω ℂ) :
      ‖∫ᵛ x, Test x ∂[B; μ]‖ₑ ≤ ENNReal.ofReal R * μ.variation univ := by
    refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
    simp only [B, ContinuousLinearMap.opENorm_mul, one_mul]
    rw [← lintegral_const]
    exact lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hn x)
  have hAbs (M r : ℕ) : G r * (W M r χ Fin.elim0).variation univ ≤ C := by
    have hOrder := scalarOrder_le_mass T κ hκ.le (ENNReal.ofReal γ) (by omega)
      (W M) r χ
    have hMass := (ENNReal.le_tsum q).trans (h w (Set.mem_singleton w) T hT hT₁ top M).1
    refine le_trans ?_ hMass
    dsimp only [G]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl hOrder
  refine ⟨fun M r => ?_, fun r => ?_⟩
  · rw [hRead]
    exact (mul_le_mul' le_rfl (hBound _)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (hAbs M r))
  · have hDiff (M : ℕ) : G r * (W (M+1) r χ Fin.elim0 - W M r χ Fin.elim0).variation univ ≤
        C * (3/4 : ℝ≥0∞)^M := by
      have hOrder := scalarOrder_le_mass T κ hκ.le (ENNReal.ofReal γ) (by omega)
        (fun r χ α => W (M+1) r χ α - W M r χ α) r χ
      have hMass := (ENNReal.le_tsum q).trans
        ((h w (Set.mem_singleton w) T hT hT₁ top M).2 top (M+1) (Nat.le_succ M))
      refine le_trans ?_ hMass
      dsimp only [G]
      rw [mul_assoc]
      exact mul_le_mul' le_rfl hOrder
    have hDiff' (M : ℕ) : (W (M+1) r χ Fin.elim0 - W M r χ Fin.elim0).variation univ ≤
        ((G r)⁻¹*C) * (3/4 : ℝ≥0∞)^M := by
      have h' := mul_le_mul' (le_refl ((G r)⁻¹)) (hDiff M)
      rwa [ENNReal.inv_mul_cancel_left (hG₀ r) (hGtop r), ← mul_assoc] at h'
    let D : ℝ≥0∞ := ENNReal.ofReal R * ((G r)⁻¹*C)
    have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hG₀ r)) hC)
    have hStep (M : ℕ) : dist (H M r) (H (M+1) r) ≤ D.toReal * (3/4 : ℝ)^M := by
      let : Nonempty (Fin (r+(q+3))) := ⟨⟨0, by omega⟩⟩
      let : IsFiniteMeasure (W M r χ Fin.elim0).variation :=
        topCoefficient_finiteVariation T hT w hw hv top 0 M χ Fin.elim0 (.inr 0)
      let : IsFiniteMeasure (W (M+1) r χ Fin.elim0).variation :=
        topCoefficient_finiteVariation T hT w hw hv top 0 (M+1) χ Fin.elim0 (.inr 0)
      rw [dist_comm, dist_eq_norm, hRead, hRead, ← VectorMeasure.integral_sub_vectorMeasure
        (Integrable.of_bound hTest.aestronglyMeasurable R (Eventually.of_forall hn))
        (Integrable.of_bound hTest.aestronglyMeasurable R (Eventually.of_forall hn))]
      have hy := (hBound _).trans (mul_le_mul' (le_refl (ENNReal.ofReal R)) (hDiff' M))
      rw [← mul_assoc] at hy
      change _ ≤ D * (3/4 : ℝ≥0∞)^M at hy
      have ht := (ENNReal.toReal_le_toReal (by finiteness)
        (ENNReal.mul_ne_top hD (ENNReal.pow_ne_top (by finiteness)))).mpr hy
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div] using ht
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) hStep)

end TiltedIsing.Impl.RG.Weak51
