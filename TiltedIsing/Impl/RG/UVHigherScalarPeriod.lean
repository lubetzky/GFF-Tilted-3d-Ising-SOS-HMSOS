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
fugacities as the period varies. Restoration costs only the torus area. -/
theorem packet9UV_higherScalarPair_control_uniformInPeriod
    {w : ℝ} (hw : 0 < w)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ b > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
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
  let K : Set ℝ := {w}
  have hK : K ⊆ Ioi 0 := fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hw
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, hC, h⟩ := packet9UVNativeHigherScalar_jointMass_on_compact
    K isCompact_singleton hK ε hε hsmall
  refine ⟨b, hb, γ, hγ, C, hC, ?_⟩
  intro T hT _ hT₁ top q χ F hF hFn H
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
    have hMass := (ENNReal.le_tsum q).trans (h w (Set.mem_singleton w) T hT hT₁ top M).1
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

/-- The scalar mode series has coupling and source fugacities chosen before the period
and the Fourier transfers. Its prefactor can depend on the finite transfer list. -/
theorem packet9UV_markedScalarModes_control_uniformInPeriod
    {w : ℝ} (hw : 0 < w)
    (top : NativeUVC3TopDilation) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ b > (0 : ℝ), ∃ γ > (0 : ℝ),
      ∀ {T : ℝ} (hT : 0 < T) [Fact (0 < T)] (_ : 1 ≤ T) {m : ℕ}
        (χ : Fin m → Bool) (n : Fin m → ℤ × ℤ),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (q r : ℕ) (hq : 0 < q) (a : Fin q → Fin m),
        (∀ M, ENNReal.ofReal b^q * ENNReal.ofReal γ^r *
          ‖packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a)‖ₑ ≤ C) ∧
        ∃ z : ℂ, Tendsto (fun M : ℕ =>
          packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a)) atTop (𝓝 z) := by
  classical
  obtain ⟨b₃, hb₃, γ₃, hγ₃, C₃, hC₃, hHigh⟩ :=
    packet9UV_higherScalarPair_control_uniformInPeriod hw ε hε hsmall
  obtain ⟨γ₂, hγ₂, h₂⟩ := packet9UV_quadraticMode_control_uniformInPeriod hw top
  let b := min b₃ 1
  let γ := min γ₂ γ₃
  refine ⟨b, lt_min hb₃ zero_lt_one, γ, lt_min hγ₂ hγ₃, ?_⟩
  intro T hT _ hT₁ m χ n
  have hChoice (a : Fin 2 → Fin m) := h₂ hT hT₁ (χ ∘ a) (n ∘ a)
  choose C₂ hC₂ H₂ HL₂ using hChoice
  let A := ENNReal.ofReal ((volume : Measure (ReferenceUVSquareTorus T)).real univ) * C₃
  let C := A + ∑ a : Fin 2 → Fin m, C₂ a
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₃
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA,
    ENNReal.sum_ne_top.mpr (fun a _ => hC₂ a)⟩
  refine ⟨C, hC, ?_⟩
  intro q r hq a
  by_cases h1 : q = 1
  · subst q
    have hZero (M : ℕ) : packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a) = 0 := by
      let : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
      have hv := (hPot T hT hT₁).continuous
      unfold packet9UV_markedScalarMode
      have hr := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) T hT w hw hv top 0 M
        (χ ∘ a) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr (packet9UV_markedScalarAnchor hq))
      simp only [Nat.cast_zero] at hr
      let : IsFiniteMeasure
          (0 : VectorMeasure ((Fin 0 ⊕ Fin 1) → ℝ × ℝ) ℂ).variation := by
        rw [VectorMeasure.variation_zero]
        infer_instance
      have hz : referenceUV_restoreCoefficient T
          (0 : VectorMeasure ((Fin 0 ⊕ Fin 1) → ℝ × ℝ) ℂ) = 0 := by
        simpa only [zero_smul] using referenceUV_restoreCoefficient_smul T (0 : ℂ)
          (0 : VectorMeasure ((Fin 0 ⊕ Fin 1) → ℝ × ℝ) ℂ)
      rw [hr, nativeUVC3TopCoefficient_oneSourceScalar_eq_zero T w hT hw hT₁,
        hz, VectorMeasure.integral_zero_vectorMeasure]
    exact ⟨fun M => by rw [hZero]; simp, 0, tendsto_const_nhds.congr fun M => (hZero M).symm⟩
  by_cases h2 : q = 2
  · subst q
    have hE (M : ℕ) : packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a) =
        ∫ᵛ y, (∏ i, referenceUV_sourceFourierTest T ((n ∘ a) i) (y (.inr i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T w hT hw)
              top 0 M (χ ∘ a) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)] := by
      simp only [packet9UV_markedScalarMode, packet9UV_markedScalarAnchor, dite_eq_left rfl]
      rfl
    refine ⟨fun M => ?_, ?_⟩
    · rw [hE]
      have hb₂ : ENNReal.ofReal b^2 ≤ 1 := pow_le_one₀ (by positivity)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
      have hγ₂' : ENNReal.ofReal γ^r ≤ ENNReal.ofReal γ₂^r :=
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
      refine (mul_le_mul' (mul_le_mul' hb₂ hγ₂') le_rfl).trans ?_
      rw [one_mul]
      exact (H₂ a M r).trans
        ((Finset.single_le_sum (f := C₂) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
          (le_add_of_nonneg_left zero_le))
    · obtain ⟨z, hz⟩ := HL₂ a r
      exact ⟨z, hz.congr fun M => (hE M).symm⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, q = l+3 := ⟨q-3, by omega⟩
  let F (y : (Fin 0 ⊕ Fin (l+3)) → ℝ × ℝ) :=
    ∏ i, referenceUV_sourceFourierTest T ((n ∘ a) i) (y (.inr i))
  have hF : Measurable F := by
    unfold F
    exact Finset.measurable_fun_prod _ fun i _ =>
      (referenceUV_sourceFourierTest_continuous T _).measurable.comp (measurable_pi_apply _)
  have hFn (y) : ‖F y‖ ≤ 1 := by
    rw [show ‖F y‖ = ∏ i, ‖referenceUV_sourceFourierTest T ((n ∘ a) i) (y (.inr i))‖ from
      norm_prod _ _]
    simp [referenceUV_sourceFourierTest_norm]
  obtain ⟨hB, hL⟩ := hHigh hT hT₁ top l (χ ∘ a) F hF hFn
  have hAnchor : packet9UV_markedScalarAnchor hq = (0 : Fin (l+3)) := by
    unfold packet9UV_markedScalarAnchor
    rw [dite_eq_right (by omega)]
    rfl
  simp only [packet9UV_markedScalarMode, hAnchor]
  refine ⟨fun M => ?_, hL r⟩
  refine (mul_le_mul' (mul_le_mul'
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_left b₃ 1)) _)
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_right γ₂ γ₃)) _))
    le_rfl).trans ((hB M r).trans ?_)
  exact le_add_of_nonneg_right zero_le

end TiltedIsing.Impl.RG.Weak51
