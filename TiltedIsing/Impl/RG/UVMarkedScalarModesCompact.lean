-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVHigherScalarPairControl
public import TiltedIsing.Impl.RG.UVQuadraticModeFromSmoothed
public import TiltedIsing.Impl.RG.UVHigherScalarCompact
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

/-- Tested bounds on the smoothed two-source coefficients, with a coupling
fugacity fixed before the width, period, test and upper dilation. -/
@[expose] def Packet9UVCompactSmoothedPairBound (K : Set ℝ) (hpos : K ⊆ Ioi 0) : Prop :=
  ∃ γ > (0 : ℝ), ∀ w (hwK : w ∈ K) (T : ℝ) [Fact (0 < T)] (hT : 0 < T),
    1 ≤ T → ∀ (χ : Fin 2 → Bool) (F : (ℝ × ℝ) → ℂ),
      Measurable F → (∀ y, ‖F y‖ ≤ 1) →
      ∃ A ≥ (0 : ℝ), ∀ top M r,
        ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopSmoothed T w hT (hpos hwK) top M r χ]‖ * γ^r ≤ A

/-- The scalar mode series has coupling and source fugacities chosen before the period
and the Fourier transfers. Its prefactor can depend on the finite transfer list. -/
theorem packet9UV_markedScalarModes_bound_on_compact_of_smoothedPairing
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound K hpos) :
    ∃ b > (0 : ℝ), ∃ γ > (0 : ℝ),
      ∀ w (hwK : w ∈ K),
      let hw : 0 < w := hpos hwK
      ∀ {T : ℝ} (hT : 0 < T) [Fact (0 < T)] (_ : 1 ≤ T) {m : ℕ}
        (χ : Fin m → Bool) (n : Fin m → ℤ × ℤ),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (q r : ℕ) (hq : 0 < q) (a : Fin q → Fin m),
        ∀ top M, ENNReal.ofReal b^q * ENNReal.ofReal γ^r *
          ‖packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a)‖ₑ ≤ C := by
  classical
  obtain ⟨b₃, hb₃, γ₃, hγ₃, C₃, hC₃, hHigh⟩ :=
    packet9UV_higherScalarPair_control_on_compact K hK hpos ε hε hsmall
  obtain ⟨γ₂, hγ₂, h₂⟩ := hSmooth
  let b := min b₃ 1
  let γ := min γ₂ γ₃
  refine ⟨b, lt_min hb₃ zero_lt_one, γ, lt_min hγ₂ hγ₃, ?_⟩
  intro w hwK hw T hT _ hT₁ m χ n
  have hChoice (a : Fin 2 → Fin m) := packet9UV_quadraticMode_bound_of_smoothedPairing
    hw hT hT₁ (χ ∘ a) (n ∘ a) hγ₂ (h₂ w hwK T hT hT₁ (χ ∘ a))
  choose C₂ hC₂ H₂ using hChoice
  let A := ENNReal.ofReal ((volume : Measure (ReferenceUVSquareTorus T)).real univ) * C₃
  let C := A + ∑ a : Fin 2 → Fin m, C₂ a
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₃
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA,
    ENNReal.sum_ne_top.mpr (fun a _ => hC₂ a)⟩
  refine ⟨C, hC, ?_⟩
  intro q r hq a top M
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
    rw [hZero]; simp
  by_cases h2 : q = 2
  · subst q
    have hE (M : ℕ) : packet9UV_markedScalarMode hT hw top M r hq (χ ∘ a) (n ∘ a) =
        ∫ᵛ y, (∏ i, referenceUV_sourceFourierTest T ((n ∘ a) i) (y (.inr i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T w hT hw)
              top 0 M (χ ∘ a) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)] := by
      simp only [packet9UV_markedScalarMode, packet9UV_markedScalarAnchor, dite_eq_left rfl]
      rfl
    rw [hE]
    have hb₂ : ENNReal.ofReal b^2 ≤ 1 := pow_le_one₀ (by positivity)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hγ₂' : ENNReal.ofReal γ^r ≤ ENNReal.ofReal γ₂^r :=
      pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
    refine (mul_le_mul' (mul_le_mul' hb₂ hγ₂') le_rfl).trans ?_
    rw [one_mul]
    exact (H₂ a top M r).trans
      ((Finset.single_le_sum (f := C₂) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left zero_le))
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
  obtain ⟨hB, _⟩ := hHigh w hwK hT hT₁ top l (χ ∘ a) F hF hFn
  have hAnchor : packet9UV_markedScalarAnchor hq = (0 : Fin (l+3)) := by
    unfold packet9UV_markedScalarAnchor
    rw [dite_eq_right (by omega)]
    rfl
  simp only [packet9UV_markedScalarMode, hAnchor]
  refine (mul_le_mul' (mul_le_mul'
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_left b₃ 1)) _)
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_right γ₂ γ₃)) _))
    le_rfl).trans ((hB M r).trans ?_)
  exact le_add_of_nonneg_right zero_le

end TiltedIsing.Impl.RG.Weak51
