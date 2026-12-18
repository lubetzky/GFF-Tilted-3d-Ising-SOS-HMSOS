-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
public import TiltedIsing.Impl.Reference.GMT20UVKineticPairing
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import Mathlib.Tactic

/-! # The signed C.3 two-point readout at the transported period -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

private theorem retainedProbe_apply (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (β : Bool × Bool) (p : Bool) (x : ℝ × ℝ) :
    packet7C3RetainedPositionProbe c L T a β x (phiIdx (irEquiv c L (⟨n, hn⟩, 1)) p) =
      if β.1 = true ∧ p = !β.2 then
        (if β.2 then -a⁻¹ else a⁻¹) * ((T : ℂ)^2)⁻¹ *
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then x else -x))
      else 0 := by
  classical
  unfold packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, phiIdx_inj,
    EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  by_cases hp : p = (!β.2)
  · simp only [hp, eq_self, and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true, decide_true]
    rcases β with ⟨w, b⟩
    cases w <;> cases b <;> simp <;> ring
  · simp [hp]

/-- The diagonal retained two-point coordinate reads the two ordered
allocations with opposite signs. The inverse field conversion contributes
two powers of `a⁻¹` and the Fourier probes use the transported period. -/
theorem packet7C3RetainedPositionProbe_quadratic
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (β₀ β₁ : Bool × Bool) (x y : ℝ × ℝ) :
    let j := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    (-((T : ℂ)^4)) * (basis _).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₀ x) *
        ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₁ y)) =
      a⁻¹ ^ 2 *
        (if β₀ = (true, true) ∧ β₁ = (true, false) then
          twoPointFourierPhase (adaptedMode T n) (y-x)
        else if β₀ = (true, false) ∧ β₁ = (true, true) then
          -twoPointFourierPhase (adaptedMode T n) (x-y)
        else 0) := by
  intro j
  rw [nativeExteriorCoord_pair]
  dsimp only [j]
  simp only [retainedProbe_apply]
  have hT' := Complex.ofReal_ne_zero.mpr hT.ne'
  have hscale (e f : ℂ) :
      (T : ℂ)^4 * (a⁻¹ * ((T : ℂ)^2)⁻¹ * e * (a⁻¹ * ((T : ℂ)^2)⁻¹ * f)) =
        a⁻¹ ^ 2 * (e * f) := by
    field_simp
  rcases β₀ with ⟨w₀, b₀⟩
  rcases β₁ with ⟨w₁, b₁⟩
  cases w₀ <;> cases w₁ <;> cases b₀ <;> cases b₁ <;>
    simp [← rawPhase_mul_opposite]
  · linear_combination (norm := ring_nf) hscale
      (Complex.exp (referenceDensityTorusRawFourierPhase T n y))
      (Complex.exp (referenceDensityTorusRawFourierPhase T n (-x)))
  · linear_combination (norm := ring_nf) hscale
      (Complex.exp (referenceDensityTorusRawFourierPhase T n x))
      (Complex.exp (referenceDensityTorusRawFourierPhase T n (-y)))

end TiltedIsing.Impl.Reference
