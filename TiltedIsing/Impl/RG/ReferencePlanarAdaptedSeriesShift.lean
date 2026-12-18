-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedF57
import Mathlib.Tactic

/-! # Coupling-series normalization for adapted marks

The width endpoint uses powers `g^(n+1)` whereas the transported frame
series uses `g^n`. The following comparison handles nonzero `g`; zero
coupling requires the zeroth coefficient separately.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- An absolutely convergent shifted coupling series also converges after
removing one nonzero coupling factor. -/
theorem referencePlanar_adaptedSeries_summable_of_shifted
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (h : (∑' n, (g^(n+1) • μ n).variation Set.univ) ≠ ⊤) :
    (∑' n, (g^n • μ n).variation Set.univ) ≠ ⊤ := by
  have hle : (∑' n, (g^n • μ n).variation Set.univ) ≤
      ‖g⁻¹‖ₑ * ∑' n, (g^(n+1) • μ n).variation Set.univ := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    have he : g^n • μ n = g⁻¹ • (g^(n+1) • μ n) := by
      rw [← smul_assoc]
      congr 1
      calc
        g^n = (g⁻¹ * g) * g^n := by simp [hg]
        _ = g⁻¹ * g^(n+1) := by rw [pow_succ]; ring
    rw [he]
    exact referencePlanar_variation_smul_univ_le _ _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top enorm_ne_top h) hle

/-- At zero coupling the unshifted series consists of its zeroth term. -/
theorem referencePlanar_adaptedSeries_summable_zero
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (h0 : (μ 0).variation Set.univ ≠ ⊤) :
    (∑' n, ((0 : ℂ)^n • μ n).variation Set.univ) ≠ ⊤ := by
  rw [tsum_eq_single 0]
  · simpa using h0
  · intro n hn
    have hp : (0 : ℂ)^n = 0 := zero_pow hn
    simp [hp]

/-- The adapted frame summability input follows from the shifted series and
the finite zeroth coefficient, including at zero rescaled coupling. -/
theorem referencePlanar_adaptedFrame_summable_of_shifted
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (h0 : ∀ (f : ℕ) (hf : 0 < f) (α : Fin f → Bool × Bool) N,
      (referencePlanar_widthCoefficient (r := 1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N (Sum.inl ⟨0, hf⟩)).variation Set.univ ≠ ⊤)
    (hshift : ∀ (f : ℕ) (hf : 0 < f) (α : Fin f → Bool × Bool) N,
      (∑' n, ((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true))^(n+1) • referencePlanar_widthCoefficient (r := n+1)
        (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, hf⟩)).variation Set.univ) ≠ ⊤) :
    ∀ (f : ℕ) (hf : 0 < f) (α : Fin f → Bool × Bool) N,
      (∑' n, ((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
        (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, hf⟩)).variation Set.univ) ≠ ⊤ := by
  intro f hf α N
  let z : ℂ := g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
    (c false * c true)
  let μ := fun n => referencePlanar_widthCoefficient (r := n+1)
    (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, hf⟩)
  change (∑' n, (z^n • μ n).variation Set.univ) ≠ ⊤
  by_cases hz : z = 0
  · rw [hz]
    exact referencePlanar_adaptedSeries_summable_zero μ (h0 f hf α N)
  · exact referencePlanar_adaptedSeries_summable_of_shifted μ z hz (hshift f hf α N)

end TiltedIsing.Impl.RG
