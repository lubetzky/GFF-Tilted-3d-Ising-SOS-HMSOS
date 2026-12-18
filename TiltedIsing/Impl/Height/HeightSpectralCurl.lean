-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralTorus
public import TiltedIsing.Impl.Height.HeightSpectralIdentity
import Mathlib.Tactic

/-!
# The curl identity for the spectral matrix of the height increments

From `ζ_1(x+e_2) - ζ_1(x) = ζ_2(x+e_1) - ζ_2(x)` (the proof of Theorem 5.54 [`thm:height-spectral-density`]) the
Fourier coefficients of `d_2 S_{1j} - d_1 S_{2j}` vanish, hence this function vanishes almost
everywhere on the torus. Indices are `0`-based here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate ComplexOrder

namespace TiltedIsing.Impl.Height
noncomputable section

local notation "Plane" => HeightTestPlane

local instance haarMeasureSpaceCurl : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilityCurl : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The torus index of a lattice vector. -/
def torusIdx (x : ℤ × ℤ) : Fin 2 → ℤ := ![x.1, x.2]

/-- The torus monomial of a lattice vector. -/
def torusPhase (x : ℤ × ℤ) (t : UnitAddTorus (Fin 2)) : ℂ := UnitAddTorus.mFourier (torusIdx x) t

theorem torusIdx_add (x y : ℤ × ℤ) : torusIdx (x + y) = torusIdx x + torusIdx y := by
  ext i; fin_cases i <;> rfl

theorem torusPhase_add (x y : ℤ × ℤ) (t : UnitAddTorus (Fin 2)) :
    torusPhase (x + y) t = torusPhase x t * torusPhase y t := by
  unfold torusPhase; rw [torusIdx_add, UnitAddTorus.mFourier_add]

theorem torusPhase_momentum (x : ℤ × ℤ) (p : Plane) :
    torusPhase x (momentumTorusPoint p) = heightTestPhase p x := by
  unfold torusPhase torusIdx
  rw [mFourier_momentumTorusPoint]
  rfl

/-- The torus form of the difference symbol `e^{ip_i} - 1`. -/
def torusDiff (i : Fin 2) (t : UnitAddTorus (Fin 2)) : ℂ := torusPhase (heightStep i) t - 1

theorem torusDiff_momentum (i : Fin 2) (p : Plane) :
    torusDiff i (momentumTorusPoint p) = heightDiff p i := by
  unfold torusDiff heightDiff; rw [torusPhase_momentum]

theorem continuous_torusPhase (x : ℤ × ℤ) : Continuous (torusPhase x) :=
  (UnitAddTorus.mFourier (torusIdx x)).continuous

theorem norm_torusPhase_le (x : ℤ × ℤ) (t : UnitAddTorus (Fin 2)) : ‖torusPhase x t‖ ≤ 1 := by
  have := (UnitAddTorus.mFourier (torusIdx x)).norm_coe_le_norm t
  rwa [UnitAddTorus.mFourier_norm] at this

theorem norm_torusDiff_le (i : Fin 2) (t : UnitAddTorus (Fin 2)) : ‖torusDiff i t‖ ≤ 2 := by
  unfold torusDiff
  calc ‖torusPhase (heightStep i) t - 1‖ ≤ ‖torusPhase (heightStep i) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by have := norm_torusPhase_le (heightStep i) t; simp at *; linarith

theorem continuous_torusDiff (i : Fin 2) : Continuous (torusDiff i) :=
  (continuous_torusPhase _).sub continuous_const

theorem memLp_torusDiff_mul {G : UnitAddTorus (Fin 2) → ℂ}
    (hG : MemLp G 2 (volume : Measure (UnitAddTorus (Fin 2)))) (i : Fin 2) :
    MemLp (fun t => torusDiff i t * G t) 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
  refine MemLp.of_le_mul (c := 2) hG ((continuous_torusDiff i).aestronglyMeasurable.mul
    hG.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_torusDiff_le i t) (norm_nonneg _)

theorem torusPhase_mul_torusDiff (x : ℤ × ℤ) (i : Fin 2) (t : UnitAddTorus (Fin 2)) :
    torusPhase x t * torusDiff i t = torusPhase (x + heightStep i) t - torusPhase x t := by
  unfold torusDiff
  rw [torusPhase_add]; ring

variable (μ : ProbabilityMeasure (ℤ × ℤ → ℤ))

theorem increment_bounded (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1) (x : ℤ × ℤ) (i : Fin 2) :
    ABounded μ (fun h => centeredHeightIncrement μ x i h) := by
  have := (pinned_bounded μ hpin hinc (x + heightStep i)).sub (pinned_bounded μ hpin hinc x)
  simpa [increment_eq] using this

theorem curl_ae_of_torusCovariance (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1)
    {G : Fin 2 → Fin 2 → UnitAddTorus (Fin 2) → ℂ}
    (hGL : ∀ i j, MemLp (G i j) 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hcovT : ∀ (x : ℤ × ℤ) (i j : Fin 2), ∫ t, torusPhase x t * G i j t =
      (((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ 0 j h
        ∂(μ : Measure (ℤ × ℤ → ℤ))) : ℝ) : ℂ)) (j : Fin 2) :
    ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
      torusDiff 1 t * G 0 j t = torusDiff 0 t * G 1 j t := by
  have hΨL : MemLp (fun t => torusDiff 1 t * G 0 j t - torusDiff 0 t * G 1 j t) 2
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (memLp_torusDiff_mul (hGL 0 j) 1).sub (memLp_torusDiff_mul (hGL 1 j) 0)
  have hint : ∀ x i j', Integrable (fun t => torusPhase x t * G i j' t)
      (volume : Measure (UnitAddTorus (Fin 2))) := fun x i j' =>
    integrable_mFourier_mul (torusIdx x) ((hGL i j').integrable (by norm_num))
  have hz := increment_bounded μ hpin hinc
  have hzm := measurable_increment μ
  have hcoef : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff
      (fun t => torusDiff 1 t * G 0 j t - torusDiff 0 t * G 1 j t) n = 0 := by
    intro n
    set x : ℤ × ℤ := (-(n 0), -(n 1)) with hx
    have hidx : torusIdx x = -n := by
      ext i; fin_cases i <;> rfl
    unfold UnitAddTorus.mFourierCoeff
    have e1 : ∀ t : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) t •
        (torusDiff 1 t * G 0 j t - torusDiff 0 t * G 1 j t) =
        (torusPhase (x + heightStep 1) t * G 0 j t - torusPhase x t * G 0 j t) -
        (torusPhase (x + heightStep 0) t * G 1 j t - torusPhase x t * G 1 j t) := by
      intro t
      have : UnitAddTorus.mFourier (-n) t = torusPhase x t := by unfold torusPhase; rw [hidx]
      rw [this, smul_eq_mul, mul_sub, ← mul_assoc, ← mul_assoc, torusPhase_mul_torusDiff,
        torusPhase_mul_torusDiff]
      ring
    simp_rw [e1]
    have iA1 : Integrable (fun t => torusPhase (x + heightStep 1) t * G 0 j t)
        (volume : Measure (UnitAddTorus (Fin 2))) := hint _ 0 j
    have iA2 : Integrable (fun t => torusPhase x t * G 0 j t)
        (volume : Measure (UnitAddTorus (Fin 2))) := hint _ 0 j
    have iA3 : Integrable (fun t => torusPhase (x + heightStep 0) t * G 1 j t)
        (volume : Measure (UnitAddTorus (Fin 2))) := hint _ 1 j
    have iA4 : Integrable (fun t => torusPhase x t * G 1 j t)
        (volume : Measure (UnitAddTorus (Fin 2))) := hint _ 1 j
    have e12 := integral_sub iA1 iA2
    have e34 := integral_sub iA3 iA4
    have e1234 := integral_sub (iA1.sub iA2) (iA3.sub iA4)
    simp only [Pi.sub_apply] at e1234
    rw [e1234, e12, e34, hcovT, hcovT, hcovT, hcovT]
    have hreal : (∫ h, centeredHeightIncrement μ (x + heightStep 1) 0 h *
          centeredHeightIncrement μ 0 j h ∂(μ : Measure (ℤ × ℤ → ℤ))) -
        (∫ h, centeredHeightIncrement μ x 0 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ))) -
        ((∫ h, centeredHeightIncrement μ (x + heightStep 0) 1 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ))) -
        (∫ h, centeredHeightIncrement μ x 1 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)))) = 0 := by
      have ib : ∀ y i, Integrable (fun h => centeredHeightIncrement μ y i h *
          centeredHeightIncrement μ 0 j h) (μ : Measure (ℤ × ℤ → ℤ)) := fun y i =>
        ((hz y i).mul (hz 0 j)).integrable ((hzm y i).mul (hzm 0 j))
      have r12 := integral_sub (ib (x + heightStep 1) 0) (ib x 0)
      have r34 := integral_sub (ib (x + heightStep 0) 1) (ib x 1)
      have r1234 := integral_sub ((ib (x + heightStep 1) 0).sub (ib x 0))
        ((ib (x + heightStep 0) 1).sub (ib x 1))
      simp only [Pi.sub_apply] at r1234
      rw [← r12, ← r34, ← r1234]
      have : ∀ h, centeredHeightIncrement μ (x + heightStep 1) 0 h *
            centeredHeightIncrement μ 0 j h - centeredHeightIncrement μ x 0 h *
            centeredHeightIncrement μ 0 j h -
          (centeredHeightIncrement μ (x + heightStep 0) 1 h * centeredHeightIncrement μ 0 j h -
            centeredHeightIncrement μ x 1 h * centeredHeightIncrement μ 0 j h) = 0 := by
        intro h
        simp only [centeredHeightIncrement, add_right_comm x (heightStep 1) (heightStep 0)]
        ring
      simp_rw [this]
      simp
    have : (((∫ h, centeredHeightIncrement μ (x + heightStep 1) 0 h *
          centeredHeightIncrement μ 0 j h ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) -
        (((∫ h, centeredHeightIncrement μ x 0 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ)) -
        ((((∫ h, centeredHeightIncrement μ (x + heightStep 0) 1 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ)) -
        (((∫ h, centeredHeightIncrement μ x 1 h * centeredHeightIncrement μ 0 j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ)))) = 0 := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, hreal,
        Complex.ofReal_zero]
    exact this
  have := ae_eq_zero_of_mFourierCoeff_eq_zero hΨL hcoef
  filter_upwards [this] with t ht
  simpa [sub_eq_zero] using ht

end

end TiltedIsing.Impl.Height
