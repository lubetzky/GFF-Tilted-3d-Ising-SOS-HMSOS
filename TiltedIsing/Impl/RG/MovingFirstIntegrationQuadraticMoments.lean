-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelfEnergyRegularity
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointContinuityHelper
import Mathlib.Tactic

/-! # Quadratic jets from the uniform anchored kernel bound

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The same weighted norm controls
the physical pair Fourier series and its first spatial moments.
One half of the stretched exponent remains in the common envelope.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A uniform anchored bound supplies a summable bound on every
fixed-position quadratic moment, even at a moving momentum. The constant
precedes the kernel family, its budget and the moving momentum. -/
theorem movingFirstStep_quadraticFourierMoment_of_anchoredNorm
    (a c : {x : ℝ // 0 < x}) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (U : Y → Finset FieldOccurrence → ℂ) (p : Y → ℝ × ℝ)
      (hU : ∀ S, Continuous fun y => U y S) (hp : Continuous p)
      (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ y, anchoredKernelNorm (U y) a c ≤ ENNReal.ofReal b)
      (M : (ℤ × ℤ) → ℂ)
      (hM : ∀ x, ‖M x‖ ≤ (1 + momentumNorm ((x.1 : ℝ), (x.2 : ℝ))) ^ n),
      let A (y : Y) :=
        ∑' x : ℤ × ℤ, U y (firstStepSelfEnergyPairSupport x) *
          Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) * M x
      Continuous A ∧ ∀ y, ‖A y‖ ≤ C*b := by
  let a₂ := a.val/2
  have ha₂ : 0 < a₂ := half_pos a.property
  obtain ⟨K,hK,hpoly⟩ := renormalizedSpatialWeight_le_stretched a₂ ha₂ n
  obtain ⟨S,hS,hsum⟩ := infrared_exp_sqrt_lattice_sum a₂ 1 ha₂ zero_lt_one
  have hs := hsum 1 zero_lt_one le_rfl
  simp only [one_mul, one_pow, div_one] at hs
  let C := (K * S) / c.val^2
  refine ⟨C, by dsimp [C]; positivity [c.property], ?_⟩
  intro Y inst U p hU hp b hb hbound M hM
  dsimp only
  let v (x : ℤ × ℤ) := momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
  let h (x : ℤ × ℤ) := K * (b / c.val^2) * Real.exp (-a₂ * Real.sqrt (v x))
  have hh : Summable h := hs.1.mul_left _
  have hpos : ∀ x, 0 ≤ h x := fun _ => by dsimp [h]; positivity
  have hdom (y : Y) (x : ℤ × ℤ) :
      ‖U y (firstStepSelfEnergyPairSupport x) *
        Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) * M x‖ ≤ h x := by
    let w := ‖U y (firstStepSelfEnergyPairSupport x)‖
    have hw : 0 ≤ w := norm_nonneg _
    let H (z : ℤ × ℤ) :=
      ENNReal.ofReal (‖U y (firstStepSelfEnergyPairSupport z)‖ * c.val^2 *
        Real.exp (a.val * Real.sqrt (1 + v z)))
    have hsum' : (∑' z, H z) ≤ ENNReal.ofReal b :=
      firstStepSelfEnergyPair_momentumWeighted_sum_le _ a c _ (hbound y)
    have hwt : w * c.val^2 * Real.exp (a.val * Real.sqrt (1 + v x)) ≤ b :=
      (ENNReal.ofReal_le_ofReal_iff hb).mp ((ENNReal.le_tsum x).trans hsum')
    have hr := Real.sqrt_le_sqrt (show v x ≤ 1 + v x by linarith)
    have hev : Real.exp (a.val * Real.sqrt (v x)) ≤
        Real.exp (a.val * Real.sqrt (1 + v x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr a.property.le)
    have hwt' : w * (c.val^2 * Real.exp (a.val * Real.sqrt (v x))) ≤ b := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hev (by positivity)).trans hwt
    have hden : 0 < c.val^2 * Real.exp (a.val * Real.sqrt (v x)) := by positivity [c.property]
    have hW := (le_div_iff₀ hden).2 hwt'
    have hphase :
        ‖Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [norm_mul, norm_mul, hphase, mul_one]
    calc
      _ ≤ w * (K * Real.exp (a₂ * Real.sqrt (v x))) :=
        mul_le_mul_of_nonneg_left ((hM x).trans (hpoly _ (momentumNorm_nonneg _))) hw
      _ ≤ (b / (c.val^2 * Real.exp (a.val * Real.sqrt (v x)))) *
          (K * Real.exp (a₂ * Real.sqrt (v x))) :=
        mul_le_mul_of_nonneg_right hW (by positivity)
      _ = _ := by
        dsimp [h]
        have he : Real.exp (a₂ * Real.sqrt (v x)) =
            Real.exp (-a₂ * Real.sqrt (v x)) * Real.exp (a.val * Real.sqrt (v x)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [a₂]
          ring
        rw [he]
        field_simp [c.property.ne', Real.exp_ne_zero]
  constructor
  · apply movingFirstIntegration_uniformSeriesContinuous _ h _ hh hdom
    intro x
    apply ((hU _).mul ?_).mul continuous_const
    apply Complex.continuous_exp.comp
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((show Continuous (fun k : ℝ × ℝ => momentumPairing k ((x.1 : ℝ), (x.2 : ℝ))) by
        unfold momentumPairing
        fun_prop).comp hp))
  · intro y
    have ht := (norm_tsum_le_tsum_norm (hh.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom y))).trans
      ((hh.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom y)).tsum_le_tsum (hdom y) hh)
    apply ht.trans
    dsimp [h]
    rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq
    dsimp [C]
    ring

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `movingFirstStep_quadraticFourierMoment_of_anchoredNorm`

```lean
theorem movingFirstStep_quadraticFourierMoment_of_anchoredNorm
    (a c : {x : ℝ // 0 < x}) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (U : Y → Finset FieldOccurrence → ℂ) (p : Y → ℝ × ℝ)
      (hU : ∀ S, Continuous fun y => U y S) (hp : Continuous p)
      (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ y, anchoredKernelNorm (U y) a c ≤ ENNReal.ofReal b)
      (M : (ℤ × ℤ) → ℂ)
      (hM : ∀ x, ‖M x‖ ≤ (1 + momentumNorm ((x.1 : ℝ), (x.2 : ℝ))) ^ n),
      let A (y : Y) :=
        ∑' x : ℤ × ℤ, U y (firstStepSelfEnergyPairSupport x) *
          Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) * M x
      Continuous A ∧ ∀ y, ‖A y‖ ≤ C*b
```

The coefficient and moving momentum continuity are `hU` and `hp`. The uniform anchored budget is `b`. The multiplier `M` allows a fixed polynomial degree, including the first coordinate moments. One constant chosen before the family bounds the moment series, which is continuous.
-/
