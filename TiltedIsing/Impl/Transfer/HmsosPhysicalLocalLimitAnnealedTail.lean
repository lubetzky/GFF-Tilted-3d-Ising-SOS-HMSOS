-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPhysicalWitnessTail
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedWitnessNode

/-! # Exponential displacement tail under reference and fiber sampling

§6.3.1 [`sec:hmsos-reconstruction`]. The physical reference witness average enters the
annealed inequality at the real threshold `Bβ * r`. The area factor
is bounded uniformly on the fixed compact slope set.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance hmsosAnnealedTailReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) :
    MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- The witness estimate and the annealed inequality give the two-term
tail for the full physical reference and fiber sampler, uniformly up to
the transverse period. -/
theorem hmsosAnnealedDisplacementTail_of_referenceWitnessTail
    (htail : HmsosPhysicalReferenceWitnessTail)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hβ : hmsosCompleteFiberNormalizationThreshold ≤ β, ∃ N : ℕ,
      ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ r : ℕ, 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          (hmsosAnnealedDisplacementMass β hβ
            (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂) r).toReal ≤
            C * Real.exp (-c * β * r) + C * Real.exp (-c * witnessBudget β * r) := by
  obtain ⟨Cw,cw,hCw,hcw,hw⟩ := hmsosPhysicalWitnessAlpha_of_referenceWitnessTail htail K hK
  obtain ⟨β₀,Ca,ca,hnorm,_,hCa,hca,ha⟩ := hmsosAnnealedDisplacementWitness_node
  obtain ⟨D,hD⟩ := hK.1.isBounded.exists_norm_le
  let A := 1 + 2 * max D 0
  refine ⟨max Ca (A*Cw), min ca cw, hCa.trans_le (le_max_left _ _),
    lt_min hca hcw, ?_⟩
  filter_upwards [hw, eventually_ge_atTop β₀, eventually_ge_atTop (4 : ℝ)] with
    β ⟨hR,N,hN⟩ hβ hfour
  obtain ⟨hR',N',hN'⟩ := ha K hK β hβ
  refine ⟨hnorm.trans hβ, max N N', fun n Θ₁ Θ₂ hn hsl r hr hrΘ => ?_⟩
  have hβpos : 0 < β := by linarith
  have hb : 2 ≤ witnessBudget β := by
    unfold witnessBudget witnessPowerScale
    rw [← Real.sqrt_eq_rpow]
    have hs : 2 ≤ Real.sqrt β := by
      have h := Real.sqrt_le_sqrt hfour
      have h4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
      rwa [h4] at h
    exact hs.trans (Nat.le_ceil _)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hbr : 2 ≤ witnessBudget β * r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hrR)]
  let ν := hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂
  have hν : IsProbabilityMeasure ν :=
    hmsosPhysicalFootprintReferenceMeasure_probability β hβpos n Θ₁ Θ₂
  have hfirst := (hN' n Θ₁ Θ₂ ((le_max_right _ _).trans hn) hsl ν hν r hr hrΘ).1
  have hsecond := hN n Θ₁ Θ₂ ((le_max_left _ _).trans hn) hsl (witnessBudget β * r) hbr
  let m : ℝ := (torusArea n Θ₁ Θ₂ : ℝ) / (n : ℝ)^2
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmA : m ≤ A := by
    let θ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    have hθ := hD θ hsl
    have h₁ := (le_abs_self θ.1).trans ((norm_fst_le θ).trans hθ)
    have h₂ := (le_abs_self θ.2).trans ((norm_snd_le θ).trans hθ)
    change m ≤ 1 + 2 * max D 0
    have he : m = 1 + θ.1 + θ.2 := by
      have hnR : ((n : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [m, θ, torusArea, Nat.cast_mul, Nat.cast_add, PNat.mk_coe]
      field_simp
    rw [he]
    linarith [le_max_left D 0]
  have he₁ : Real.exp (-ca * β * r) ≤ Real.exp (-(min ca cw) * β * r) :=
    Real.exp_le_exp.mpr (by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ca cw)) hβpos.le)
        (Nat.cast_nonneg r))
  have he₂ : Real.exp (-cw * (witnessBudget β * r)) ≤
      Real.exp (-(min ca cw) * witnessBudget β * r) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ca cw)) (by linarith))
      (Nat.cast_nonneg r)
  refine hfirst.trans (add_le_add ?_ ?_)
  · exact mul_le_mul (le_max_left _ _) he₁ (Real.exp_pos _).le
      (hCa.trans_le (le_max_left _ _)).le
  · calc
      m * hmsosWitnessAlpha β hR' ν (witnessBudget β * r) ≤
          m * (Cw * Real.exp (-cw * (witnessBudget β * r))) :=
        mul_le_mul_of_nonneg_left hsecond hm
      _ = (m*Cw) * Real.exp (-cw * (witnessBudget β * r)) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul
        ((mul_le_mul_of_nonneg_right hmA hCw.le).trans (le_max_right _ _))
        he₂ (Real.exp_pos _).le (hCa.trans_le (le_max_left _ _)).le

end
end TiltedIsing.Impl.Transfer
end
