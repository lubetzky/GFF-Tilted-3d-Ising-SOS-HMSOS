-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Twisted periodization on the actual lattice quotient

The ℓ¹ image-sum argument in the proof of Corollary 5.35 [`cor:infrared-torus`]. Parallel or twisted
boundary identifications do not change the lattice quotient carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Enumeration of each coset by its actual period subgroup. Mathlib's
coset equivalence chooses one lift and then adds subgroup elements.
-/
@[expose] noncomputable def infraredTorusImageEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) : ((ℤ × ℤ) ⧸ Γ) × Γ ≃ ℤ × ℤ :=
  Γ.addGroupEquivQuotientProdAddSubgroup.symm

/-- Twisted image periodization, in the local gauge determined by the
chosen coset lifts (the proof of Corollary 5.35 [`cor:infrared-torus`]). -/
@[expose] noncomputable def infraredTwistedPeriodization
    (Γ : AddSubgroup (ℤ × ℤ)) (phase : Γ → ℂ) (f : ℤ × ℤ → ℂ)
    (q : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∑' γ : Γ, phase γ * f (infraredTorusImageEquiv Γ (q, γ))

/-- Absolute convergence of every twisted image sum, on the genuine
lattice quotient, for every absolutely summable planar covariance. -/
theorem infraredTwistedPeriodization_summable
    (Γ : AddSubgroup (ℤ × ℤ)) (phase : Γ → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) (q : (ℤ × ℤ) ⧸ Γ) :
    Summable (fun γ : Γ => phase γ * f (infraredTorusImageEquiv Γ (q, γ))) := by
  have hnorm : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ => ‖f (infraredTorusImageEquiv Γ p)‖) :=
    hf.comp_injective (infraredTorusImageEquiv Γ).injective
  apply Summable.of_norm
  simpa only [norm_mul, hphase, one_mul] using hnorm.prod_factor q

/-- The torus ℓ¹ norm is no larger than the planar ℓ¹ norm, uniformly
in the unitary character and in the lattice shape and covolume. -/
theorem infraredTwistedPeriodization_l1_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : Γ → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ, ‖infraredTwistedPeriodization Γ phase f q‖) ≤
      ∑' x : ℤ × ℤ, ‖f x‖ := by
  have hnorm : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ => ‖f (infraredTorusImageEquiv Γ p)‖) :=
    hf.comp_injective (infraredTorusImageEquiv Γ).injective
  calc
    _ ≤ ∑ q : (ℤ × ℤ) ⧸ Γ, ∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ := by
      apply Finset.sum_le_sum
      intro q hq
      have habs : Summable (fun γ : Γ => ‖phase γ * f (infraredTorusImageEquiv Γ (q, γ))‖) := by
        simpa only [norm_mul, hphase, one_mul] using hnorm.prod_factor q
      simpa only [infraredTwistedPeriodization, norm_mul, hphase, one_mul] using norm_tsum_le_tsum_norm habs
    _ = ∑' p : ((ℤ × ℤ) ⧸ Γ) × Γ, ‖f (infraredTorusImageEquiv Γ p)‖ := by
      rw [hnorm.tsum_prod, tsum_fintype]
    _ = _ := (infraredTorusImageEquiv Γ).tsum_eq (fun x => ‖f x‖)

/-- Weighted periodization contracts ℓ¹ whenever the quotient weight is
bounded by the weight of every lift. The source's stretched-exponential
weight of torus distance has exactly this property (the proof of Corollary 5.35 [`cor:infrared-torus`]).
-/
theorem infraredTwistedPeriodization_weighted_l1_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : Γ → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖))
    (planeWeight : ℤ × ℤ → ℝ) (torusWeight : (ℤ × ℤ) ⧸ Γ → ℝ)
    (htorus : ∀ q, 0 ≤ torusWeight q)
    (hweight : ∀ q γ, torusWeight q ≤ planeWeight (infraredTorusImageEquiv Γ (q, γ)))
    (hweighted : Summable (fun x => planeWeight x * ‖f x‖)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ, torusWeight q * ‖infraredTwistedPeriodization Γ phase f q‖) ≤
      ∑' x : ℤ × ℤ, planeWeight x * ‖f x‖ := by
  have hnorm : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ => ‖f (infraredTorusImageEquiv Γ p)‖) :=
    hf.comp_injective (infraredTorusImageEquiv Γ).injective
  have hw : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ =>
      planeWeight (infraredTorusImageEquiv Γ p) * ‖f (infraredTorusImageEquiv Γ p)‖) :=
    hweighted.comp_injective (infraredTorusImageEquiv Γ).injective
  calc
    _ ≤ ∑ q : (ℤ × ℤ) ⧸ Γ, ∑' γ : Γ,
        planeWeight (infraredTorusImageEquiv Γ (q, γ)) * ‖f (infraredTorusImageEquiv Γ (q, γ))‖ := by
      apply Finset.sum_le_sum
      intro q hq
      have habs : Summable (fun γ : Γ => ‖phase γ * f (infraredTorusImageEquiv Γ (q, γ))‖) := by
        simpa only [norm_mul, hphase, one_mul] using hnorm.prod_factor q
      have hb : ‖infraredTwistedPeriodization Γ phase f q‖ ≤
          ∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ := by
        simpa only [infraredTwistedPeriodization, norm_mul, hphase, one_mul] using norm_tsum_le_tsum_norm habs
      calc
        _ ≤ torusWeight q * ∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ :=
          mul_le_mul_of_nonneg_left hb (htorus q)
        _ = ∑' γ : Γ, torusWeight q * ‖f (infraredTorusImageEquiv Γ (q, γ))‖ := (tsum_mul_left).symm
        _ ≤ _ := ((hnorm.prod_factor q).mul_left (torusWeight q)).tsum_le_tsum
          (fun γ => mul_le_mul_of_nonneg_right (hweight q γ) (norm_nonneg _)) (hw.prod_factor q)
    _ = ∑' p : ((ℤ × ℤ) ⧸ Γ) × Γ,
        planeWeight (infraredTorusImageEquiv Γ p) * ‖f (infraredTorusImageEquiv Γ p)‖ := by
      rw [hw.tsum_prod, tsum_fintype]
    _ = _ := (infraredTorusImageEquiv Γ).tsum_eq (fun x => planeWeight x * ‖f x‖)

end TiltedIsing.Impl.RG
