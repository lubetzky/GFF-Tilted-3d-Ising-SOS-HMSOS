-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
public import TiltedIsing.Impl.RG.FirstIntegrationBlackForms
import Mathlib.Tactic

/-! # Common positive majorant for actual transformed fast kernels

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This helper constructs the majorant from the actual
three shifts of `g₀`. The analytic weighted summability of `g₀` remains
a separate obligation; it is not claimed here as a source result.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Euclidean length of a lattice displacement in the source convention. -/
@[expose] noncomputable def firstIntegrationLatticeLength (x : ℤ × ℤ) : ℝ :=
  momentumNorm (x.1,x.2)

 theorem firstIntegration_momentumNorm_add_le (x y : ℝ × ℝ) :
    momentumNorm (x+y) ≤ momentumNorm x+momentumNorm y := by
  have he (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1,q.2⟩ : ℂ)‖ := by
    simp [momentumNorm,Complex.norm_def,Complex.normSq_apply,pow_two]
  rw [he,he,he]
  have ha : (⟨(x+y).1,(x+y).2⟩ : ℂ) = (⟨x.1,x.2⟩ : ℂ)+(⟨y.1,y.2⟩ : ℂ) := rfl
  rw [ha]
  exact norm_add_le _ _

 theorem firstIntegrationSpatialWeight_add_le (a : ℝ) (ha : 0 ≤ a) (x y : ℤ × ℤ) :
    firstIntegrationSpatialWeight a (x+y) ≤
      firstIntegrationSpatialWeight a x*firstIntegrationSpatialWeight a y := by
  have ht : momentumNorm (((x+y).1 : ℝ),((x+y).2 : ℝ)) ≤
      momentumNorm ((x.1 : ℝ),(x.2 : ℝ))+momentumNorm ((y.1 : ℝ),(y.2 : ℝ)) := by
    simpa only [Prod.fst_add,Prod.snd_add,Int.cast_add,Prod.mk_add_mk] using
      firstIntegration_momentumNorm_add_le ((x.1 : ℝ),(x.2 : ℝ)) ((y.1 : ℝ),(y.2 : ℝ))
  have hs : Real.sqrt (momentumNorm (((x+y).1 : ℝ),((x+y).2 : ℝ))) ≤
      Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ)))+
        Real.sqrt (momentumNorm ((y.1 : ℝ),(y.2 : ℝ))) := by
    have h₁ := Real.sq_sqrt (momentumNorm_nonneg (((x+y).1 : ℝ),((x+y).2 : ℝ)))
    have h₂ := Real.sq_sqrt (momentumNorm_nonneg ((x.1 : ℝ),(x.2 : ℝ)))
    have h₃ := Real.sq_sqrt (momentumNorm_nonneg ((y.1 : ℝ),(y.2 : ℝ)))
    have h₄ := Real.sqrt_nonneg (momentumNorm (((x+y).1 : ℝ),((x+y).2 : ℝ)))
    have h₅ := Real.sqrt_nonneg (momentumNorm ((x.1 : ℝ),(x.2 : ℝ)))
    have h₆ := Real.sqrt_nonneg (momentumNorm ((y.1 : ℝ),(y.2 : ℝ)))
    nlinarith [mul_nonneg h₅ h₆]
  unfold firstIntegrationSpatialWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Weighted absolute summability is preserved by every finite lattice
shift. The proof keeps the Euclidean spatial weight of the source. -/
theorem firstIntegration_weightedSummable_shift {f : ℤ × ℤ → ℂ} {a : ℝ}
    (ha : 0 ≤ a)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x*‖f x‖)) (b : ℤ × ℤ) :
    Summable (fun x => firstIntegrationSpatialWeight a x*‖f (x+b)‖) := by
  have hinj : Function.Injective (fun x : ℤ × ℤ => x+b) := fun _ _ h => add_right_cancel h
  have hs := (hf.comp_injective hinj).mul_left
    (firstIntegrationSpatialWeight a (-b))
  apply hs.of_nonneg_of_le (fun x => by unfold firstIntegrationSpatialWeight; positivity)
  intro x
  have hw := firstIntegrationSpatialWeight_add_le a ha (x+b) (-b)
  simp only [add_neg_cancel_right] at hw
  calc
    _ ≤ (firstIntegrationSpatialWeight a (x+b)*firstIntegrationSpatialWeight a (-b))*‖f (x+b)‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = _ := by dsimp only [Function.comp_def]; ring

/-- A single positive, translation-invariant majorant for every subset
of the three neighbor contractions and all coefficients of modulus at
most one. The ordinary contraction is included as direction zero. -/
@[expose] noncomputable def firstIntegrationFastMajorant (D : FirstIntegrationCutoff)
    (x : ℤ × ℤ) : ℝ :=
  ∑ r : Fin 3, ‖firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖

 theorem firstIntegrationFastMajorant_nonneg (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    0 ≤ firstIntegrationFastMajorant D x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

 theorem firstIntegrationFastMajorant_dominates (D : FirstIntegrationCutoff)
    (J : Finset (Fin 3)) (c : Fin 3 → ℂ) (hc : ∀ r ∈ J, ‖c r‖ ≤ 1)
    (x : ℤ × ℤ) :
    ‖∑ r ∈ J, c r*firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖ ≤
      firstIntegrationFastMajorant D x := by
  calc
    _ ≤ ∑ r ∈ J, ‖c r*firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ J, ‖firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖ := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc r hr)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun _ _ _ => norm_nonneg _)

/-- The actual majorant has finite weighted norm whenever the ordinary
fast kernel does. This is only the finite-neighbor step of the source
node; the fast multiplier's Gevrey decay is not assumed proved. -/
theorem firstIntegrationFastMajorant_summable_of_fastKernel (D : FirstIntegrationCutoff)
    (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x*‖firstIntegrationFastKernel D x‖)) :
    Summable (fun x => firstIntegrationSpatialWeight a x*firstIntegrationFastMajorant D x) := by
  have hs (r : Fin 3) : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖) := by
    have h := firstIntegration_weightedSummable_shift ha hf (![ (0,0),(1,0),(0,1)] r)
    fin_cases r <;> simpa [fatPatternSymbolNeighbor,show (0,0) = (0 : ℤ × ℤ) from rfl] using h
  simpa only [firstIntegrationFastMajorant,Fin.sum_univ_three,mul_add] using
    ((hs 0).add (hs 1)).add (hs 2)

end TiltedIsing.Impl.RG
