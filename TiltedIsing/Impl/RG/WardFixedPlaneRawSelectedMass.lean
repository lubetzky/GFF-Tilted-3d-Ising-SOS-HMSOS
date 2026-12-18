-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawWrappedTail
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusCanonicalDegrees

/-! # Finite exterior-degree selections recover the raw source-free mass -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

/-- A uniform bound for the canonical finite selections bounds the full
source-free raw mass, including both nonnegative infinite sums. -/
theorem mass_le_of_exteriorSelections
    (T κ F R : ℝ) [Fact (0 < T)] (hR : 0 ≤ R) (X : Rows) (τ B : ℝ≥0∞)
    (H : ∀ d : ℕ,
      let S := (Finset.range (d+1)).filter (fun f => 2 ≤ f)
      let U := S.image (referenceUV_exteriorPrefix d)
      ∀ hf : ∀ u : U, 2 ≤ u.val.card,
        τ * (∑' r, (ENNReal.ofReal R)^(r+2) * referenceUV_torusSelectedSteinerMass T κ F U
          (q := 0) (fun u _ β => X u.val.card (hf u) β r)) ≤ B) :
    τ * mass T κ F R X ≤ B := by
  classical
  let Bnd (f r : ℕ) := if hf : 2 ≤ f then
    ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(X f hf β r).variation else 0
  let W (f r : ℕ) := ENNReal.ofReal (F^f) * (ENNReal.ofReal R)^(r+2) * Bnd f r
  simpa only [mass, W, Bnd, ← ENNReal.ofReal_pow hR] using (show τ * (∑' f, ∑' r, W f r) ≤ B from by
    rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    simp_rw [← ENNReal.tsum_mul_left]
    let S := (Finset.range (n+1)).filter (fun f => 2 ≤ f)
    let U := S.image (referenceUV_exteriorPrefix n)
    have hc (f : ℕ) (hf : f ∈ S) : (referenceUV_exteriorPrefix n f).card = f :=
      referenceUV_exteriorPrefix_card (by have h := Finset.mem_range.mp (Finset.mem_filter.mp hf).1; omega)
    have hU (u : U) : 2 ≤ u.val.card := by
      obtain ⟨f, hf, he⟩ := Finset.mem_image.mp u.property
      rw [← he, hc f hf]
      exact (Finset.mem_filter.mp hf).2
    have hsel (r : ℕ) : referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
        (fun u _ β => X u.val.card (hU u) β r) =
        ∑ f ∈ S, ENNReal.ofReal (F^f) * Bnd f r := by
      unfold referenceUV_torusSelectedSteinerMass
      simp only [Fintype.sum_unique]
      have hterm (u : U) :
          (∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(X u.val.card (hU u) β r).variation) =
            Bnd u.val.card r := by simp only [Bnd, dif_pos (hU u)]
      simp_rw [hterm]
      rw [← Finset.attach_eq_univ, Finset.sum_attach U (fun u => ENNReal.ofReal (F^u.card) * Bnd u.card r)]
      unfold U
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl (fun f hf => by rw [hc f hf])
      · intro f hf g hg he
        have he' := congrArg Finset.card he
        rwa [hc f hf, hc g hg] at he'
    have hbound := H n hU
    change τ * (∑' r, (ENNReal.ofReal R)^(r+2) *
      referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
        (fun u _ β => X u.val.card (hU u) β r)) ≤ B at hbound
    simp_rw [hsel] at hbound
    calc
      _ ≤ ∑ f ∈ Finset.range (n+1), ∑' r, τ * W f r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · exact fun _ _ _ => zero_le
      _ = ∑ f ∈ S, ∑' r, τ * W f r := by
        unfold S
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : 2 ≤ f <;> simp [hf, W, Bnd]
      _ = ∑' r, ∑ f ∈ S, τ * W f r := by
        exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
      _ ≤ B := by
        refine le_trans (le_of_eq ?_) hbound
        simp_rw [← ENNReal.tsum_mul_left, Finset.mul_sum]
        refine tsum_congr fun r => Finset.sum_congr rfl fun f _ => ?_
        unfold W
        ac_rfl
  )

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
