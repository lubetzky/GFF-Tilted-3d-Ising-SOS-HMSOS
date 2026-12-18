-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportActivity
public import TiltedIsing.Impl.RG.FirstParameterLimits
import Mathlib.Tactic

/-! # Rooted tree criterion for the actual thin input activities

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The small real rooted sums from the parameter step
are transferred to the extended nonnegative support activity used by
the rooted-tree lemma. Infinite sums are justified by the actual rooted
pattern counts, rather than interpreting an unsummable real sum as zero.
-/

public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The exponential support weight agrees with the real source weight. -/
theorem firstTreeExpWeight_ofReal {X : Type*} (v : ℝ) (hv : 0 ≤ v) (S : Finset X) :
    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S =
      ENNReal.ofReal (Real.exp (v*S.card)) := by
  unfold TiltedIsing.Impl.rootedTreeExpWeight
  have he : ((ENNReal.ofReal v * S.card : ℝ≥0∞) : EReal) = (v*S.card : ℝ) := by
    rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hv]
    simp
  rw [he, EReal.exp_coe]

/-- The thin node's unweighted size envelope on its actual support. -/
@[expose] noncomputable def firstTreeThinPatternActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K : ℝ) (P : RGPlanarPattern) : ℝ≥0∞ :=
  ENNReal.ofReal ((K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P))

/-- Thin activity with its rooted exponential support weight is exactly
the rooted real envelope from the parameter step. -/
theorem firstTreeThinPatternActivity_weight {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K v : ℝ) (hv : 0 ≤ v)
    (root : HexVertex) (P : RGPlanarPattern) :
    (if root ∈ rgPlanarPatternSupportFinset P then
      firstTreeThinPatternActivity F β K P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (rgPlanarPatternSupportFinset P) else 0) =
      ENNReal.ofReal (firstRootedPatternWeight root (fun _ => True)
        ((K*rgFermionThinRate F β)^2*Real.exp (2*v)) P) := by
  have hm : root ∈ rgPlanarPatternSupportFinset P ↔ root ∈ rgPlanarPatternSupport P.1 := by
    exact Set.ext_iff.mp (rgPlanarPatternSupportFinset_coe P) root
  rw [firstTreeExpWeight_ofReal v hv, rgPlanarPatternSupportFinset_card]
  unfold firstRootedPatternWeight firstTreeThinPatternActivity
  by_cases hroot : root ∈ rgPlanarPatternSupportFinset P
  · simp only [hroot, hm.mp hroot, true_and, and_self, ite_true]
    rw [pow_mul]
    rw [← ENNReal.ofReal_mul (pow_nonneg (sq_nonneg _) _)]
    congr 1
    rw [mul_pow ((K*rgFermionThinRate F β)^2) (Real.exp (2*v)) (rgPlanarPatternSize P)]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · simp only [hroot, (not_congr hm).mp hroot, false_and, ite_false, ENNReal.ofReal_zero]

/-- Exact transfer of the summable thin rooted envelope to its support
activity, with all pattern multiplicities preserved. -/
theorem firstTreeThinSupportActivity_rooted_sum {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K v : ℝ) (hv : 0 ≤ v) (root : HexVertex)
    (hs : Summable (firstRootedPatternWeight root (fun _ => True)
      ((K*rgFermionThinRate F β)^2*Real.exp (2*v)))) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstTreeSupportActivity rgPlanarPatternSupportFinset (firstTreeThinPatternActivity F β K) S.val *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) =
      ENNReal.ofReal (firstThinRootedActivity F β K v root) := by
  rw [firstTreeSupportActivity_rooted_sum]
  trans ∑' P : RGPlanarPattern, ENNReal.ofReal
    (firstRootedPatternWeight root (fun _ => True)
      ((K*rgFermionThinRate F β)^2*Real.exp (2*v)) P)
  · apply tsum_congr
    intro P
    by_cases h : root ∈ rgPlanarPatternSupportFinset P <;>
      simpa only [h, ite_true, ite_false] using
        firstTreeThinPatternActivity_weight F β K v hv root P
  exact (ENNReal.ofReal_tsum_of_nonneg
    (firstRootedPatternWeight_nonneg root _ _ (by positivity)) hs).symm

/-- The actual thin support activities satisfy an arbitrarily small
anchored tree criterion, uniformly in roots and admissible parameters.
This is the thin contribution to Step 5 of the proof of Proposition 5.12 [`st:first-trees`], before tree enumeration. -/
theorem firstTreeThinSupportActivity_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K v δ : ℝ) (hv : 0 ≤ v) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity rgPlanarPatternSupportFinset
          (firstTreeThinPatternActivity F β K) S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal δ := by
  let q := fun β => (K*rgFermionThinRate F β)^2*Real.exp (2*v)
  have hq : Tendsto q atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => (K*x)^2*Real.exp (2*v)) 0 := by fun_prop
    simpa [Function.comp_def] using hc.tendsto.comp (rgFermionThinRate_tendsto_zero F)
  have ht : Tendsto (fun β => F.C₀*q β) atTop (nhds 0) := by
    simpa using hq.const_mul F.C₀
  have hf : Tendsto (fun β => Real.exp (F.epsilon β)*q β) atTop (nhds 0) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp F.epsilon_tendsto_zero).mul hq
  have ht₁ := (tendsto_order.mp ht).2 1 (by norm_num)
  have hf₁ := (tendsto_order.mp hf).2 1 (by norm_num)
  filter_upwards [ht₁,hf₁,firstThinRootedActivity_small F K v δ hδ] with β htβ hfβ hsmall
  intro hβ ξ hξ root
  have hs := (firstRootedAllPatternActivity_le F β hβ ξ hξ root (q β)
    (by dsimp [q]; positivity) htβ hfβ).1
  rw [firstTreeThinSupportActivity_rooted_sum F β K v hv root hs]
  exact ENNReal.ofReal_le_ofReal (hsmall hβ ξ hξ root)

end TiltedIsing.Impl.RG
