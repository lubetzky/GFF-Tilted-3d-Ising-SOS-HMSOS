-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Fat node activities in the rooted-tree criterion

See the proof of Proposition 5.12 [`prop:conditional-first-step`]. The fat activity uses the actual admissible fat-pattern
class and the proved `-P s/4` envelope, on its actual support of `s=2m`
vertices. This module transfers the parameter-step smallness theorem to
the support activity required by the rooted-tree recursion.
-/

public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Unweighted fat-node size envelope, after the fixed negative margin. -/
@[expose] noncomputable def firstTreeFatPatternActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (pressure : ℝ) (P : RGPlanarPattern) : ℝ≥0∞ :=
  if F.planarFat β ξ P then
    ENNReal.ofReal (Real.exp ((-pressure/2)*rgPlanarPatternSize P)) else 0

/-- The weighted fat-node activity equals the actual rooted envelope. -/
theorem firstTreeFatPatternActivity_weight {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (pressure v : ℝ) (hv : 0 ≤ v)
    (root : HexVertex) (P : RGPlanarPattern) :
    (if root ∈ rgPlanarPatternSupportFinset P then
      firstTreeFatPatternActivity F β ξ pressure P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (rgPlanarPatternSupportFinset P) else 0) =
      ENNReal.ofReal (firstRootedPatternWeight root (F.planarFat β ξ)
        (Real.exp (-pressure/2+2*v)) P) := by
  have hm : root ∈ rgPlanarPatternSupportFinset P ↔ root ∈ rgPlanarPatternSupport P.1 :=
    Set.ext_iff.mp (rgPlanarPatternSupportFinset_coe P) root
  rw [firstTreeExpWeight_ofReal v hv, rgPlanarPatternSupportFinset_card]
  unfold firstTreeFatPatternActivity firstRootedPatternWeight
  by_cases hroot : root ∈ rgPlanarPatternSupportFinset P
  · by_cases hfat : F.planarFat β ξ P
    · simp only [hroot,hm.mp hroot,hfat,and_self,ite_true]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · simp [hroot,hm.mp hroot,hfat]
  · simp [hroot,(not_congr hm).mp hroot]

/-- Exact rooted-sum transfer, justified by summability of the real
fat envelope. The support map need not be injective. -/
theorem firstTreeFatSupportActivity_rooted_sum {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (pressure v : ℝ) (hv : 0 ≤ v) (root : HexVertex)
    (hs : Summable (firstRootedPatternWeight root (F.planarFat β ξ)
      (Real.exp (-pressure/2+2*v)))) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstTreeSupportActivity rgPlanarPatternSupportFinset
        (firstTreeFatPatternActivity F β ξ pressure) S.val *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) =
      ENNReal.ofReal (firstFatRootedActivity F β ξ pressure v root) := by
  rw [firstTreeSupportActivity_rooted_sum]
  trans ∑' P : RGPlanarPattern, ENNReal.ofReal
    (firstRootedPatternWeight root (F.planarFat β ξ) (Real.exp (-pressure/2+2*v)) P)
  · apply tsum_congr
    intro P
    by_cases h : root ∈ rgPlanarPatternSupportFinset P <;>
      simpa only [h, ite_true, ite_false] using
        firstTreeFatPatternActivity_weight F β ξ pressure v hv root P
  exact (ENNReal.ofReal_tsum_of_nonneg
    (firstRootedPatternWeight_nonneg root _ _ (Real.exp_pos _).le) hs).symm

/-- At the fixed `v=P/16`, fat support activities become arbitrarily small
in the rooted criterion, uniformly over roots and admissible parameters. -/
theorem firstTreeFatSupportActivity_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (pressure : ℝ) (hP : 0 < pressure) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity rgPlanarPatternSupportFinset
          (firstTreeFatPatternActivity F β ξ pressure) S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S.val) ≤
            ENNReal.ofReal δ := by
  let q := Real.exp (-pressure/2+2*(pressure/16))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlim : Tendsto (fun β => Real.exp (F.epsilon β)*q) atTop (nhds q) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp F.epsilon_tendsto_zero).mul_const q
  have hq₁ := (tendsto_order.mp hlim).2 1 hq
  filter_upwards [hq₁,firstFatRootedActivity_small F pressure hP δ hδ] with β hqβ hsmall
  intro hβ ξ hξ root
  have hs := (firstRootedPatternActivity_le_of_counts root (F.planarFat β ξ) 0
    (Real.exp (F.epsilon β)) q (Real.exp_pos _).le (Real.exp_pos _).le hqβ
    (fun _ _ => Nat.zero_le _) (fun m => by
      simpa only [← Real.exp_nat_mul,mul_comm] using
        F.planar_fat_root_count β hβ ξ hξ root m)).1
  rw [firstTreeFatSupportActivity_rooted_sum F β ξ pressure (pressure/16)
    (by positivity) root hs]
  exact ENNReal.ofReal_le_ofReal (hsmall hβ ξ hξ root)

end TiltedIsing.Impl.RG
