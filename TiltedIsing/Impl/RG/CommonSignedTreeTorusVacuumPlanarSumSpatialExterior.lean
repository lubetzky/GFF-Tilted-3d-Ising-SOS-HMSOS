-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exhaustion with the two actual exterior convolution legs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- Pulling a covariance back through two summable spatial exterior
profiles commutes with finite spatial exhaustion. The pointwise
limit and a uniform entry bound suffice, since both exterior legs
remain in the domination. -/
theorem vacuumPlanarSpatial_exteriorPullback_tendsto
    {I : Type*} [DecidableEq I] (b w : I → ℂ)
    (K : (V : Finset I) → V → V → ℂ) (G : I → I → ℂ)
    (hb : Summable (fun x => ‖b x‖)) (hw : Summable (fun x => ‖w x‖))
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ V x y, ‖K V x y‖ ≤ M)
    (hG : ∀ x y, Tendsto
      (fun V : Finset I => if hx : x ∈ V then if hy : y ∈ V then
        K V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0) atTop (𝓝 (G x y))) :
    Tendsto (fun V : Finset I => ∑ x : V, ∑ y : V, b x * K V x y * w y)
      atTop (𝓝 (∑' p : I × I, b p.1 * G p.1 p.2 * w p.2)) := by
  let entry (V : Finset I) (x y : I) :=
    if hx : x ∈ V then if hy : y ∈ V then K V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0
  let row (V : Finset I) (p : I × I) := b p.1 * entry V p.1 p.2 * w p.2
  let bound (p : I × I) := (M * ‖b p.1‖) * ‖w p.2‖
  have hbound : Summable bound := by
    refine (summable_prod_of_nonneg (fun p => by dsimp only [bound]; positivity)).mpr ⟨?_, ?_⟩
    · intro x
      exact hw.mul_left (M * ‖b x‖)
    · simp only [bound, tsum_mul_left]
      exact (hb.mul_left M).mul_right _
  have hrow : ∀ V p, ‖row V p‖ ≤ bound p := by
    intro V p
    change ‖b p.1 * entry V p.1 p.2 * w p.2‖ ≤ M * ‖b p.1‖ * ‖w p.2‖
    rw [norm_mul, norm_mul, mul_comm M]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold entry
    split_ifs
    · exact hK _ _ _
    all_goals simpa only [norm_zero] using hM
  have hlim (p : I × I) :
      Tendsto (fun V => row V p) atTop (𝓝 (b p.1 * G p.1 p.2 * w p.2)) :=
    (tendsto_const_nhds.mul (hG p.1 p.2)).mul tendsto_const_nhds
  refine (tendsto_tsum_of_dominated_convergence hbound hlim
    (Eventually.of_forall hrow)).congr' (Eventually.of_forall fun V => ?_)
  have hV : (∑' p, row V p) = ∑ p ∈ V ×ˢ V, row V p := by
    apply tsum_eq_sum
    intro p hp
    by_cases hx : p.1 ∈ V
    · have hy : p.2 ∉ V := fun h => hp (Finset.mem_product.mpr ⟨hx,h⟩)
      simp [row, entry, hx, hy]
    · simp [row, entry, hx]
  rw [hV, Finset.sum_product]
  rw [← Finset.sum_coe_sort V (fun x => ∑ y ∈ V, row V (x,y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_coe_sort V (fun y => row V (x,y))]
  apply Finset.sum_congr rfl
  intro y _
  simp [row, entry, x.property, y.property]

end TiltedIsing.Impl.RG.Packet3

