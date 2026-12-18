-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartConnectedResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedDegreeSum
import Mathlib.Tactic

/-! # Connected-series response on a fixed torus shell -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The one-child response sums absolutely in the connected order.
The unary contribution costs four and the branching sum costs two. -/
theorem sourcedBBFGridOrderChart_centered_sub_tsum_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {cap m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (e : Fin m → Q[Γ]) (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hcg : 0 < cg) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (ζ : ℂ) (hζ : ζ ≠ 0) (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (b : FiniteVolumeJetChart Γ) (u v : SourcedJetChart Γ)
    (hsmall : Λ * ‖b‖ + s ^ 2 * P * max ‖u‖ ‖v‖ ≤ 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let center (w : SourcedJetChart Γ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
          (fun i => if a i then .sourced m e w else .bulk b)
    Summable (fun r => ‖center u r - center v r‖) ∧
      ‖∑' r, (center u r - center v r)‖ ≤ 6 * ‖u - v‖ := by
  intro center
  let diff (r : ℕ) := center u r - center v r
  have hbound (r : ℕ) :
      ‖diff r‖ ≤
        (if r = 0 then 4 else 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)) *
          ((r + 1 : ℕ) * ‖u - v‖) :=
    sourcedBBFGridOrderChart_centered_sub_norm_le_of_point Γ (cap := cap) (r := r) τ hτ e
      κ ρ s cg Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint b u v hsmall hreserve
  have hzero : ‖diff 0‖ ≤ 4 * ‖u - v‖ := by
    simpa only [ite_true, Nat.zero_add, Nat.cast_one, one_mul] using hbound 0
  obtain ⟨hsum, htail⟩ := sourcedMixedPinned_branching_series_le_of_order_bounds 1 ‖u - v‖
    zero_le_one (norm_nonneg _) (fun k => ‖diff (k + 1)‖) (fun k => norm_nonneg _) (by
      intro k
      simpa only [Nat.succ_ne_zero, ite_false, show k + 2 - 1 = k + 1 from rfl, one_mul] using hbound (k + 1))
  have hnorm : Summable (fun r => ‖diff r‖) := (summable_nat_add_iff 1).mp hsum
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  rw [← hnorm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  linarith

end TiltedIsing.Impl.RG
