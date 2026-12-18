-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkConnectedResponse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesResponse
import Mathlib.Tactic

/-! # Bulk replacements in the connected series -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The bulk response starts at two children and sums absolutely over
the connected orders. Its cost contains one sourced input mass. -/
theorem sourcedBBFGridOrderChart_centered_sub_bulk_tsum_norm_le_of_point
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
    (u v : FiniteVolumeJetChart Γ) (w : SourcedJetChart Γ)
    (hsmall : Λ * max ‖u‖ ‖v‖ + s ^ 2 * P * ‖w‖ ≤ 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let center (b : FiniteVolumeJetChart Γ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
          (fun i => if a i then .sourced m e w else .bulk b)
    Summable (fun r => ‖center u r - center v r‖) ∧
      ‖∑' r, (center u r - center v r)‖ ≤ 2 * (Λ * ‖u - v‖ * ‖w‖) := by
  intro center
  let diff (r : ℕ) := center u r - center v r
  have hzero : diff 0 = 0 := by
    change (∑ a ∈ Finset.univ.erase (fun _ => false), _) -
      (∑ a ∈ Finset.univ.erase (fun _ => false), _) = 0
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h : ∀ i, a i = true := by
      intro i
      cases hi : a i
      · exfalso
        exact (Finset.ne_of_mem_erase ha) (funext fun j => by rw [show j = i from Fin.ext (by omega), hi])
      · rfl
    simp only [h, ite_true, sub_self]
  let A := Λ * ‖u - v‖ * ‖w‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (r : ℕ) : ‖diff (r + 1)‖ ≤ A * (1 / 2 : ℝ) ^ r := by
    have hb := sourcedBBFGridOrderChart_centered_sub_bulk_norm_le_of_point Γ (cap := cap)
      (r := r) τ hτ e κ ρ s cg Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint
      u v w hsmall hreserve
    change ‖diff (r + 1)‖ ≤ 4 * (1 / 2 : ℝ) ^ (r + 2) * A at hb
    rw [pow_add] at hb
    convert hb using 1 <;> ring
  have hs' : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have htail : Summable (fun r => ‖diff (r + 1)‖) :=
    (hs'.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hsum : Summable (fun r => ‖diff r‖) := (summable_nat_add_iff 1).mp htail
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hzero, norm_zero, zero_add]
  refine (htail.tsum_le_tsum hbound (hs'.mul_left A)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  ring

end TiltedIsing.Impl.RG
