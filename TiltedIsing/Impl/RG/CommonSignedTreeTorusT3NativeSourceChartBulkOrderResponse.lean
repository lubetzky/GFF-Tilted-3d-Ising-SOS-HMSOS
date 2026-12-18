-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkResponseMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass

/-! # Degree summation for a bulk replacement -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the degree vectors for a marked bulk child while keeping the
sourced root in the allocation. The changed child is distinct from the
root, so the bound only needs the branching reserve. -/
theorem sourcedBBFGridOrderChart_sub_update_bulk_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut r cap : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (eOut : Fin mOut → Q[Γ]) (κ ρ s cg Λ P : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (ζ : ℂ) (hζ : ζ ≠ 0)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (c : Fin (r + 1) → SourcedBBFChild Γ) (root i : Fin (r + 1))
    (hri : root ≠ i) (hroot : (c root).IsSourced) (u v : FiniteVolumeJetChart Γ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let c' := Function.update c i (.bulk (u - v))
    Set.range eOut ⊆ ⋃ j, Set.range (c' j).src →
    let f := sourcedBBFGridOrderChart Γ cap τ eOut κ ρ s cg hρ hs ζ g
    let pins := (Finset.univ : Finset {j : Fin (r + 1) // j ≠ root}).filter
      (fun j => (c' j.val).IsSourced)
    ‖f (Function.update c i (.bulk u)) - f (Function.update c i (.bulk v))‖ ≤
      (4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)) *
      (((s ^ 2 * P) ^ pins.card * Λ ^ (r - pins.card)) *
        (‖u - v‖ * ∏ j : {j : Fin (r + 1) // j ≠ i}, ∑ d : Fin cap, (c j.val).degreeMass d.val)) := by
  intro c' hOut f pins
  have hn : 2 ≤ r + 1 := by
    by_contra! h
    have hr : r = 0 := by omega
    subst r
    exact hri (Fin.ext (by omega))
  let K : ℝ := 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)
  let L : ℝ := (s ^ 2 * P) ^ pins.card * Λ ^ (r - pins.card)
  let M (j : Fin (r + 1)) (d : Fin cap) :=
    if j = i then finiteVolumeJetChartDegreeMass Γ (u - v) d.val else (c j).degreeMass d.val
  have hNonneg (j : Fin (r + 1)) (d : Fin cap) : 0 ≤ M j d := by
    by_cases hj : j = i
    · simpa only [M, ite_eq_left hj] using finiteVolumeJetChartDegreeMass_nonneg Γ (u - v) d.val
    · simpa only [M, ite_eq_right hj] using (c j).degreeMass_nonneg d.val
  dsimp only [f, sourcedBBFGridOrderChart]
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  change _ ≤ K * (L * (‖u - v‖ * ∏ j : {j : Fin (r + 1) // j ≠ i}, ∑ d : Fin cap,
    (c j.val).degreeMass d.val))
  calc
    _ ≤ ∑ d : Fin (r + 1) → Fin cap, K * (L * ∏ j, M j (d j)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hp :
          (∏ j, M j (d j)) = finiteVolumeJetChartDegreeMass Γ (u - v) (d i).val *
            ∏ j : {j : Fin (r + 1) // j ≠ i}, (c j.val).degreeMass (d j.val).val := by
        rw [← Finset.mul_prod_erase _ (fun j => M j (d j)) (Finset.mem_univ i)]
        have hRest : (∏ j : {j : Fin (r + 1) // j ≠ i}, M j.val (d j.val)) =
            ∏ j ∈ Finset.univ.erase i, M j (d j) :=
          (Finset.prod_subtype _ (fun j => by simp) (fun j => M j (d j))).symm
        rw [← hRest]
        have hOther (j : {j : Fin (r + 1) // j ≠ i}) :
            M j.val (d j.val) = (c j.val).degreeMass (d j.val).val := by
          simp only [M, ite_eq_right j.property]
        simp only [hOther, M, ite_true]
      have h := sourcedBBFColorChartSum_sub_update_bulk_norm_le_of_point Γ τ hτ eOut
        κ ρ s cg Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint
        (fun j => (d j).val) c root i hri hroot u v hOut
      have hK :
          jetKernelOneStepCountedBranching (fun j => (d j).val + 2)
            (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1 ≤ K := by
        simpa only [K, jetKernelOneStepCountedBranching, Nat.add_sub_cancel, one_pow, mul_one] using
          jetKernelOneStep_counted_branching_reserve (fun j : Fin (r + 1) => (d j).val + 2)
            hn (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1
            (by positivity) (by positivity) zero_le_one hreserve
      rw [hp]
      exact h.trans (mul_le_mul_of_nonneg_right hK
        (mul_nonneg (by dsimp [L]; positivity) (hp ▸ Finset.prod_nonneg fun j _ => hNonneg j (d j))))
    _ = K * (L * ∏ j, ∑ d, M j d) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Fintype.prod_sum M]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [L]; positivity)
      let F (j : Fin (r + 1)) := ∑ d, M j d
      change (∏ j, F j) ≤ _
      rw [← Finset.mul_prod_erase _ F (Finset.mem_univ i)]
      have hRest : (∏ j : {j : Fin (r + 1) // j ≠ i}, F j.val) =
          ∏ j ∈ Finset.univ.erase i, F j :=
        (Finset.prod_subtype _ (fun j => by simp) F).symm
      rw [← hRest]
      have hHead : F i ≤ ‖u - v‖ := by
        obtain ⟨hSum, hEq⟩ := finiteVolumeJetChartDegreeMass_tsum Γ (u - v)
        let emb : Fin cap ↪ ℕ := ⟨Fin.val, fun _ _ => Fin.ext⟩
        simp only [F, M, ite_true, ← hEq]
        change (∑ d, finiteVolumeJetChartDegreeMass Γ (u - v) (emb d)) ≤ _
        rw [← Finset.sum_map]
        exact hSum.sum_le_tsum _ (fun d _ => finiteVolumeJetChartDegreeMass_nonneg Γ (u - v) d)
      have hOther (j : {j : Fin (r + 1) // j ≠ i}) :
          F j.val = ∑ d : Fin cap, (c j.val).degreeMass d.val := by
        simp only [F, M, ite_eq_right j.property]
      simp_rw [hOther]
      exact mul_le_mul_of_nonneg_right hHead
        (Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun d _ => (c j.val).degreeMass_nonneg d.val)

end TiltedIsing.Impl.RG
