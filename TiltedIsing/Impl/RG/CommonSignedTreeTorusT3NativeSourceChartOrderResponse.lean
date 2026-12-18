-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartDatumResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUnaryCount
import Mathlib.Tactic

/-! # Degree summation for a changed sourced child -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem parentCosts_eq_prod {r : ℕ} (root : Fin (r + 1))
    (sourced : Fin (r + 1) → Prop) [DecidablePred sourced] (p q : ℝ) :
    let pins := Finset.univ.filter (fun i : {j : Fin (r + 1) // j ≠ root} => sourced i.val)
    p ^ pins.card * q ^ (r - pins.card) =
      ∏ i : {j : Fin (r + 1) // j ≠ root}, if sourced i.val then p else q := by
  intro pins
  have hcard : Fintype.card {i : Fin (r + 1) // i ≠ root} = r := by
    rw [← Finset.card_univ]
    have he : (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}) =
        (Finset.univ : Finset (Fin (r + 1))).subtype (fun i => i ≠ root) := by ext i; simp
    rw [he, Finset.card_subtype]
    rw [show Finset.univ.filter (fun i : Fin (r + 1) => i ≠ root) =
      Finset.univ.erase root by ext i; simp]
    simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root})) (fun i => sourced i.val)
  rw [Finset.card_univ, hcard] at h
  have he : r - pins.card =
      (Finset.univ.filter (fun i : {j : Fin (r + 1) // j ≠ root} => ¬sourced i.val)).card := by
    change pins.card + _ = r at h
    omega
  rw [he]

/-- Sum the complete degree vector with the changed sourced child as
root. Each other child spends its own parent-line cost. -/
theorem sourcedBBFGridOrderChart_sub_update_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {cap m mOut r : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (eOut : Fin mOut → Q[Γ])
    (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (ζ : ℂ) (hζ : ζ ≠ 0)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (e : Fin m → Q[Γ]) (u v : SourcedJetChart Γ)
    (hOut : Set.range eOut ⊆ Set.range e)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let f := sourcedBBFGridOrderChart Γ cap τ eOut κ ρ s cg hρ hs ζ g
    ‖f (Function.update c root (.sourced m e u)) - f (Function.update c root (.sourced m e v))‖ ≤
      (if r = 0 then 4 else 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)) *
      (‖u - v‖ * ∏ i : {j : Fin (r + 1) // j ≠ root},
        (if (c i.val).IsSourced then s ^ 2 * P else Λ) *
          (∑ j : Fin cap, (c i.val).degreeMass j.val)) := by
  intro f
  let K : ℝ := if r = 0 then 4 else 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)
  have hK : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
  let cost (i : Fin (r + 1)) := if (c i).IsSourced then s ^ 2 * P else Λ
  have hc i : 0 ≤ cost i := by dsimp only [cost]; split_ifs <;> positivity
  let M (i : Fin (r + 1)) (j : Fin cap) :=
    if i = root then sourcedJetChartDegreeMass Γ (u - v) j.val else cost i * (c i).degreeMass j.val
  have hM i j : 0 ≤ M i j := by
    dsimp only [M]
    split_ifs
    · exact sourcedJetChartDegreeMass_nonneg Γ (u - v) _
    · exact mul_nonneg (hc i) ((c i).degreeMass_nonneg _)
  have hroot : (∑ d, M root d) ≤ ‖u - v‖ := by
    obtain ⟨hsum, heq⟩ := sourcedJetChartDegreeMass_tsum Γ (u - v)
    simp only [M, ite_true, ← heq]
    let emb : Fin cap ↪ ℕ := ⟨Fin.val, fun _ _ => Fin.ext⟩
    change (∑ d : Fin cap, sourcedJetChartDegreeMass Γ (u - v) (emb d)) ≤ _
    rw [← Finset.sum_map]
    exact hsum.sum_le_tsum _ (fun d _ => sourcedJetChartDegreeMass_nonneg Γ (u - v) d)
  have hOut' : Set.range eOut ⊆ ⋃ i, (Set.range
      ((Function.update c root (.sourced m e (u - v))) i).src) := by
    apply hOut.trans
    apply Set.Subset.trans _ (Set.subset_iUnion (fun i => Set.range
      ((Function.update c root (.sourced m e (u - v))) i).src) root)
    rw [Function.update_self]
    exact Set.Subset.rfl
  dsimp only [f, sourcedBBFGridOrderChart]
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  change _ ≤ K * (‖u - v‖ * ∏ i : {j : Fin (r + 1) // j ≠ root},
    cost i.val * (∑ j : Fin cap, (c i.val).degreeMass j.val))
  calc
    _ ≤ ∑ d : Fin (r + 1) → Fin cap, K * ∏ i, M i (d i) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have h := sourcedBBFColorChartSum_sub_update_norm_le_of_point Γ τ hτ eOut κ ρ s cg
        Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint
        (fun i => (d i).val) c root e u v hOut'
      dsimp only at h
      rw [parentCosts_eq_prod root (fun i => (c i).IsSourced) (s ^ 2 * P) Λ] at h
      have hprod : (∏ i, M i (d i)) =
          (∏ i : {j : Fin (r + 1) // j ≠ root}, cost i.val) *
            (sourcedJetChartDegreeMass Γ (u - v) (d root).val *
              ∏ i : {j : Fin (r + 1) // j ≠ root}, (c i.val).degreeMass (d i.val).val) := by
        let F (i : Fin (r + 1)) := M i (d i)
        change (∏ i, F i) = _
        have he : (∏ i : {j : Fin (r + 1) // j ≠ root}, F i.val) =
            ∏ i ∈ Finset.univ.erase root, F i :=
          (Finset.prod_subtype _ (fun i => by simp) F).symm
        rw [← Finset.mul_prod_erase _ F (Finset.mem_univ root), ← he]
        have hF (i : {j : Fin (r + 1) // j ≠ root}) :
            F i.val = cost i.val * (c i.val).degreeMass (d i.val).val := by
          simp only [F, M, ite_eq_right i.property]
        simp_rw [hF]
        simp only [F, M, ite_true, Finset.prod_mul_distrib]
        ring
      simp only [cost] at hprod
      rw [← hprod] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hM i (d i)))
      dsimp only [K]
      split_ifs with hr
      · subst r
        refine (jetKernelOneStep_counted_single_le _ _ _ (by positivity) (by positivity)).trans ?_
        have hAB : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cg / ρ ≤ 1 := by
          have : 0 ≤ Real.sqrt cg / ρ := by positivity
          linarith
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) hAB)
      · have hn : 2 ≤ r + 1 := by omega
        simpa only [jetKernelOneStepCountedBranching, Nat.add_sub_cancel, one_pow, mul_one] using
          jetKernelOneStep_counted_branching_reserve (fun i : Fin (r + 1) => (d i).val + 2)
            hn (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1
            (by positivity) (by positivity) zero_le_one hreserve
    _ = K * ∑ d : Fin (r + 1) → Fin cap, ∏ i, M i (d i) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← Fintype.prod_sum M, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      let F (i : Fin (r + 1)) := ∑ d, M i d
      have he : (∏ i : {j : Fin (r + 1) // j ≠ root}, F i.val) =
          ∏ i ∈ Finset.univ.erase root, F i :=
        (Finset.prod_subtype _ (fun i => by simp) F).symm
      change F root * (∏ i ∈ Finset.univ.erase root, F i) ≤ _
      rw [← he]
      have hF (i : {j : Fin (r + 1) // j ≠ root}) :
          F i.val = cost i.val * ∑ j : Fin cap, (c i.val).degreeMass j.val := by
        simp only [F, M, ite_eq_right i.property, Finset.mul_sum]
      simp_rw [hF]
      exact mul_le_mul_of_nonneg_right hroot
        (Finset.prod_nonneg fun i _ => mul_nonneg (hc i.val)
          (Finset.sum_nonneg fun d _ => (c i.val).degreeMass_nonneg d.val))

end TiltedIsing.Impl.RG
