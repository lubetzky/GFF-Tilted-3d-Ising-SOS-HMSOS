-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCanonicalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchActivitySum

import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! # Actual tagged ordinary arity count on the sine chart -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Summing the marked and tagged child choices keeps their two
activities. The tag on a distinct sibling needs no extra untagged
activity. Both zero activities are included. -/
theorem ordinaryTaggedChildProducts_le (r : ℕ)
    (A : Fin (r + 2) → Fin (r + 2) → Fin (r + 2) → ENNReal)
    (x m q E : ENNReal)
    (hBoth : ∀ k, A k k k ≤ E)
    (hMark : ∀ k p, p ≠ k → A k p k ≤ m)
    (hTag : ∀ k p, p ≠ k → A k p p ≤ q)
    (hOther : ∀ k p i, i ≠ k → i ≠ p → A k p i ≤ x) :
    (∑ k, ∑ p, ∏ i, A k p i) ≤
      ((r + 2 : ℕ) : ENNReal) * (E * x ^ (r + 1)) +
      ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) * (m * q * x ^ r) := by
  let I := Fin (r + 2)
  let U : Finset I := Finset.univ
  have hc (k : I) : (U.erase k).card = r + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have hcut (k p : I) (hp : p ≠ k) : ((U.erase k).erase p).card = r := by
    have hmem : p ∈ U.erase k := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, hc]
    omega
  have hprod (k p : I) : (∏ i, A k p i) ≤
      if p = k then E * x ^ (r + 1) else m * q * x ^ r := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    by_cases he : p = k
    · subst p
      rw [ite_eq_left rfl]
      refine mul_le_mul' (hBoth k) ?_
      calc
        (∏ i ∈ U.erase k, A k k i) ≤ ∏ _i ∈ U.erase k, x :=
          Finset.prod_le_prod (fun i hi => hOther k k i (Finset.ne_of_mem_erase hi)
            (Finset.ne_of_mem_erase hi))
        _ = x ^ (r + 1) := by rw [Finset.prod_const, hc]
    · rw [ite_eq_right he, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)]
      rw [mul_assoc]
      refine mul_le_mul' (hMark k p he) (mul_le_mul' (hTag k p he) ?_)
      calc
        (∏ i ∈ (U.erase k).erase p, A k p i) ≤ ∏ _i ∈ (U.erase k).erase p, x := by
          apply Finset.prod_le_prod
          intro i hi
          exact hOther k p i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
            (Finset.ne_of_mem_erase hi)
        _ = x ^ r := by rw [Finset.prod_const, hcut k p he]
  have hsum (k : I) : (∑ p, ∏ i, A k p i) ≤
      E * x ^ (r + 1) + ((r + 1 : ℕ) : ENNReal) * (m * q * x ^ r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    refine add_le_add ((hprod k k).trans_eq (ite_eq_left rfl)) ?_
    calc
      _ ≤ ∑ _p ∈ U.erase k, m * q * x ^ r := by
        apply Finset.sum_le_sum
        intro p hp
        exact (hprod k p).trans_eq (ite_eq_right (Finset.ne_of_mem_erase hp))
      _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun k _ => hsum k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  ac_rfl

/-- At fixed arity the tagged sine cutoff is controlled by the actual
old-unit label activities. The mark and required tag each keep their
original child choice. The only input masses are earlier ordinary
remainder rows at their original common cutoff. -/
theorem ordinaryWickMarkMassAtArity_sine_le_of_regularMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1)) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hΓ : 0 < cΓ) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A k p i := X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
    ∀ (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    let B k p i c := X.inheritedSineLabelSlice Y j F κ τ S.radius (keep p i) k i c
    ζ ≠ 0 → a + 4 * θ ≤ 1 →
    (∀ k p i, Item5OrdinaryRow.mass (A k p i) κ b s s < ⊤) →
    X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ (fun ts => ∃ u ∈ ts, u ∈ tags) ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        ∑ k : Fin (r + 2), ∑ p : Fin (r + 2),
          ∏ i, ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s (B k p i c) := by
  intro s H ζ a θ lam keep A S B hζ hreserve hA
  let I := Fin (r + 2)
  let U := Item5InputComponent.all
  let Cs := Finset.univ.pi (fun _ : I => U)
  let hsel : Item5CenteredState.selection D (j + 1) [] = U := by
    simp [Item5CenteredState.selection, hD, U]
  let W (d : JetKernelOneStepColorDatum (r + 2)) (k p : I) (c : I → Item5InputComponent) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * B k p i (c i) (d.degree i + 2) l else 0)
  have hBfin (k p i : I) (c : Item5InputComponent) (hc : c ∈ U) :
      wickSineLabelActivity b s (B k p i c) < ⊤ := by
    have hM : 1 ≤ max 1 M := le_max_left ..
    have hR : S.radius ≤ max 1 M * s := S.radius_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) S.shell.scale_pos.le)
    have htotal : (∑ c ∈ U, wickSineLabelActivity b s (B k p i c)) < ⊤ :=
      X.inheritedSineLabelSlice_sum_activity_lt_top Y j F κ τ b S.radius (max 1 M)
        hb S.radius_nonneg hM hR (keep p i) k i (hA k p i)
    exact (Finset.single_le_sum (f := fun c => wickSineLabelActivity b s (B k p i c))
      (fun _ _ => bot_le) hc).trans_lt htotal
  have hs := S.shell.scale_pos
  have h₁ : 0 < c₁ := pos_of_mul_pos_right S.shell.line_pos (norm_nonneg ζ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hlam : 0 ≤ lam := div_nonneg h₁.le hΓ.le
  let E := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
    ((2 : ℝ) ^ (r + 2))⁻¹)
  have hcanon : X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ
      (fun ts => ∃ u ∈ ts, u ∈ tags) ≤
      ∑' d, ∑ c ∈ Cs, ∑ k : I, ∑ p : I, W d k p (fun i => c i (Finset.mem_univ i)) := by
    have hplace := X.ordinaryWickMarkMassAtArity_le_completePlacement Y F (j + 1) r κ b τ
      (fun ts => ∃ u ∈ ts, u ∈ tags) hh hg
    dsimp only at hplace
    rw [hsel] at hplace
    refine hplace.trans ?_
    apply ENNReal.tsum_le_tsum
    intro d
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k _
    exact item5_ordinaryInheritedSineBranch_tagged_color_le_of_regularMass X Y hD hh d _
      k F tags hκ hτ hb hΓ S hζ (hA k)
  refine hcanon.trans ?_
  have hmove : (∑' d, ∑ c ∈ Cs, ∑ k : I, ∑ p : I,
      W d k p (fun i => c i (Finset.mem_univ i))) =
      ∑ k : I, ∑ p : I, ∑ v ∈ Fintype.piFinset (fun _ : I => U), ∑' d, W d k p v := by
    unfold Cs
    simp_rw [Finset.sum_univ_pi, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  rw [hmove, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.prod_univ_sum (fun _ : I => U) (fun i c => wickSineLabelActivity b s (B k p i c)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have h := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a θ lam b s
    ha hθ hlam hb hs hreserve (fun i => B k p i (v i))
    (fun i n l => item5_inheritedSineLabelSlice_nonneg X Y j F κ τ S.radius S.radius_nonneg
      (keep p i) k i (v i) n l)
    (fun i => hBfin k p i (v i) ((Fintype.mem_piFinset.mp hv) i))
  simpa only [W, E, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
