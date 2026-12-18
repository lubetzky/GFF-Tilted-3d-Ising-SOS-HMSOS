-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceAdmissible

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # Ordinary selected-child births summed on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel
  (emptyChildLabelMass emptyBirthPredecessorRows emptyBirthSelectedLabelMass)

private theorem selectedProducts_le {r : ℕ} (A : Fin (r + 2) → Fin (r + 2) → Fin (r + 2) → ENNReal)
    (x m mt q : ENNReal)
    (h : ∀ k p i, A k p i ≤
      if i = p then (if i = k then mt else q) else (if i = k then m else x)) :
    (∑ k, ∑ p, ∏ i, A k p i) ≤
      ((r + 2 : ℕ) : ENNReal) * (mt * x ^ (r + 1)) +
      ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) * (m * q * x ^ r) := by
  have hrow (k : Fin (r + 2)) :
      (∑ p, ∏ i, A k p i) ≤ mt * x ^ (r + 1) +
        ((r + 1 : ℕ) : ENNReal) * (m * q * x ^ r) := by
    calc
      _ ≤ ∑ p, (if p = k then mt else q) *
          ∏ i ∈ Finset.univ.erase p, if i = k then m else x := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), mul_comm]
        refine mul_le_mul' ((h k p p).trans_eq (ite_eq_left rfl)) (Finset.prod_le_prod fun i hi => ?_)
        exact (h k p i).trans_eq (ite_eq_right (Finset.ne_of_mem_erase hi))
      _ = _ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
        have hself : (∏ i ∈ Finset.univ.erase k, if i = k then m else x) = x ^ (r + 1) := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))]
          simp
        have hother (p : Fin (r + 2)) (hp : p ∈ Finset.univ.erase k) :
            (if p = k then mt else q) * ∏ i ∈ Finset.univ.erase p, (if i = k then m else x) =
              m * q * x ^ r := by
          have hn := Finset.ne_of_mem_erase hp
          have hk : k ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ _⟩
          have he : (∏ i ∈ (Finset.univ.erase p).erase k, if i = k then m else x) = x ^ r := by
            rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))]
            rw [Finset.prod_const, Finset.card_erase_of_mem hk]
            simp
          rw [ite_eq_right hn, ← Finset.prod_erase_mul _ _ hk, ite_eq_left rfl, he]
          ac_rfl
        rw [Finset.sum_congr rfl hother, ite_eq_left rfl, hself]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show r + 2 - 1 = r + 1 by omega, add_comm]
  refine (Finset.sum_le_sum fun k _ => hrow k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_assoc]

private theorem selectedArray_le_of_predecessor {D : KernelChart}
    (P Q : Item5PrescribedExpansion D) (j J : ℕ) (hj : j + 1 ≤ J)
    (F : Item5Cutoff) {κ τ b κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn B e : ℝ} {a : ℕ → ℝ}
    (hb : 0 < b) (hM : 0 ≤ M) (hδ : δ ≤ 1) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (keep : List (Option ℕ) → Prop) (hempty : keep [] → 1 ≤ e) :
    let t := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive t
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let s := infraredScale D.shell t
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    let A := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s
    A ≤ ENNReal.ofReal (B * e) →
    (∑' n, ∑ l, ∑ c ∈ Item5CenteredState.selection D t [],
      emptyBirthSelectedLabelMass X H K F κ τ b (M * s) keep c n l) ≤
      ENNReal.ofReal (((Item5InputComponent.all.card : ℝ) * C + 18 * B) * a t * e) := by
  intro t X Y H K s C A hA
  let S := Item5CenteredState.selection D t []
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ha := (hPQ.2.2.2 t hj).1
  have hC : 0 ≤ C := by unfold C; positivity
  have hS : S ⊆ Item5InputComponent.all := by
    unfold S Item5CenteredState.selection
    split
    · exact Finset.Subset.rfl
    · simp [Item5InputComponent.all]
  have hsum :
      (∑' n, ∑ l, ∑ c ∈ S, emptyBirthSelectedLabelMass X H K F κ τ b (M * s) keep c n l) =
      ∑ c ∈ S, ∑' n, ∑ l, emptyBirthSelectedLabelMass X H K F κ τ b (M * s) keep c n l := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact tsum_congr fun _ => Finset.sum_comm
  have hlocal : (if keep [] then ENNReal.ofReal (C * a t) else 0) ≤
      ENNReal.ofReal (C * a t * e) := by
    split
    · rename_i hk
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (mul_nonneg hC ha) (hempty hk))
    · exact bot_le
  have hratio : ENNReal.ofReal (18 * a t) * A ≤ ENNReal.ofReal (18 * B * a t * e) := by
    refine (mul_le_mul_right hA _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ S, (ENNReal.ofReal (C * a t * e) +
        if c = .regular then ENNReal.ofReal (18 * B * a t * e) else 0) := by
      apply Finset.sum_le_sum
      intro c _
      have h := emptyBirthSelectedLabelMass_sum_le_of_admissible P Q j J hj F κ τ b (M * s)
        hb (mul_nonneg hM hs.le) hM hδ hsmall hP hQ hPQ keep c le_rfl
        (hA.trans_lt ENNReal.ofReal_lt_top)
      exact h.trans (add_le_add hlocal (by split_ifs; exact hratio; exact le_rfl))
    _ ≤ ENNReal.ofReal (((Item5InputComponent.all.card : ℝ) * C + 18 * B) * a t * e) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      have hcard : (S.card : ENNReal) ≤ Item5InputComponent.all.card :=
        Nat.cast_le.mpr (Finset.card_le_card hS)
      have hloc := mul_le_mul_left hcard (ENNReal.ofReal (C * a t * e))
      have hr : (if Item5InputComponent.regular ∈ S then ENNReal.ofReal (18 * B * a t * e) else 0) ≤
          ENNReal.ofReal (18 * B * a t * e) := by split_ifs <;> simp
      refine (add_le_add hloc hr).trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- At each positive birth shell, all selected-child placements on the
original ordinary cutoff cost one primitive difference activity. The
tag can be inherited by the selected ratio term or supplied by a
chronological sibling. The constant also applies at zero tagged activity. -/
theorem ordinaryBirthSelectedPlacementMass_sum_le_of_admissible
    {D : KernelChart} {b c₁ cΓ B M : ℝ}
    (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ Cchild : ℝ, 0 ≤ Cchild ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag)) ≤
        ENNReal.ofReal (Cchild * (if tag then q else 1) * a t) := by
  let lam := c₁ / cΓ
  let U := B + D.item5OrdinaryBranchLocalConstant b M
  let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
  let L := (Item5InputComponent.all.card : ℝ) * C + 18 * B
  have hlam : 0 ≤ lam := div_nonneg h₁ hΓ.le
  have hU : 0 ≤ U := add_nonneg hB (D.item5OrdinaryBranchLocalConstant_nonneg b M)
  have hL : 0 ≤ L := by unfold L C; positivity
  refine ⟨2 * lam * L * (1 + U), by positivity, ?_⟩
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hτ hrate hδ hδ₁ hq hsmall hzδ x hx₁ hsmallBranch hP hQ hPQ hTagsP hTagsQ t X Y s keep hPred tag
  let u := if tag then q else 1
  let m := L * a t
  let mt := m * u
  let qt := U * u
  have hu : 0 ≤ u := by cases tag <;> simp [u, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hm : 0 ≤ m := mul_nonneg hL ha
  have hmt : 0 ≤ mt := mul_nonneg hm hu
  have hqt : 0 ≤ qt := mul_nonneg hU hu
  have hx : 0 ≤ x := mul_nonneg hU hδ
  have hb₀ := zero_lt_one.trans_le hb
  let H : Hist t := fun i => X.history i.val
  let K : Hist t := fun i => Y.history i.val
  let ζ : ℂ := 95 / 96
  let ζold := 1 + KernelChart.z H
  have hOld : X.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : Y.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  obtain ⟨hcP, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨hcQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  have hH : (95 / 96 : ℝ) ≤ ‖ζold‖ ∧ ‖ζold‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (X.history t).2‖ ∧ ‖1 + (X.history t).2‖ ≤ _
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hK : (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ ∧ ‖1 + KernelChart.z K‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (Y.history t).2‖ ∧ ‖1 + (Y.history t).2‖ ≤ _
    rw [hNew]
    exact ratio_norm_bounds (hzQ.trans hsmall)
  have hζ : ζ ≠ 0 := by norm_num [ζ]
  have hζval : ‖ζ‖ = (95 / 96 : ℝ) := by norm_num [ζ, norm_div]
  have hζpos : 0 < ‖ζold‖ := (by norm_num : 0 < (95 / 96 : ℝ)).trans_le hH.1
  let c₁' := ‖ζold‖ * c₁
  let cΓ' := ‖ζold‖ * cΓ
  have hPair : X.paired t = rescalePairing (P.oldPair t) ζold := by
    have he : X.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [he]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζold from congrArg (fun h => 1 + h.2) hOld.symm]
  have hShell : D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hPair]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j
      (by positivity) hrate hShellP) ζold (norm_pos_iff.mp hζpos)
  have hreserve : (17 / 16 : ℝ) *
      (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 := by
    rw [hζval]
    have hret : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) ≤ 3 / 4 := by
      have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (2 * (95 / 96 : ℝ)) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hroot])
    have hscale : Real.sqrt (‖ζold‖ / (95 / 96 : ℝ)) ≤ 2 := by
      apply (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
      exact (div_le_iff₀ (by norm_num)).mpr (hH.2.trans (by norm_num))
    have hrewrite : cΓ' / (95 / 96 : ℝ) = (‖ζold‖ / (95 / 96 : ℝ)) * cΓ := by
      unfold cΓ'
      ring
    have hcontract : 4 * (Real.sqrt (cΓ' / (95 / 96 : ℝ)) / b) ≤
        2 * (4 * (Real.sqrt cΓ / b)) := by
      rw [hrewrite, Real.sqrt_mul (by positivity), mul_div_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_right hscale (by positivity)
    linarith only [hret, hcontract, hdegree]
  have hRatio : c₁' / cΓ' = lam := mul_div_mul_left _ _ hζpos.ne'
  have hPrev (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (flag : Bool)
      {e : ℝ} (he : (if flag then q else δ) ≤ e) :
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep flag)) κ b s s ≤
        ENNReal.ofReal (B * e) :=
    (hPred Z hZ flag).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hB))
  have hLocal (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      (‖(Z.history t).1‖ ≤ δ ∧ ‖(Z.history t).2‖ ≤ δ) ∧
      (some t ∈ tags → ‖(Z.history t).1‖ ≤ q ∧ ‖(Z.history t).2‖ ≤ q) ∧
      ‖1 + (Z.history t).2‖ ≤ 2 := by
    rcases hZ with rfl | rfl
    · rw [hOld]
      refine ⟨⟨hcP, hzP.trans hzδ⟩, fun ht => ?_, (ratio_norm_bounds (hzP.trans hsmall)).2.trans (by norm_num)⟩
      have h := hTagsP.2 t hj ht
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
        (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
    · rw [hNew]
      refine ⟨⟨hcQ, hzQ.trans hzδ⟩, fun ht => ?_, (ratio_norm_bounds (hzQ.trans hsmall)).2.trans (by norm_num)⟩
      have h := hTagsQ.2 t hj ht
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
        (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
  let price (r : ℕ) := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  have hArity (r : ℕ) :
      P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag) ≤
        price r * (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal mt * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal qt * ENNReal.ofReal x ^ r)) := by
    let I := Fin (r + 2)
    let S := Item5CenteredState.selection D t []
    let flag (p i : I) := if i = p then tag else false
    let select (p i : I) (ts : List (Option ℕ)) := i = p → keep tag ts
    let V (k i : I) := if i < k then Y else X
    let A (k p i : I) (c : Item5InputComponent) :=
      if i = k then emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (select p i) c
      else emptyChildLabelMass (V k i) (V k i) j F κ τ b (M * s) (select p i) (i + 1) i c
    let T (k p i : I) := ∑' n, ∑ l, ∑ c ∈ S, A k p i c n l
    let e (p i : I) := if i = p then u else δ
    let em (p i : I) := if i = p then u else 1
    have hflag (p i : I) : select p i = keep (flag p i) := by
      funext ts
      by_cases hi : i = p <;> simp [select, keep, flag, hi]
    have he (p i : I) : (if flag p i then q else δ) ≤ e p i := by
      by_cases hi : i = p <;> cases tag <;> simp [flag, e, u, hi, hδ₁]
    have hem (p i : I) : (if flag p i then q else δ) ≤ em p i := by
      by_cases hi : i = p <;> cases tag <;> simp [flag, em, u, hi, hδ₁]
    have hMark (p k : I) : Item5OrdinaryRow.mass
        (emptyBirthPredecessorRows X t F τ (select p k)) κ b s s ≤ ENNReal.ofReal (B * em p k) := by
      rw [hflag]
      exact hPrev X (Or.inl rfl) _ (hem p k)
    have hSide (k i : I) : V k i = X ∨ V k i = Y := by
      unfold V
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hZeta (k i : I) : ‖1 + ((V k i).history t).2‖ ≤ 2 := (hLocal _ (hSide k i)).2.2
    have hArray (k p i : I) :
        Item5OrdinaryRow.mass ((V k i).inheritedOrdinaryRegularRows (V k i) t F τ
          (select p i) (i + 1) i) κ b s s < ⊤ ∧
        (∑' n, ∑ l, ∑ c ∈ S,
          emptyChildLabelMass (V k i) (V k i) j F κ τ b (M * s) (select p i) (i + 1) i c n l) ≤
          ENNReal.ofReal (U * e p i) := by
      have he₀ : 0 ≤ e p i := by unfold e; split <;> assumption
      have hp : Item5OrdinaryRow.mass (emptyBirthPredecessorRows (V k i) t F τ (select p i)) κ b s s ≤
          ENNReal.ofReal (B * e p i) := by
        rw [hflag]
        exact hPrev _ (hSide k i) _ (he p i)
      have hl (hk : select p i [some t]) :
          ∃ v : ℝ, v ≤ 1 ∧ v ≤ e p i ∧ ‖((V k i).history t).1‖ ≤ v ∧
            ‖((V k i).history t).2‖ ≤ v := by
        obtain ⟨hδ', htags, _⟩ := hLocal _ (hSide k i)
        rw [hflag] at hk
        by_cases ht : flag p i = true
        · obtain ⟨w, hw, hmem⟩ := hk ht
          have htag := htags (List.mem_singleton.mp hw ▸ hmem)
          have hqe : q ≤ e p i := by simpa only [ht, ite_true] using he p i
          exact ⟨min δ q, (min_le_left ..).trans hδ₁, (min_le_right ..).trans hqe,
            le_min hδ'.1 htag.1, le_min hδ'.2 htag.2⟩
        · have hde : δ ≤ e p i := by simpa only [ht, Bool.false_eq_true, ite_false] using he p i
          exact ⟨δ, hδ₁, hde, hδ'.1, hδ'.2⟩
      have h := (V k i).ordinaryCovarianceArray_le_of_predecessor j r F hb hM he₀
        (mul_nonneg hB he₀) i (select p i) (hZeta k i) hl hp
      simpa only [U, add_mul] using h
    have hTaylor (ht : D.loc = .taylor) (k p i : I) : Item5OrdinaryRow.mass
        (fun v => (V k i).inheritedTaylorChild (V k i) t F τ (select p i) (i + 1) i
          (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
      rw [(V k i).inheritedTaylorChild_mass (V k i) t F κ b τ (select p i) (i + 1) i]
      refine ENNReal.add_lt_top.mpr ⟨(hArray k p i).1, ?_⟩
      split
      · have hζ' : ‖1 + KernelChart.z (fun v : Fin (t + 1) =>
              (if i < i + 1 then V k i else V k i).history v.val)‖ ≤ 2 := by
          simpa only [ite_self, KernelChart.z, Fin.val_last] using hZeta k i
        exact (D.item5TaylorOldLocal_joined_le ht _ κ b hζ').trans_lt ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top
    have hT (k p i : I) : T k p i ≤ if i = p then
        (if i = k then ENNReal.ofReal mt else ENNReal.ofReal qt) else
        (if i = k then ENNReal.ofReal m else ENNReal.ofReal x) := by
      by_cases hi : i = k
      · have he₀ : 0 ≤ em p i := by unfold em; split <;> positivity
        have hempty (hk : select p i []) : 1 ≤ em p i := by
          by_cases hp : i = p
          · cases tag
            · simp [em, hp, u]
            · obtain ⟨w, hw, _⟩ := hk hp rfl
              exact (List.not_mem_nil hw).elim
          · simp [em, hp]
        have h := selectedArray_le_of_predecessor P Q j J hj F hb₀ hM hδ₁ hsmall hB he₀
          hP hQ hPQ (select p i) hempty (hMark p i)
        have hT' : T k p i ≤ ENNReal.ofReal (m * em p i) := by
          simpa only [T, A, hi, ite_true, m, L, C] using h
        simpa only [em, mt, hi, ite_true, mul_one, apply_ite] using hT'
      · have hT' : T k p i ≤ ENNReal.ofReal (U * e p i) := by
          simpa only [T, A, hi, ite_false] using (hArray k p i).2
        simpa only [e, qt, x, U, hi, ite_false, apply_ite] using hT'
    have hFinite (k p i : I) : T k p i < ⊤ := (hT k p i).trans_lt (by
      split_ifs <;> exact ENNReal.ofReal_lt_top)
    have hf := ordinaryBirthSelectedPlacementMass_le_of_labelMass P Q j r hκ hτ hb₀
      (mul_nonneg hζpos.le h₁) (mul_pos hζpos hΓ) hM hShell F tags tag ζ hζ hreserve
      (hζval.symm ▸ hH.1) (hζval.symm ▸ hK.1) hH.1 hK.1 hH.2
      (fun p k => (hMark p k).trans_lt ENNReal.ofReal_lt_top) (fun k p i => (hArray k p i).1)
      hTaylor hFinite
    refine (hf.trans ?_)
    rw [hRatio, one_div, inv_pow]
    exact mul_le_mul_right (selectedProducts_le T _ _ _ _ hT) (price r)
  refine (ENNReal.tsum_le_tsum hArity).trans ?_
  simp only [mul_add, ENNReal.tsum_add]
  have hseries := add_le_add (sineBranch_taggedSeries_le lam x mt hlam hx hmt hsmallBranch)
    (item5_ordinaryBranch_distinctTag_series_le lam x m qt hlam hx hm hqt hsmallBranch)
  refine hseries.trans ?_
  have htwo : 0 ≤ 2 * lam := mul_nonneg (by norm_num) hlam
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg htwo hx) hmt)
    (mul_nonneg (mul_nonneg htwo hm) hqt)]
  apply ENNReal.ofReal_le_ofReal
  calc
    2 * lam * x * mt + 2 * lam * m * qt ≤ 2 * lam * 1 * mt + 2 * lam * m * qt :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₁ htwo) hmt) le_rfl
    _ = _ := by unfold mt m qt u; ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
