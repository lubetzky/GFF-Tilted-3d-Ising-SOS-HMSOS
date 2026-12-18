-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMemory

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthActivitySeries
import Mathlib.Tactic

/-! # Positive-shell child births for the factored unit -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel
open Item5InputComponent (birthLocalSize)

/-- The local and ratio branching birth with a fixed-edge unit retains
the actual current unit profile. The same estimate applies when the unit
and the primitive variation are supplied on the same shell. -/
theorem unitSourceWickBranch_childBirth_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M B₀ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → 0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let s := infraredScale D.shell t
      let G := item5UnitProfile k t
      let P₀ := P.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Q.toPrimitive.withUnitSource k e v w₀
      let X := P₀.replaceBefore Q₀ t
      let Y := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let T := D.item5PositiveAddressTransport
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag o, o ≤ m →
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t o) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      let A := X.sourceWickAddresses Y t false
      ∀ tag, Env (fun u (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) =>
        if X.sourceWickMarkKind Y t false (v.1.atAnchor 0) v.2 = .child then
          item5RelativeOccurrenceRow A (T.wick X Y t false m) F (w tag) κ b s
            (infraredScale D.shell (t + 1)) u v else 0)
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  intro U
  let lam := c₁ / cΓ
  let C := (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  let V := max (C + 18 * B₀) (18 * B + inheritedSingletonConstant b 1)
  let L := max 1 (max U (max V (B + inheritedSingletonConstant b 1)))
  let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let cap := ENNReal.ofReal U * (ENNReal.ofReal (4 * lam * V) + ENNReal.ofReal L ^ (m + 3) * S)
  have hS : S < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Env.allocationArity_tsum_lt_top (m + 1))
  have hcap : cap < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hS⟩)
  refine ⟨cap.toReal + 1, by positivity, ?_⟩
  intro P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred A tag
  let H : Hist t := fun u => X.history u.val
  let K : Hist t := fun u => Y.history u.val
  let ζ := 1 + (X.history t).2
  let ξ := 1 + (Y.history t).2
  have hOld : X.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : Y.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  have hSourceOld : X.source t = P₀.source t := ite_eq_right (Nat.lt_irrefl t)
  have hSourceNew : Y.source t = Q₀.source t := ite_eq_left (Nat.lt_succ_self t)
  have hSources : P₀.source t = Q₀.source t := rfl
  obtain ⟨hLocP, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨hLocQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  obtain ⟨ha, hDiff, _, _⟩ := hPQ.2.2.2 t hj
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hζ : (95 / 96 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 97 / 96 := by
    unfold ζ
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hξ : (95 / 96 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 97 / 96 := by
    unfold ξ
    rw [hNew]
    exact ratio_norm_bounds (hzQ.trans hsmall)
  have hζpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ.1
  have hζne := norm_pos_iff.mp hζpos
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ (show 1 ≤ U from le_max_left _ _)).trans hUδ
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hdiv : cΓ' / ‖ζ‖ = cΓ := mul_div_cancel_left₀ cΓ hζpos.ne'
  have hratio : c₁' / cΓ' = lam := mul_div_mul_left _ _ hζpos.ne'
  have hreserve : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 := by
    rw [hdiv]
    have h := jetKernelOneStep_history_self_reserve _ _ hζ.1 hdegree
    linarith only [h, hdegree]
  have hPair : X.paired t = rescalePairing (P.oldPair t) ζ := by
    have h : X.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [h]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζ from congrArg (fun h => 1 + h.2) hOld.symm]
  have hShell : D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hPair]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j
      (by positivity) hrate hShellP) ζ hζne
  have hLocal : birthLocalSize H K ≤ a t := by
    change ‖(Y.history t).1 - (X.history t).1‖ + ‖(Y.history t).2 - (X.history t).2‖ ≤ _
    rw [hOld, hNew, norm_sub_rev (Q.history t).1, norm_sub_rev (Q.history t).2]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hDiff
  have hSmallLocal (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (z : Bool)
      (hz : keep z [some t]) : max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ if z then q else δ := by
    have htag : z = true → some t ∈ tags := by
      intro hz'
      simpa only [List.mem_singleton, exists_eq_left] using hz hz'
    rcases hZ with rfl | rfl
    · rw [hOld]
      cases z
      · exact max_le hLocP (hzP.trans hzδ)
      · have h := hTagsP.2 t hj (htag rfl)
        exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
          ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
    · rw [hNew]
      cases z
      · exact max_le hLocQ (hzQ.trans hzδ)
      · have h := hTagsQ.2 t hj (htag rfl)
        exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
          ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (c.family.words i).length := ⟨0, by rw [c.length i]; omega⟩
  let pred (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (_ : Fin (r + 2)) (z : Bool) (i : Fin (r + 2)) :=
    ENNReal.ofReal ((if z then q else 1) * G ^ (item5AllocationSlots owner i).length * B)
  have hlength {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) (o : ℕ)
      (hl : (item5AllocationSlots owner i).length = o + 1) : o ≤ m := by
    have h := (Finset.single_le_sum (f := fun p => (item5AllocationSlots owner p).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (allocationLength_sum _ _ owner)
    omega
  have hSib (z side : Bool) (o : ℕ) (ho : o ≤ m) :
      Env (item5RelativeOccurrenceRow (Item5ChildRequest.siblingSide (X.addressRemainder t)
        (Y.addressRemainder t) side) (siblingRelativeTransport X Y t side o) F (w z) κ b s s)
        (ENNReal.ofReal ((if z then q else 1) * G ^ (o + 1) * B)) := by
    cases side
    · exact hPred X (Or.inl rfl) z o ho
    · exact hPred Y (Or.inr rfl) z o ho
  have hEnv := sourceWickBranch_childBirth_env_of_predecessorRows (Cs := 1 * G) (Cd := a t * G) P₀ Q₀ j word hw pivot F tags
    hκ hτ (zero_lt_one.trans_le hb) (mul_nonneg hζpos.le hc₁) (mul_pos hζpos hcΓ) hM pred
    hζ.1 hζ.2 hξ.1 hξ.2 (by change ‖(Y.history t).1‖ ≤ 1; rw [hNew]; exact hLocQ.trans hδ₁)
    hreserve hShell
    (by intro f a b; rw [hSourceOld, one_mul]; exact P.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b)
    (by intro f a b; rw [hSourceNew, one_mul]; exact Q.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b)
    (by intro f a b; rw [hSourceOld, hSourceNew, hSources, sub_self, norm_zero]; exact mul_nonneg ha hG)
    (fun Z hZ z => (hOrd Z hZ z).trans_lt ENNReal.ofReal_lt_top)
    (fun _ _ _ _ _ _ => ENNReal.ofReal_lt_top)
    (by
      intro r owner k z o hl
      simpa only [pred, hl] using hPred X (Or.inl rfl) z o (hlength owner k o hl))
    (by
      intro r owner k z i o hl _
      simpa only [pred, hl] using hSib z (decide (i < k)) o (hlength owner i o hl)) tag
  have harray := birthChildSeries_le_of_history X Y j word hw F tags hb hM zero_le_one ha hδ hq
    hG hB₀ hB (div_nonneg hc₁ hcΓ.le) hUδ hLam hLocal
    (by
      intro Z hZ
      rcases hZ with rfl | rfl
      · exact hζ.2.trans (by norm_num)
      · exact hξ.2.trans (by norm_num)) hSmallLocal hOrd tag
  let act := (if tag then q else 1) * a t * G ^ (m + 1)
  have hact : 0 ≤ act := by
    unfold act
    cases tag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hC' : cap ≤ ENNReal.ofReal (cap.toReal + 1) :=
    (le_of_eq (ENNReal.ofReal_toReal hcap.ne).symm).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  have hPrice : ENNReal.ofReal act * cap ≤
      ENNReal.ofReal ((cap.toReal + 1) * (if tag then q else 1) * G ^ (m + 1) * a t) := by
    refine (mul_le_mul_right hC' _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hact]
    congr 1
    unfold act
    ring
  have hBound := harray.trans hPrice
  dsimp only at hEnv
  rw [hratio] at hEnv
  with_reducible exact hEnv.of_le (fun _ _ => le_rfl) hBound

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
