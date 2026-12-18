-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointWickColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchArityStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedSummed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedArity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPlacement
import Mathlib.Tactic

/-! # The ordinary shell-zero endpoint branching estimate -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (initialEndpointEmptySlice initialEndpointEmptySlice_tsum_le)

private theorem ordinaryEndpoint_branch_arity_le_of_slices
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (r : ℕ)
    (hh : X.history 0 = Y.history 0) (hz : (X.history 0).2 = 0) (hpair : X.paired 0 = Y.paired 0)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    let I := Fin (r + 2)
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : I) (ts : List (Option ℕ)) := i = p → select ts
    let B (k p i : I) := initialEndpointEmptySlice X Y k i F κ τ b (keep p i)
    (∀ k p i, p ∈ ordinaryEndpointTagChoices k tag → (∑' n, ∑ l, B k p i n l) < ⊤) →
    X.ordinaryWickMarkMassAtArity Y F 0 r κ b τ select ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
        ∑ k : I, ∑ p ∈ ordinaryEndpointTagChoices k tag, ∏ i, ∑' n, ∑ l, B k p i n l := by
  intro I select keep B hfinite
  let s := infraredScale D.shell 0
  let t := infraredScale D.shell 1
  let H : Hist 0 := fun j => X.history j.val
  let K : Hist 0 := fun j => Y.history j.val
  let Color := JetKernelOneStepColorDatum (r + 2)
  let owner : Fin ([] : SourceWord).length → I := fun i => i.elim0
  let g := (X.paired 0).value
  let w := Item5AddressFamily.allSegmentsWeight D τ select
  let pref (d : Color) := ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
    ENNReal.ofReal (item5InheritedColorFactor d [] owner b s c₁ cΓ 1)
  let Z (d : Color) := {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
    (z (Fin.natAdd (d.pairs + d.pairs) ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩)).2 = 0}
  let W (d : Color) := ENNReal.ofReal (b ^ d.external * t ^ ((d.external : ℝ) / 2 - 2)) *
    (d.external.factorial : ENNReal)⁻¹
  let C (d : Color) := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
    ((cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)) *
    ∏ i, (sineBranchDegreeWeight b s (d.family.words i).length)⁻¹
  let labels (d : Color) (k p : I) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B k p i (d.degree i) l else 0
  let choices (k : I) := ordinaryEndpointTagChoices k tag
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcoef (d : Color) : pref d = ∑ _ : ChannelIx d.family, W d * ENNReal.ofReal (C d) := by
    have hf := Item5PrescribedExpansion.selectedColorFactor_sum d (ζ := (1 : ℂ))
      (c₁ := c₁) (cΓ := cΓ) hb hs one_ne_zero
    dsimp only at hf
    simpa only [pref, W, t, s, C, owner, infraredScale_succ D.shell 0, norm_one,
      div_one, inv_one, one_pow, Finset.prod_const_one, mul_one] using hf
  have hplacement := X.ordinaryWickMarkMassAtArity_le_completeMarkedPlacement Y F 0 r κ b τ select
  refine hplacement.trans (le_trans (show _ ≤ ∑' d : Color,
    pref d * ∑ k : I, ∑ p ∈ choices k, labels d k p from ?_) ?_)
  · apply ENNReal.tsum_le_tsum
    intro d
    have hsel : Item5CenteredState.selection D 0 ([] : SourceWord) = {.regular} := by
      simp [Item5CenteredState.selection]
    have hpi : Finset.univ.pi (fun _ : Fin (r + 2) => ({.regular} : Finset Item5InputComponent)) =
        {fun _ _ => Item5InputComponent.regular} := by
      ext c
      simp only [Finset.mem_pi, Finset.mem_singleton]
      exact ⟨fun h => funext fun i => funext fun hi => h i hi, fun h i hi => congrFun (congrFun h i) hi⟩
    rw [hsel, hpi]
    dsimp only
    simp only [Finset.sum_singleton]
    rw [hcoef, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro h _
    let J (z : Z d) :=
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
    let A (m : Item5WickMark h) (z : Z d) :=
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      let addr : Item5CenteredAddress d.family [] :=
        ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd d.external, fun _ _ => .regular, m⟩
      (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask g (Y.paired 0).value l x
        (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F w
    let row (m : Item5WickMark h) (z : Z d) := W d * (J z * A m z)
    change (∑ m : Item5WickMark h, ∑' z : Z d, (W d * J z) * A m z) ≤ _
    have hrow : (∑ m : Item5WickMark h, ∑' z : Z d, (W d * J z) * A m z) =
        ∑ m : Item5WickMark h, ∑' z : Z d, row m z := by
      apply Finset.sum_congr rfl
      intro m _
      exact tsum_congr (fun z => mul_assoc _ _ _)
    let Rest := Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))
    have hsplit : (∑ m : Item5WickMark h, ∑' z : Z d, row m z) =
        (∑ k : Fin (r + 2), ∑' z : Z d, row (.inl k) z) +
          (∑ m : Rest, ∑' z : Z d, row (.inr m) z) :=
      Fintype.sum_sum_type (fun m : Fin (r + 2) ⊕ Rest => ∑' z : Z d, row m z)
    rw [hrow, hsplit]
    have hzero (m : Rest) (z : Z d) :
        row (.inr m) z = 0 := by
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (d.pairs + d.pairs)
      let addr : Item5CenteredAddress d.family [] :=
        ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd d.external, fun _ _ => .regular, .inr m⟩
      have hZ := addr.cutoffMass_ordinary_inherited_eq_zero (D := D) H K hh
        (X.source 0) (Y.source 0) d.mask g l x (X.addressRemainder 0)
        (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F τ select
        (fun i hi => by
          change (Sum.inr m : Fin (r + 2) ⊕ Rest) = Sum.inl i at hi
          cases hi)
      unfold row
      change W d * (_ * (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask g
        (Y.paired 0).value l x (X.addressRemainder 0) (Y.addressRemainder 0)
        (X.addressRemainderChange Y 0)).cutoffMass F w) = _
      rw [← hpair, show w = Item5AddressFamily.allSegmentsWeight D τ select from rfl, hZ, mul_zero, mul_zero]
    simp only [hzero, tsum_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have he (z : Z d) : row (.inl k) z = W d * ordinaryEndpointPlacedRow X Y κ τ F select d k h z.val := by
      unfold row A J ordinaryEndpointPlacedRow
      rw [← hpair]
      rfl
    simp_rw [he, ENNReal.tsum_mul_left, mul_assoc]
    exact mul_le_mul_right
      (ordinaryEndpointPlacedRow_labels_le_of_shell X Y hh hz hpair hκ hτ hb h₁ hΓ.le hM hg d k F tags tag h) _
  · let price := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
      (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_le_sum
    intro k _
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_le_sum
    intro p hp
    have hf := item5_rootedInherited_arity_le_of_labelMass (r := r + 1) (by omega) [] owner
      (1 : ℂ) hb hs h₁ hΓ one_ne_zero (by simpa only [norm_one, mul_one] using hreserve)
      (B k p) (fun i => hfinite k p i hp)
    have halloc : item5InheritedAllocationFactor ([] : SourceWord) owner = 1 := by
      simp [item5InheritedAllocationFactor, item5AllocationSlots]
    exact (by simpa only [halloc, ENNReal.ofReal_one, one_mul, Nat.add_assoc] using hf :
      (∑' d : Color, pref d * labels d k p) ≤ price * ∏ i, ∑' n, ∑ l, B k p i n l)

/-- The shell-zero branching part of the ordinary endpoint switch,
on the common cutoff. A tagged term uses the activity of an untouched
endpoint, including when that activity vanishes. -/
theorem Item5PrescribedExpansion.ordinaryWickMarkMass_initialEndpoint_branch_le_of_admissible
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hbb : b ≤ bWide)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hsmall : c₁ / cΓ * δ ≤ 1)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (hPT : P.OrdinaryEndpointBudget κWide bWide J tags q)
    (hQT : Q.OrdinaryEndpointBudget κWide bWide J tags q) :
    let X := P.toPrimitive
    let Y := X.replaceBefore Q.toPrimitive 0
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    ∀ tag, X.ordinaryWickMarkMass Y F 0 false κ b τ (keep tag) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * (if tag then q else δ) * aIn) := by
  intro X Y keep tag
  let s := infraredScale D.shell 0
  let lam := c₁ / cΓ
  let mt := if tag then 0 else aIn
  let qs := if tag then q else 0
  have ha := hPQ.1
  have hb₀ := zero_le_one.trans hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOrd (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ := by
    rcases hZ with rfl | rfl
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hP.2.1
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hQ.2.1
  have hTag (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (ht : none ∈ tags) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q := by
    rcases hZ with rfl | rfl
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hPT.1 ht)
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hQT.1 ht)
  have hDiff : wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn := by
    have he : Y.ordinary.add (X.ordinary.smul (-1)) =
        (X.ordinary.add (Y.ordinary.smul (-1))).smul (-1) := by
      apply JetKernel.ext_value
      funext n l x
      simp only [JetKernel.add, JetKernel.smul, neg_one_mul, neg_add_rev, neg_neg]
    rw [he, wickJoinedNormAt_neg]
    exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.1
  have hh : X.history 0 = Y.history 0 := by simp [Y, Item5PrimitivePrefix.replaceBefore]
  have hpair : X.paired 0 = Y.paired 0 := by simp [Y, Item5PrimitivePrefix.replaceBefore]
  have hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    have hp : X.paired 0 = P.oldPair 0 := by
      change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
      rw [hP.1, add_zero, item5_rescalePairing_one]
    rw [hp]
    exact Item5PrescribedExpansion.KernelChart.item5ShellControl_initial_lowerRate
      (by positivity) hrate (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  refine (X.ordinaryWickMarkMass_branch_le_of_arityMass Y F 0 κ b τ (keep tag)
    lam δ aIn qs mt (div_nonneg h₁ hΓ.le) hδ ha (by cases tag <;> simp [qs, hq])
    (by cases tag <;> simp [mt, ha]) hsmall (fun r => ?_)).trans_eq ?_
  · let I := Fin (r + 2)
    let pick (p i : I) (ts : List (Option ℕ)) := i = p → keep tag ts
    let B (k p i : I) := initialEndpointEmptySlice X Y k i F κ τ b (pick p i)
    let U (k p i : I) := ∑' n, ∑ l, B k p i n l
    let V (k p i : I) := if p ∈ ordinaryEndpointTagChoices k tag then U k p i else 0
    have hU (k p i : I) (hp : p ∈ ordinaryEndpointTagChoices k tag) :
        U k p i ≤ ENNReal.ofReal
          (if i = p then (if i = k then mt else qs) else (if i = k then aIn else δ)) := by
      have hh := initialEndpointEmptySlice_tsum_le X Y k i F hb₀ (pick p i) hτ hwide
      refine hh.trans ?_
      by_cases hik : i = k
      · subst i
        by_cases hip : k = p
        · subst p
          have ht : tag = false := by
            cases tag
            · rfl
            · simp [ordinaryEndpointTagChoices] at hp
          simpa [mt, ht, pick, keep] using hDiff
        · simpa [hip, pick] using hDiff
      · let Z := if i < k then Y else X
        have hZ : Z = X ∨ Z = Y := by unfold Z; split_ifs <;> simp
        by_cases hip : i = p
        · have ht : tag = true := by
            cases tag
            · have hpk : p = k := by simpa [ordinaryEndpointTagChoices] using hp
              exact (hik (hip.trans hpk)).elim
            · rfl
          subst i
          by_cases hm : none ∈ tags
          · simpa [hik, qs, ht, pick, keep, hm, Z] using hTag Z hZ hm
          · simp [qs, ht, pick, keep, hm]
        · simpa only [hik, hip, ite_false, pick, false_implies, ite_true, Z] using hOrd Z hZ
    have hV (k p i : I) :
        V k p i ≤ if i = p then (if i = k then ENNReal.ofReal mt else ENNReal.ofReal qs)
          else (if i = k then ENNReal.ofReal aIn else ENNReal.ofReal δ) := by
      by_cases hp : p ∈ ordinaryEndpointTagChoices k tag
      · simpa only [V, hp, ite_true, apply_ite ENNReal.ofReal] using hU k p i hp
      · simp only [V, hp, ite_false, zero_le]
    refine (ordinaryEndpoint_branch_arity_le_of_slices X Y r hh hP.1 hpair F tags tag hκ hτ
      (zero_lt_one.trans_le hb) h₁ hΓ hM hg hreserve
      (fun k p i hp => (hU k p i hp).trans_lt ENNReal.ofReal_lt_top)).trans ?_
    have he : (∑ k : I, ∑ p ∈ ordinaryEndpointTagChoices k tag, ∏ i, U k p i) =
        ∑ k : I, ∑ p : I, ∏ i, V k p i := by
      apply Finset.sum_congr rfl
      intro k _
      conv_lhs => rw [← Finset.univ_inter (ordinaryEndpointTagChoices k tag),
        ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ ordinaryEndpointTagChoices k tag
      · simp only [V, hp, ite_true]
      · simp only [hp, ite_false]
        exact (Finset.prod_eq_zero (Finset.mem_univ (0 : I)) (ite_eq_right hp)).symm
    rw [he]
    simp only [one_div, inv_pow]
    exact mul_le_mul_right (Item5PrescribedExpansion.selectedProducts_le V
      (ENNReal.ofReal δ) (ENNReal.ofReal aIn) (ENNReal.ofReal mt) (ENNReal.ofReal qs) hV) _
  · congr 1
    cases tag
    · simp only [lam, mt, qs, Bool.false_eq_true, ite_false, mul_zero, add_zero]
    · simp only [lam, mt, qs, ite_true, mul_zero, zero_add]
      ring

end TiltedIsing.Impl.RG.Packet3
