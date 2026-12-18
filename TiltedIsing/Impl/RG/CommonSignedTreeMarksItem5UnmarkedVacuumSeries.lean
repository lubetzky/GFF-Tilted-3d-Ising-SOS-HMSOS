-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumAllocatedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities

/-! # The one-sided vacuum cutoff bound at arbitrary positive shell and order -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5BranchPlacementLabel (emptyChildLabelMass emptyChildLabelMass_sum_components
  inheritedEmptyChildBudget inheritedEmptyChildBudget_le_of_history inheritedChildLabelCap_tsum_componentProduct)

/-- Bound the absolute one-sided vacuum cutoff uniformly in its finite
range. At most the fixed source order many children are positively
allocated, so the ordinary activity absorbs the line factor at all
arities. -/
theorem exists_vacuumCutoffMass_positive_le_of_predecessorEnvelopes
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    {b c₁ cΓ M O δ C : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hO : 0 ≤ O) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1)
    (hsmall : (c₁ / cΓ) * (O + D.item5OrdinaryBranchLocalConstant b M * δ) ≤ 1)
    (hActivity : O + D.item5OrdinaryBranchLocalConstant b M * δ ≤ 1)
    (hζ : 1 + (X.history (j + 1)).2 ≠ 0) (hζ₂ : ‖1 + (X.history (j + 1)).2‖ ≤ 2)
    (hreserve : 4 * (Real.sqrt (cΓ / ‖1 + (X.history (j + 1)).2‖) / b) ≤ 1 / 2)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) 0 c₁ cΓ M)
    (hlocal : max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ δ)
    (hC : ∀ f v w, ‖X.source (j + 1) f v w‖ ≤ C)
    (K : ENNReal) (hK : K < ⊤) :
    let J := j + 1
    let s := infraredScale D.shell J
    (∀ F : Item5Cutoff, Item5OrdinaryRow.mass
      (fun p => (X.addressRemainder J p.slot).cutoffMass F (fun _ _ _ => 1)) 0 b s s ≤ ENNReal.ofReal O) →
    (∀ o ≤ e.2.length, ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (X.addressRemainder J)
      (D.item5PositiveAddressTransport.remainder X J o) F (fun _ _ _ => 1) 0 b s s) K) →
    ∃ cap : ENNReal, cap < ⊤ ∧ ∀ F : Item5Cutoff, (X.addressVacuumRows J e).cutoffMass F (fun _ _ _ => 1) ≤ cap := by
  intro J s hOrd hPos
  let m := e.2.length
  let word := e.1 :: e.2
  have hword : word.length = m + 1 := Nat.succ_eq_add_one _
  let u := anchor e.1
  let p : Item5PinnedSources m u := ⟨Fin.cons e.1 e.2.get, rfl⟩
  have hp : item5VacuumPinnedWord p = e := by
    apply Prod.ext
    · rfl
    · change List.ofFn (Fin.cons e.1 e.2.get ∘ Fin.succ) = e.2
      simpa only [Function.comp_def, Fin.cons_succ] using List.ofFn_get e.2
  let ζ := 1 + (X.history J).2
  let t := infraredScale D.shell (J + 1)
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let δOrd := O + D.item5OrdinaryBranchLocalConstant b M * δ
  let localCap := (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
  let G := max 1 (K + ‖ζ‖ₑ * localCap)
  let lam := c₁ / cΓ
  let W := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ))
  let bound := W * (G ^ word.length * ENNReal.ofReal ((max 1 lam) ^ word.length) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ word.length * (1 / 2 : ℝ) ^ r))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hδOrd : 0 ≤ δOrd := add_nonneg hO
    (mul_nonneg (D.item5OrdinaryBranchLocalConstant_nonneg b M) hδ)
  have hG : G < ⊤ := by
    unfold G localCap
    exact max_lt (by simp) (ENNReal.add_lt_top.mpr ⟨hK, ENNReal.mul_lt_top enorm_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))⟩)
  have hscale₀ : scale ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  have hscale₁ : scale ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound : bound < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hG) ENNReal.ofReal_lt_top)
      (item5_vacuumAllocation_constant_lt_top word.length))
  refine ⟨scale⁻¹ * bound, ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hscale₀)) hbound, ?_⟩
  intro F
  let wt := fun (_ : List (Option ℕ)) (_ : List Item5WickLink) (_ : List (Pt × Pt)) => (1 : ENNReal)
  have hw : Item5AddressFamily.allSegmentsWeight D 0 (fun _ => True) = wt := by
    funext ts links edges
    simp [wt, Item5AddressFamily.allSegmentsWeight]
  let l {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) i := (item5AllocationSlots owner i).length
  have hne {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) (hi : l owner i = 0) :
      i ≠ owner 0 := by
    intro h
    subst i
    have hnil : item5AllocationSlots owner (owner 0) = [] := List.length_eq_zero_iff.mp hi
    exact List.not_mem_nil (hnil ▸ item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
  have hreg {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) (hi : l owner i = 0) :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X J F 0 (fun _ => True) (owner 0) i) 0 b s s ≤
        ENNReal.ofReal O := by
    have he : X.inheritedOrdinaryRegularRows X J F 0 (fun _ => True) (owner 0) i =
        fun p => (X.addressRemainder J p.slot).cutoffMass F wt := by
      funext p
      unfold inheritedOrdinaryRegularRows
      rw [ite_eq_right (hne owner i hi), ite_self, hw]
    rw [he]
    exact hOrd F
  have hTaylor {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
      (hi : l owner i = 0) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X J F 0 (fun _ => True) (owner 0) i
        (v.1 + 1) v.2.1 v.2.2.val) 0 b s s < ⊤ := by
    rw [X.inheritedTaylorChild_mass X J F 0 b 0 (fun _ => True) (owner 0) i]
    refine ENNReal.add_lt_top.mpr ⟨(hreg owner i hi).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    split
    · let H : Hist J := fun t => (if i < owner 0 then X else X).history t.val
      have hζH : ‖1 + KernelChart.z H‖ ≤ 2 := by
        change ‖1 + ((if i < owner 0 then X else X).history J).2‖ ≤ 2
        rw [ite_self]
        exact hζ₂
      exact (D.item5TaylorOldLocal_joined_le hD H 0 b hζH).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  let label {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) (c : Item5InputComponent) :=
    if l owner i = 0 then
      if c ∈ Item5CenteredState.selection D J [] then
        ∑' n, ∑ a, emptyChildLabelMass X X j F 0 0 b (M * s) (fun _ => True) (owner 0) i c n a
      else 0
    else if c = .regular then K + ‖ζ‖ₑ * (if l owner i = 1 then localCap else 0) else 0
  let B {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
    (if l owner i = 0 then ENNReal.ofReal δOrd else 1) * G ^ l owner i
  have hcomponents {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) i :
      (∑ c ∈ Item5InputComponent.all, label owner i c) ≤ B owner i := by
    by_cases hi : l owner i = 0
    · simp only [label, B, hi, ite_true, pow_zero, mul_one]
      have hsel : Item5CenteredState.selection D J [] ⊆ Item5InputComponent.all := by
        intro c _
        cases c <;> simp [Item5InputComponent.all]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsel,
        emptyChildLabelMass_sum_components X X j F 0 0 b (M * s) hb' (fun _ => True)
          (owner 0) i ((hreg owner i hi).trans_lt ENNReal.ofReal_lt_top) (hTaylor owner i hi)]
      have he := inheritedEmptyChildBudget_le_of_history X X j F 0 0 b M hb hM rfl
        (fun _ => True) (owner 0) i δ hζ₂ (hlocal.trans hδ₀) (fun _ => hlocal) _ (hreg owner i hi)
      refine he.trans_eq ?_
      rw [ite_eq_left ⟨hne owner i hi, trivial⟩, ← ENNReal.ofReal_add hO
        (mul_nonneg (D.item5OrdinaryBranchLocalConstant_nonneg b M) hδ)]
    · have hg₁ : 1 ≤ G := le_max_left ..
      have hp : ‖ζ‖ₑ * (if l owner i = 1 then localCap else 0) ≤ ‖ζ‖ₑ * localCap := by
        apply mul_le_mul_right
        split_ifs <;> simp
      simp only [label, B, hi, ite_false, one_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (by simp [Item5InputComponent.all])]
      have hmax : K + ‖ζ‖ₑ * localCap ≤ G := le_max_right ..
      have hlocal : K + ‖ζ‖ₑ * (if l owner i = 1 then localCap else 0) ≤ K + ‖ζ‖ₑ * localCap :=
        add_le_add le_rfl hp
      exact (hlocal.trans hmax).trans (le_self_pow₀ hg₁ hi)
  have hlabel {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) i c :
      label owner i c < ⊤ := by
    have hm : label owner i c ≤ B owner i :=
      (Finset.single_le_sum (f := label owner i) (fun _ _ => zero_le)
        (show c ∈ Item5InputComponent.all by cases c <;> simp [Item5InputComponent.all])).trans
        (hcomponents owner i)
    refine hm.trans_lt (ENNReal.mul_lt_top ?_ (ENNReal.pow_lt_top hG))
    split_ifs <;> simp
  let R {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5UnmarkedVacuumRootedLabel d m) :=
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    if ∀ i, v.2.1.2 i ∈ Item5CenteredState.selection D J ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) then
      (X.vacuumLabelRows J (item5VacuumPinnedWord a.1) ⟨r, d⟩ a.2).cutoffMass F wt else 0
  let out {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) c (d : SourceRGVacuumColorDatum (r + 1)) :=
    ∑ h : ChannelIx d.family,
      ∑' z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i,
        ∑' x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}, R d ⟨owner, ⟨h, c⟩, z, x⟩
  let price {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) :=
    ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l owner i).factorial : ℝ)) *
      ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
  have hout {r : ℕ} (owner : Fin (m + 1) → Fin (r + 1)) c :
      scale * (∑' d, out owner c d) ≤ W * price owner * ∏ i, label owner i (c i) := by
    choose A hA hchild using fun i => X.unmarkedVacuumChild_labelSlices_of_predecessors j owner c i
      F b M C hb' hM hC K hζ (fun hi => (hreg owner i hi).trans_lt ENNReal.ofReal_lt_top)
      (fun hi => hTaylor owner i hi) (fun o ho => by
        have hn : l owner i ≤ m + 1 :=
          (Finset.single_le_sum (f := l owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
            (Item5BranchPlacementLabel.allocationLength_sum (m + 1) (r + 1) owner)
        change l owner i = o + 1 at ho
        rw [ho] at hn
        exact hPos o (Nat.le_of_succ_le_succ hn) F)
    have h := X.sum_unmarkedVacuumCutoff_allColors_le_of_labelSlices J word hword owner c u F hb' h₁ hΓ hM hg
      A (fun i => (hA i).trans_lt (hlabel owner i (c i))) hζ hreserve (fun d h i => hchild i d h u)
    have hm : (∏ i, ∑' n, ∑ a, A i n a) ≤ ∏ i, label owner i (c i) :=
      Finset.prod_le_prod fun i _ => hA i
    refine h.trans ((mul_le_mul_right hm _).trans_eq ?_)
    rw [show ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
        ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) =
        W * ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l owner i).factorial : ℝ)) by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]]
    unfold price
    ac_rfl
  have hreindex (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) :
      (∑' v, R d v) = ∑ owner, ∑' c, out owner c d := by
    rw [ENNReal.tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun owner _ => ?_
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod', tsum_fintype]
    simp_rw [ENNReal.tsum_prod']
    exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
  have hseries :
      (∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), price owner * ∏ i, B owner i) ≤
        G ^ word.length * ENNReal.ofReal ((max 1 lam) ^ word.length) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ word.length * (1 / 2 : ℝ) ^ r) := by
    refine (le_of_eq ?_).trans (item5_vacuumAllocation_series_le_of_smallness word lam δOrd G
      (div_nonneg h₁ hΓ.le) hδOrd hActivity hsmall)
    refine tsum_congr fun r => ?_
    let E := Equiv.arrowCongr (finCongr hword).symm (Equiv.refl (Fin (r + 1)))
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun owner _ => ?_
    have hlen (i : Fin (r + 1)) : (subword word (E owner) i).length = l owner i := by
      let Q : {a : Fin word.length // (E owner) a = i} ≃ {a : Fin (m + 1) // owner a = i} :=
        (finCongr hword).subtypeEquivOfSubtype (p := fun t => owner t = i)
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (((item5SubwordSlotEquiv word (E owner) i).trans Q).trans (item5AllocationSlotsEquiv owner i).symm)
    simp only [price, B, hlen, hword]
  have htotal : scale * (X.addressVacuumRows J e).cutoffMass F wt ≤ bound := by
    have hcut := X.addressVacuumRows_cutoffMass_le_rooted J m F u p
    rw [hp] at hcut
    refine (mul_le_mul_right hcut scale).trans ?_
    change scale * (∑' r, ∑' d, ∑' v, R d v) ≤ _
    simp_rw [hreindex]
    rw [← ENNReal.tsum_mul_left]
    have hall : (∑' r : ℕ, scale * ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑' c : Fin (r + 1) → Item5InputComponent,
          out owner c d) ≤
        ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), W * (price owner * ∏ i, B owner i) := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
      refine Finset.sum_le_sum fun owner _ => ?_
      rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_le_tsum fun c => hout owner c).trans ?_
      rw [ENNReal.tsum_mul_left, inheritedChildLabelCap_tsum_componentProduct
        (fun _ i c => label owner i c) (fun _ => false)]
      change (W * price owner) * (∏ i, ∑ c ∈ Item5InputComponent.all, label owner i c) ≤
        W * (price owner * ∏ i, B owner i)
      rw [← mul_assoc W (price owner)]
      exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hcomponents owner i) _
    refine hall.trans ?_
    simp_rw [← Finset.mul_sum, ENNReal.tsum_mul_left]
    exact mul_le_mul_right hseries W
  have hres := mul_le_mul_right htotal scale⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hscale₀ hscale₁, one_mul] at hres
  exact hres

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
