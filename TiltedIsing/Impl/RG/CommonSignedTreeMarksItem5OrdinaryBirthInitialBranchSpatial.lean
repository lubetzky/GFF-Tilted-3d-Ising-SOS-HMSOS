-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovariance

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice
import Mathlib.Tactic

/-! # Ordinary covariance birth placements at the initial shell -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At the initial ordinary branching shell, the absolute sum over all
covariance marks and free centers is bounded by the complete Wick
factor sum times independently recentered new-side child masses.
A required tag is assigned to one child and its original cutoff is
retained. The left side uses the complete child jet weight so the same
weight appears in the relative product. -/
theorem item5_ordinaryInitialCovarianceBirth_le_relativeProduct
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n : ℕ}
    (hz₀ : (Y.history 0).2 = 0) (hr : 0 < r)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) (tag : Bool) :
    let s := infraredScale D.shell 0
    let H : Hist 0 := fun i => X.history i.val
    let K : Hist 0 := fun i => Y.history i.val
    let R := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : R) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      a root pivot).symm (y, x)).val
    let l (x : R) := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
    let p (x : R) := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let addr (x : R) (m : I) : Item5CenteredAddress a [] :=
      ⟨fun i => i.elim0, h, z x ∘ Fin.castAdd n, fun _ _ => .regular, .inr m⟩
    let G (x : R) (m : I) := (addr x m).wickFactor (D := D) H K (X.source 0) (Y.source 0)
      mask (X.paired 0).value (Y.paired 0).value (l x) (p x)
    let line (x : R) i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z x) i).1
      (wickLineSites h.2.val (Prod.snd ∘ z x) i).2))
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (k i : Fin (r + 1)) (ts : List (Option ℕ)) := i = k → select ts
    let other (i : Fin (r + 1)) := i + 1
    (∑' x : R, ∑ m : I,
      ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (p x)))) *
      ((addr x m).addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
        (X.paired 0).value (Y.paired 0).value (l x) (p x)
        (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
        (w select)) ≤
      (∑' x : R, ∑ m : I, ‖G x m‖ₑ * ∏ i, line x i) *
      ∑ k, ∏ i, Y.ordinaryPinnedBranchInput Y 0 F κ τ (keep k i)
        a mask (fun _ => .regular) (other i) i α (y i).val := by
  intro s H K R z l p α k I addr G line w select keep other
  let B (k i : Fin (r + 1)) := Y.ordinaryPinnedBranchInput Y 0 F κ τ (keep k i)
    a mask (fun _ => .regular) (other i) i α (y i).val
  let W (x : R) := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s (p x))))
  let L (x : R) := w (fun _ => True) [] (item5WickLinks 0 h.2.val (Prod.snd ∘ z x)) []
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  let C (x : R) (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z x ∘ (a.words i).get))))
  let M (x : R) (v i : Fin (r + 1)) :=
    Y.ordinaryInheritedChildMass Y 0 F τ (keep v i) a mask (fun _ => .regular) (other i) i (z x)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hother (i : Fin (r + 1)) : i ≠ other i := by
    intro he
    have h1 : (1 : Fin (r + 1)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    exact h1 (add_left_cancel ((add_zero i).trans he)).symm
  have hB (x : R) (v i : Fin (r + 1)) : B v i = J i * C x i * M x v i := by
    have hα : Prod.fst ∘ z x = α := by
      funext i
      have hi := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
      have he := congrArg (fun v : JetLeg × Pt => v.1) hi
      exact he
    unfold B
    rw [← hα, Y.ordinaryPinnedBranchInput_eq_of_spatial Y 0 F κ τ _ a mask (fun _ => .regular)
      (other i) i root pivot y x, hα, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
  have hpoint (x : R) (m : I) :
      ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (p x)))) *
        ((addr x m).addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
          (X.paired 0).value (Y.paired 0).value (l x) (p x) (X.addressRemainder 0)
          (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
          (w select) ≤
      (‖G x m‖ₑ * ∏ i, line x i) * ∑ v, ∏ i, B v i := by
    have hz : jetKernelOneStepOccurrences (addr x m).2.2.1 (l x) (p x) = z x := by
      funext i
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · simp only [jetKernelOneStepOccurrences, Fin.append_left, addr, Function.comp_apply]
      · simp only [jetKernelOneStepOccurrences, Fin.append_right, l, p, Function.comp_apply]
    have hm : (addr x m).2.2.2.2 = .inr m := rfl
    let A := ((addr x m).addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
      (X.paired 0).value (Y.paired 0).value (l x) (p x) (X.addressRemainder 0)
      (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
      (w select)
    have hsplit : A ≤ L x * ‖G x m‖ₑ * ∑ v, ∏ i, M x v i := by
      let site : Option ℕ := none
      let Dchild (v i : Fin (r + 1)) := (Item5ChildRequest.addressList (X.addressRemainder 0)
        (Y.addressRemainder 0) (X.addressRemainderChange Y 0) site
        ((addr x m).childRequests (D := D) H K (X.source 0) (Y.source 0) mask (l x) (p x) i)
        ).cutoffMass F (w (keep v i))
      have ht : A ≤ L x * ‖G x m‖ₑ * ∑ v, ∏ i, Dchild v i := by
        cases tag
        · have hu := (addr x m).cutoffMass_marked_allSegments (D := D) H K (X.source 0)
            (Y.source 0) mask (X.paired 0).value (Y.paired 0).value (l x) (p x)
            (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F τ
          dsimp only at hu
          rw [hz] at hu
          simp only [hm, subword, List.length_nil, List.ofFn_zero, List.filterMap_nil, and_true,
            ne_eq, not_true_eq_false, ite_false] at hu
          have he : select = fun _ => True := by funext ts; simp [select]
          unfold A
          rw [he, hu]
          have hsum : (∏ i, Dchild 0 i) ≤ ∑ v, ∏ i, Dchild v i :=
            Finset.single_le_sum (f := fun v => ∏ i, Dchild v i)
              (fun _ _ => zero_le) (Finset.mem_univ 0)
          simpa only [Dchild, keep, he, implies_true, site, L, G, w, addr] using (mul_le_mul_right hsum (L x * ‖G x m‖ₑ))
        · have ht := (addr x m).cutoffMass_tagged_le (D := D) H K (X.source 0) (Y.source 0) mask
            (X.paired 0).value (Y.paired 0).value (l x) (p x) (X.addressRemainder 0)
            (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F τ tags
          dsimp only at ht
          rw [hz] at ht
          simpa only [A, Dchild, keep, select, true_implies, hm, subword, List.length_nil,
            List.ofFn_zero, List.filterMap_nil, and_true, site, L, G, w, addr, ne_eq,
            not_true_eq_false, false_and, ite_false] using ht
      refine ht.trans_eq (congrArg (fun u : ENNReal => L x * ‖G x m‖ₑ * u) ?_)
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro i _
      unfold Dchild
      rw [(addr x m).cutoffMass_covarianceRequests_eq_unmarked H K (X.source 0) (Y.source 0)
        mask (l x) (p x) i m hm _ _ _ site F (w (keep v i))]
      let u : Item5CenteredUnmarkedAddress a [] :=
        ⟨fun i => i.elim0, h, z x ∘ Fin.castAdd n, fun _ _ => .regular⟩
      have hzK : KernelChart.z K = 0 := hz₀
      have hc := u.cutoffMass_child_initial_eq (D := D) K hzK (Y.source 0)
        mask (l x) (p x) i rfl (Y.addressRemainder 0) F (w (keep v i))
      have he := Y.ordinaryInheritedChildMass_initial_diagonal_eq hz₀ a mask (other i) i
        (hother i) (z x) F τ (keep v i)
      dsimp only at hc he
      rw [hc]
      unfold M
      rw [he]
      simp only [Item5CenteredUnmarkedAddress.childSlot, u, subword,
        List.length_nil, List.ofFn_zero, List.filterMap_nil]
      rw [show jetKernelOneStepOccurrences u.2.2.1 (l x) (p x) = z x from hz]
    have hjoin : W x * L x ≤ (∏ i, C x i) * ∏ i, line x i :=
      item5_ordinaryBranch_exp_mul_links_le D 0 a h (Prod.snd ∘ z x) hκ τ
    have hjet : ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get))) = ∏ i, J i := by
      unfold J
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
        Finset.prod_pow_eq_pow_sum]
    change ENNReal.ofReal (_ * _) * A ≤ _
    rw [ENNReal.ofReal_mul (pow_nonneg hs.le _), hjet]
    change (∏ i, J i) * W x * A ≤ _
    calc
      _ ≤ (∏ i, J i) * (W x * L x) * (‖G x m‖ₑ * ∑ v, ∏ i, M x v i) :=
        (mul_le_mul_right hsplit _).trans_eq (by ac_rfl)
      _ ≤ (∏ i, J i) * ((∏ i, C x i) * ∏ i, line x i) *
          (‖G x m‖ₑ * ∑ v, ∏ i, M x v i) := mul_le_mul' (mul_le_mul_right hjoin _) le_rfl
      _ = _ := by
        simp_rw [hB x, Finset.prod_mul_distrib, ← Finset.mul_sum]
        ac_rfl
  refine (ENNReal.tsum_le_tsum (fun x => Finset.sum_le_sum (fun m _ => hpoint x m))).trans_eq ?_
  simp only [← Finset.sum_mul, ← ENNReal.tsum_mul_right, B]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- At a fixed relative configuration the complete signed covariance
birth is summed over the free centers and the line and cofactor choices.
The bound retains the original cutoff at each new-side child and the
selected activity on the child supplying the tag. -/
theorem ordinaryInitialBirthCovariance_cutoff_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    (hzP : (P.history 0).2 = 0) (hzQ : (Q.history 0).2 = 0)
    {κ τ c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ + τ)
    (hP : D.item5ShellControl 0 (P.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl 0 (Q.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (hr : 0 < r) (F : Item5Cutoff) (hκ₀ : 0 ≤ κ)
    (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (0 + 1)
    let H : Hist 0 := fun i => old.history i.val
    let K : Hist 0 := fun i => new.history i.val
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell (0 + 1)
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : X) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (∑' x : X, ∑ mark : I,
      let addr : Item5CenteredAddress a [] :=
        ⟨fun u => u.elim0, h, z x ∘ Fin.castAdd n, fun _ _ => .regular, .inr mark⟩
      let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
      let p := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s p))) *
      (addr.addressChildren (D := D) H K (old.source 0) (new.source 0) mask
        (old.paired 0).value (new.paired 0).value l p
        (old.addressRemainder 0) (new.addressRemainder 0) (old.addressRemainderChange new 0)
        ).cutoffMass F (w select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (d * ((r : ℝ) + (q - r : ℕ) ^ 2) *
          ((c₁ / s) ^ r * (cΓ * s) ^ (q - r)))) *
      ∑ p, ∏ i, new.ordinaryPinnedBranchInput new 0 F κ τ (keep p i)
        a mask (fun _ => .regular) (i + 1) i α (y i).val := by
  intro old new H K s t k I X z α select keep w
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let J := t ^ e / s ^ (f + e)
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ
  let P₀ := d * ((r : ℝ) + ((q - r : ℕ) : ℝ) ^ 2) *
    ((c₁ / s) ^ r * (cΓ * s) ^ (q - r))
  let A := ∑ p, ∏ i, new.ordinaryPinnedBranchInput new 0 F κ τ (keep p i)
    a mask (fun _ => .regular) (i + 1) i α (y i).val
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have ht₀ : 0 < t := by rw [ht]; positivity
  have ht₁ : t ≤ s := by rw [ht]; linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hratP : 1 + (P.history 0).2 ≠ 0 := by simp [hzP]
  have hratQ : 1 + (Q.history 0).2 ≠ 0 := by simp [hzQ]
  have hnew : (new.history 0).2 = 0 := hzQ
  have hsum := item5_ordinaryInitialCovarianceBirth_le_relativeProduct old new hnew hr a h mask
    root pivot y F hκ₀ τ tags tag
  have hwick := P.ordinaryBirthCovariance_factor_tsum_le_of_shell Q 0 hκ hP hQ hPQ
    hratP hratQ hd h₁ hΓ hM (U := 1) (activity := d) le_rfl
    (by simp [hzP]) (by simp [hzQ]) (by simp [hzP, hzQ]) a mask h root pivot y
    (fun _ => .regular) (by intro i; simp [Item5CenteredState.selection])
  let O i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
    (old.source 0) [] .regular) i (fun i => (α i, 0))).1
  have hn (i : Fin (r + 1)) : O i = none := rfl
  have haxes (p : Fin (q + q + n)) : wickSineAxis O p = none := by
    unfold wickSineAxis
    dsimp only
    rw [hn]
    rfl
  have hcost := item5CenteredLegCost_product O (M * s) s
    (α ∘ Fin.castAdd n ∘ Fin.castAdd q) (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  change _ ≤ N * ENNReal.ofReal (d * ((r : ℝ) + (q - r : ℕ) ^ 2) *
    ((1 * (c₁ / s)) ^ r * (1 * (cΓ * s)) ^ (q - r)) *
    ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis O (Fin.castAdd n (Fin.castAdd q i)))
        (α (Fin.castAdd n (Fin.castAdd q i)))) *
      ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis O (Fin.castAdd n (Fin.natAdd q i)))
        (α (Fin.castAdd n (Fin.natAdd q i))))) at hwick
  have hO : (∏ i, (O i).elim 1 (fun _ => M * s)) = 1 := by simp [hn]
  simp only [Function.comp_apply, hO, one_mul] at hcost
  simp only [one_mul, hcost] at hwick
  have hbase := hsum.trans (mul_le_mul_left hwick A)
  refine le_trans ?_ (le_trans (mul_le_mul_right hbase (ENNReal.ofReal J)) ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    dsimp only
    have hα : Prod.fst ∘ z x = α := by
      funext i
      have hi := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
      have he := congrArg (fun v : JetLeg × Pt => v.1) hi
      exact he
    have he : jetWordOrder (Prod.fst ∘ z x ∘ Fin.natAdd (q + q)) = e :=
      congrArg (fun v : Fin (q + q + n) → JetLeg => jetWordOrder (v ∘ Fin.natAdd (q + q))) hα
    have horder : (∑ i, jetWordOrder (α ∘ (a.words i).get)) = f + e :=
      item5_ordinaryBranch_jetOrder a α
    rw [← mul_assoc, ← ENNReal.ofReal_mul hJ, horder, he]
    have hcancel : J * s ^ (f + e) = t ^ e :=
      div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
    rw [← mul_assoc J, hcancel]
  · change ENNReal.ofReal J * ((N * ENNReal.ofReal (P₀ * s ^ f)) * A) ≤
      (N * ENNReal.ofReal P₀) * A
    have hpay : ENNReal.ofReal J * ENNReal.ofReal (P₀ * s ^ f) ≤
        ENNReal.ofReal P₀ := by
      rw [← ENNReal.ofReal_mul hJ]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (J * s ^ f) * P₀ := by ac_rfl
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (item5_ordinaryBranch_jetRatio_le hs ht₀.le ht₁ e f) hP₀).trans_eq
          (one_mul _)
    exact (le_of_eq (by ac_rfl :
      ENNReal.ofReal J * ((N * ENNReal.ofReal (P₀ * s ^ f)) * A) =
        (N * (ENNReal.ofReal J * ENNReal.ofReal (P₀ * s ^ f))) * A)).trans
      (mul_le_mul_left (mul_le_mul_right hpay N) A)

/-- Sum the actual covariance birth at one complete field label over
all pinned positions. The primitive factors are common to the label
and the independent position sums therefore factor into the actual
child slices. -/
theorem ordinaryInitialBirthCovariance_label_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    (hzP : (P.history 0).2 = 0) (hzQ : (Q.history 0).2 = 0)
    {κ τ c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ + τ)
    (hP : D.item5ShellControl 0 (P.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl 0 (Q.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (pin : Fin n) (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin (q + q + n) → JetLeg)
    (hr : 0 < r) (F : Item5Cutoff) (hκ₀ : 0 ≤ κ)
    (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (0 + 1)
    let H : Hist 0 := fun i => old.history i.val
    let K : Hist 0 := fun i => new.history i.val
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell (0 + 1)
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let Z := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let Pinned i := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (∑' z : Z, ∑ mark : I,
      let addr : Item5CenteredAddress a [] :=
        ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inr mark⟩
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let p := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s p))) *
      (addr.addressChildren (D := D) H K (old.source 0) (new.source 0) mask
        (old.paired 0).value (new.paired 0).value l p
        (old.addressRemainder 0) (new.addressRemainder 0) (old.addressRemainderChange new 0)
        ).cutoffMass F (w select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (d * ((r : ℝ) + (q - r : ℕ) ^ 2) *
          ((c₁ / s) ^ r * (cΓ * s) ^ (q - r)))) *
      ∑ k, ∏ i, ∑' p : Pinned i, new.ordinaryPinnedBranchInput new 0 F κ τ (keep k i)
        a mask (fun _ => .regular) (i + 1) i α (fun v => (α ((a.words i).get v), p.val v)) := by
  intro old new H K s t k I Z Pinned select keep w
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let y (p : ∀ i, Pinned i) : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot :=
    fun i => ⟨fun k => (α ((a.words i).get k), (p i).val k), (p i).property⟩
  let E := fixedLabelPlacementEquiv a root pivot pin hp α
  rw [← E.tsum_eq, ENNReal.tsum_prod']
  have hE (p : ∀ i, Pinned i) (x : X) :
      (E (p, x)).val =
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y p, x)).val := rfl
  dsimp only
  simp_rw [hE]
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
    ENNReal.ofReal (d * ((r : ℝ) + ((q - r : ℕ) : ℝ) ^ 2) *
      ((c₁ / s) ^ r * (cΓ * s) ^ (q - r)))
  let B (v i : Fin (r + 1)) (p : Pinned i) :=
    new.ordinaryPinnedBranchInput new 0 F κ τ (keep v i) a mask (fun _ => .regular) (i + 1) i α
      (fun u => (α ((a.words i).get u), p.val u))
  have hlabels (p : ∀ i, Pinned i) :
      (fun u => (jetKernelOneStepRelativeOccurrence a pivot (y p) u).1) = α := by
    funext u
    change α ((a.words (a.owner u)).get (a.wordSlot u)) = α u
    exact congrArg α (a.get_wordSlot u)
  have hrows := ENNReal.tsum_le_tsum (fun p : ∀ i, Pinned i => by
    have h := P.ordinaryInitialBirthCovariance_cutoff_tsum_le_of_shell Q hzP hzQ hκ hP hQ hPQ
      hd h₁ hΓ hM a mask h root pivot (y p) hr F hκ₀ tags tag
    dsimp only at h
    have he (u : Fin (q + q + n)) := congrFun (hlabels p) u
    simp only [he] at h
    exact h)
  refine hrows.trans_eq ?_
  change (∑' p : (∀ i, Pinned i), N * ∑ v, ∏ i, B v i (p i)) =
    N * ∑ v, ∏ i, ∑' p, B v i p
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_congr rfl (fun v _ =>
    TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 1) Pinned (B v))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
