-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovariance
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
import Mathlib.Tactic

/-! # The ordinary covariance birth with the actual child masses -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At a positive ordinary branching shell, the absolute sum over all
covariance marks and free centers is bounded by the complete Wick
factor sum times independently recentered new-side child masses.
A required tag is assigned to one child and its original cutoff is
retained. The left side uses the complete child jet weight so the same
weight appears in the relative product. -/
theorem item5_ordinaryCovarianceBirth_le_relativeProduct
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hj : j ≠ 0) (hr : 0 < r)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent)
    (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) (tag : Bool) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let R := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : R) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      a root pivot).symm (y, x)).val
    let l (x : R) := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
    let p (x : R) := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let addr (x : R) (m : I) : Item5CenteredAddress a [] :=
      ⟨fun i => i.elim0, h, z x ∘ Fin.castAdd n, fun i _ => c i, .inr m⟩
    let G (x : R) (m : I) := (addr x m).wickFactor (D := D) H K (X.source j) (Y.source j)
      mask (X.paired j).value (Y.paired j).value (l x) (p x)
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
      ((addr x m).addressChildren (D := D) H K (X.source j) (Y.source j) mask
        (X.paired j).value (Y.paired j).value (l x) (p x)
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
        (w select)) ≤
      (∑' x : R, ∑ m : I, ‖G x m‖ₑ * ∏ i, line x i) *
      ∑ k, ∏ i, Y.ordinaryPinnedBranchInput Y j F κ τ (keep k i)
        a mask c (other i) i α (y i).val := by
  intro s H K R z l p α k I addr G line w select keep other
  let B (k i : Fin (r + 1)) := Y.ordinaryPinnedBranchInput Y j F κ τ (keep k i)
    a mask c (other i) i α (y i).val
  let W (x : R) := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s (p x))))
  let L (x : R) := w (fun _ => True) [] (item5WickLinks j h.2.val (Prod.snd ∘ z x)) []
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  let C (x : R) (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z x ∘ (a.words i).get))))
  let M (x : R) (v i : Fin (r + 1)) :=
    Y.ordinaryInheritedChildMass Y j F τ (keep v i) a mask c (other i) i (z x)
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
    rw [← hα, Y.ordinaryPinnedBranchInput_eq_of_spatial Y j F κ τ _ a mask c
      (other i) i root pivot y x, hα, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
  have hpoint (x : R) (m : I) :
      ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (p x)))) *
        ((addr x m).addressChildren (D := D) H K (X.source j) (Y.source j) mask
          (X.paired j).value (Y.paired j).value (l x) (p x) (X.addressRemainder j)
          (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
          (w select) ≤
      (‖G x m‖ₑ * ∏ i, line x i) * ∑ v, ∏ i, B v i := by
    have hz : jetKernelOneStepOccurrences (addr x m).2.2.1 (l x) (p x) = z x := by
      funext i
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · simp only [jetKernelOneStepOccurrences, Fin.append_left, addr, Function.comp_apply]
      · simp only [jetKernelOneStepOccurrences, Fin.append_right, l, p, Function.comp_apply]
    have hm : (addr x m).2.2.2.2 = .inr m := rfl
    let A := ((addr x m).addressChildren (D := D) H K (X.source j) (Y.source j) mask
      (X.paired j).value (Y.paired j).value (l x) (p x) (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
      (w select)
    have hsplit : A ≤ L x * ‖G x m‖ₑ * ∑ v, ∏ i, M x v i := by
      let site := if j ≠ 0 then some j else none
      let Dchild (v i : Fin (r + 1)) := (Item5ChildRequest.addressList (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) site
        ((addr x m).childRequests (D := D) H K (X.source j) (Y.source j) mask (l x) (p x) i)
        ).cutoffMass F (w (keep v i))
      have ht : A ≤ L x * ‖G x m‖ₑ * ∑ v, ∏ i, Dchild v i := by
        cases tag
        · have hu := (addr x m).cutoffMass_marked_allSegments (D := D) H K (X.source j)
            (Y.source j) mask (X.paired j).value (Y.paired j).value (l x) (p x)
            (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ
          dsimp only at hu
          rw [hz] at hu
          simp only [hm, subword, List.length_nil, List.ofFn_zero, List.filterMap_nil, and_true]
            at hu
          have he : select = fun _ => True := by funext ts; simp [select]
          unfold A
          rw [he, hu]
          have hsum : (∏ i, Dchild 0 i) ≤ ∑ v, ∏ i, Dchild v i :=
            Finset.single_le_sum (f := fun v => ∏ i, Dchild v i)
              (fun _ _ => zero_le) (Finset.mem_univ 0)
          simpa only [Dchild, keep, he, implies_true] using (mul_le_mul_right hsum (L x * ‖G x m‖ₑ))
        · have ht := (addr x m).cutoffMass_tagged_le (D := D) H K (X.source j) (Y.source j) mask
            (X.paired j).value (Y.paired j).value (l x) (p x) (X.addressRemainder j)
            (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ tags
          dsimp only at ht
          rw [hz] at ht
          simpa only [A, Dchild, keep, select, true_implies, hm, subword, List.length_nil,
            List.ofFn_zero, List.filterMap_nil, and_true, site] using ht
      refine ht.trans_eq (congrArg (fun u : ENNReal => L x * ‖G x m‖ₑ * u) ?_)
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro i _
      unfold Dchild
      rw [(addr x m).cutoffMass_covarianceRequests_eq_unmarked H K (X.source j) (Y.source j)
        mask (l x) (p x) i m hm _ _ _ site F (w (keep v i))]
      have hchild := Item5CenteredUnmarkedAddress.cutoffMass_child_eq_diagonalSibling
        Y hj h mask c (other i) i (hother i) (z x) F τ (keep v i)
      simpa only [subword, List.length_nil, List.ofFn_zero, List.filterMap_nil, and_true, site]
        using hchild
    have hjoin : W x * L x ≤ (∏ i, C x i) * ∏ i, line x i :=
      item5_ordinaryBranch_exp_mul_links_le D j a h (Prod.snd ∘ z x) hκ τ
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
