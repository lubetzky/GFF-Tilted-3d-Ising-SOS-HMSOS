-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedChildSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

/-! # The ordered side of an untouched scalar child -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- Any untouched child of a scalar child-mark row can be evaluated using
both cursors equal to that child's chronological side. This keeps the
original cutoff, the geometry, and the ordinary tag on the local leaf. -/
theorem childMass_sibling_eq_diagonal {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hi : i ≠ k)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let side := if i < k then Y else X
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    childMass X Y j d u v F κ τ i keep = childMass side side j d u v F κ τ i keep := by
  intro side v
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (f : _) : JetLeg := (Fin.cast d.vacuum f).elim0
  let p (f : _) : Pt := (Fin.cast d.vacuum f).elim0
  let H (V : Item5PrimitivePrefix D) : Hist j := fun t => V.history t.val
  let K (V : Item5PrimitivePrefix D) := V.addressRemainder j
  let R (V W : Item5PrimitivePrefix D) :=
    out.2.childRequests (D := D) (H V) (H W) (V.source j) (W.source j) d.mask l p i
  have hmark : out.2.2.2.2.2 = .inl k := rfl
  have hrequests (V W : Item5PrimitivePrefix D) :
      let S := out.2.childSlot l p i
      let pos := jetKernelOneStepOccurrences out.2.2.2.1 l p
      let L (Z : Item5PrimitivePrefix D) := (Item5CenteredState.localState D).childPart
        (H Z) (Z.source j) S.word (out.2.2.2.2.1 i (Finset.mem_univ i)) d.family d.mask i pos (.inr ())
      let N (Z : Item5PrimitivePrefix D) := if out.2.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ d.mask i S.legs
        then (1 + KernelChart.z (H Z))⁻¹ ^ (S.degree / 2) else 0
      R V W = if i < k then [.localTerm (L W), .newRemainder S (N W)]
        else [.localTerm (L V), .oldRemainder S (N V)] := by
    intro S pos L N
    simp only [R, Item5CenteredAddress.childRequests, hmark, hi, ite_false]
    rfl
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let picked : Bool := match out.2.2.2.2.2 with
    | .inl m => decide (i = m)
    | .inr _ => false
  let site := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ picked = false then some j else none
  unfold childMass
  dsimp only
  apply congrArg (_ * ·)
  change (Item5ChildRequest.addressList (K X) (K Y) _ site (R X Y)).cutoffMass F _ =
    (Item5ChildRequest.addressList (K side) (K side) _ site (R side side)).cutoffMass F _
  generalize site = s₀
  have hXY := hrequests X Y
  have hside := hrequests side side
  dsimp only at hXY hside
  by_cases horder : i < k
  · rw [ite_eq_left horder] at hXY hside
    rw [hXY, hside, show side = Y from ite_eq_left horder]
    simp only [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, _) = ∑ t : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases s₀ <;> rfl
  · rw [ite_eq_right horder] at hXY hside
    rw [hXY, hside, show side = X from ite_eq_right horder]
    simp only [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, _) = ∑ t : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases s₀ <;> rfl

/-- The same predecessor-label construction handles every untouched child
by taking its ordered side. Re-express the side's normalization using the
old parent's divisor and the available degree allowance. -/
theorem vacuumBirthSibling_labelSlices_of_predecessor {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (k i : Fin (r + 1)) (hi : i ≠ k) (F : Item5Cutoff) (κ τ b R C a : ℝ)
    (hb : 0 < b) (hR : 0 ≤ R) (ha : 1 ≤ a)
    (keep : List (Option ℕ) → Prop) (pred : ENNReal) :
    let J := j + 1
    let side := if i < k then Y else X
    let s := infraredScale D.shell J
    let ζ := 1 + (X.history J).2
    let ξ := 1 + (side.history J).2
    let l := (item5AllocationSlots owner i).length
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 → ξ ≠ 0 → ‖ζ‖ ≤ a * ‖ξ‖ →
    (∀ e v w, ‖side.source J e v w‖ ≤ C) →
    (l = 0 → Item5OrdinaryRow.mass
      (side.inheritedOrdinaryRegularRows side J F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => side.inheritedTaylorChild side J F τ keep k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ o, l = o + 1 → Env (item5RelativeOccurrenceRow
      (side.addressRemainder J) (D.item5PositiveAddressTransport.remainder side J o)
      F w κ b s s) pred) →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, A n l) ≤
        inheritedChildLabelCap side side j F κ τ b R C keep k i (c i) l pred ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) (u : Pt),
        let Z i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
        let n := d.degree i + 2
        ∃ U V : Z i → ENNReal,
          (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * (ENNReal.ofReal (a ^ n) *
            ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (z : ∀ i, Z i), c i ∈ Item5CenteredState.selection D J
              ((item5AllocationSlots owner i).map (z i).2) →
            (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
              let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
              let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
              childRequestWeight S b s * childMass X Y J d u v F κ τ i keep ≤ U (z i)) ∧
            ENNReal.ofReal ((parentOrientations X J d owner z c i).elim 1 (fun _ => R)) * U (z i) ≤ V (z i) := by
  intro J side s ζ ξ l w hζ hξ hscale hC hreg hTaylor hEnv
  obtain ⟨A, hA, hlabels⟩ := inheritedChild_labelSlices_of_predecessors
    side side j rfl rfl owner c k i F κ τ b R C hb hR hC keep pred hξ hreg hTaylor
    (fun o _ he => (hi he).elim)
    (fun o ho _ => by
      have he := hEnv o ho
      have hside (flag : Bool) : Env (item5RelativeOccurrenceRow
          (Item5ChildRequest.siblingSide (side.addressRemainder J) (side.addressRemainder J) flag)
          (siblingRelativeTransport side side J flag o) F w κ b s s) pred := by
        cases flag <;> exact he
      exact hside _)
  refine ⟨A, hA, ?_⟩
  intro d h u Z n
  obtain ⟨U, V, hV, hbound⟩ := hlabels d h u
  have hnorm : ‖ξ⁻¹ ^ (n / 2)‖ₑ ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * ENNReal.ofReal (a ^ n) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hinv : ‖ξ⁻¹‖ ≤ a * ‖ζ⁻¹‖ := by
      rw [norm_inv, norm_inv, ← div_eq_mul_inv]
      apply (le_div_iff₀ (norm_pos_iff.mpr hζ)).mpr
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hξ)).mpr hscale
    rw [norm_pow, norm_pow]
    calc
      _ ≤ (a * ‖ζ⁻¹‖) ^ (n / 2) := pow_le_pow_left₀ (norm_nonneg _) hinv _
      _ ≤ ‖ζ⁻¹‖ ^ (n / 2) * a ^ n := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.div_le_self _ _)) (by positivity)
  refine ⟨U, V, hV.trans ((mul_le_mul' hnorm le_rfl).trans_eq (mul_assoc ..)), ?_⟩
  intro z hz
  have horient : parentOrientations X J d owner z c i = parentOrientations side J d owner z c i := by
    unfold parentOrientations
    exact item5_centeredChild_orientation_congr _ _ _ _ i _
      (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
  constructor
  · intro x
    dsimp only
    rw [childMass_sibling_eq_diagonal X Y J d owner h c k i hi z x u F κ τ keep]
    exact (hbound z hz).1 x
  · rw [horient]
    exact (hbound z hz).2

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
