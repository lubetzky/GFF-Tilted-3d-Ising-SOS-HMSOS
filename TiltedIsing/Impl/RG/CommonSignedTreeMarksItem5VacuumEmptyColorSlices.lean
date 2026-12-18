-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum

/-! # Complete label slices of empty vacuum allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- An empty allocation of an inherited vacuum history uses the ordinary
old-unit child label mass. The same label array works for every vacuum
color. In the sine case the selected component pays its displacement
radius before the color sum. The tag filter remains on the original cutoff. -/
theorem inheritedEmptyChild_labelSlices_of_regularMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hH : Y.history (j + 1) = X.history (j + 1))
    (hΓ : Y.source (j + 1) = X.source (j + 1))
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (k i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 1) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let Z t := Item5ChildAllocation (L := JetLeg) a d.vacuumPivot owner t
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ U U' : Z i → ENNReal,
      (∀ (h : ChannelIx a) (u : Pt) (z : ∀ t, Z t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let S := item5RootedBranchChildRequest a d.vacuumPivot owner u z x i
        childRequestWeight S b s * childMass X Y (j + 1) d u v F κ τ i keep ≤ U (z i) ∧
          ENNReal.ofReal ((parentOrientations X (j + 1) d owner z c i).elim 1 (fun _ => R)) *
            U (z i) ≤ U' (z i)) ∧
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass X Y j F κ τ b R keep k i (c i) (d.degree i) l else 0 := by
  intro s H ζ a Z hζ hreg hTaylor
  let pivot := d.vacuumPivot
  let g := sineBranchDegreeWeight b s (a.words i).length
  let ℓ (z : Z i) := Prod.fst ∘ z.1.val
  let M (l : Fin (a.words i).length → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt) :=
    X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a d.mask c k i (extendChildLegs a i l) y
  let L (l : Fin (a.words i).length → JetLeg) :=
    (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source (j + 1)) [] (c i)) i (fun t => (extendChildLegs a i l t, 0))).1
  let A (l : Fin (a.words i).length → JetLeg) := ENNReal.ofReal ((L l).elim 1 (fun _ => R))
  let U (z : Z i) := ENNReal.ofReal g * M (ℓ z) z.1.val
  let U' (z : Z i) := A (ℓ z) * U z
  have hh : X.history (j + 1) = Y.history (j + 1) :=
    hH.symm
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
  have hdeg : 2 ≤ (a.words i).length := by rw [show (a.words i).length = d.degree i + 2 from d.length i]; omega
  refine ⟨U, U', ?_, ?_⟩
  · intro h u z x v S
    let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
    have hw : α ∘ (a.words i).get = extendChildLegs a i (ℓ (z i)) ∘ (a.words i).get :=
      (relativeOccurrence_childLegs a pivot owner z i).trans (extendChildLegs_word a i _).symm
    have hmass := ordinaryPinnedBranchInput_eq_of_childWord X Y (j + 1) F κ τ keep a d.mask
      c k i hw (z i).1.val
    have hchild := childMass_inheritedEmpty_recenter_of_current X Y (j + 1)
      (Nat.succ_ne_zero j) d owner h c k i hi u z x hH hΓ F κ τ b hb.le keep
    change childRequestWeight S b s * childMass X Y (j + 1) d u v F κ τ i keep =
      ENNReal.ofReal g * X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a d.mask c k i α
        (z i).1.val at hchild
    rw [hmass] at hchild
    have hL : parentOrientations X (j + 1) d owner z c i = L (ℓ (z i)) := by
      unfold parentOrientations
      rw [hi]
      exact congrArg Prod.fst (item5CenteredChild_eq_of_wordSlots a d.mask _ i
        (funext fun t => Prod.ext (congrFun hw t) rfl))
    rw [hL]
    exact ⟨hchild.le, le_rfl⟩
  let I := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
  let N := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ
  let V (l : Fin (a.words i).length → JetLeg) :=
    if D.loc = .sine then X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) _ l
    else X.inheritedTaylorLabelSlice Y (j + 1) F κ τ keep k i _ l
  have hslice (l : Fin (a.words i).length → JetLeg) :
      A l * (∑' y : I, if Prod.fst ∘ y.val = l then M l y.val else 0) ≤
        ENNReal.ofReal (‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * (if d.mask i l then V l else 0)) := by
    have hw := extendChildLegs_word a i l
    cases hD : D.loc with
    | sine =>
      simpa only [M, A, L, V, hD, ite_true, hw] using
        ordinaryPinnedBranchInput_sine_tsum_le_of_labelActivity X Y j hD hh
          F κ τ b R hb hR keep a d.mask c k i hdeg pivot (extendChildLegs a i l) hζ hreg
    | taylor =>
      have hc' : c i = .regular := by
        simpa [Item5CenteredState.selection, hD] using hc
      have hA : A l = 1 := by simp [A, L, hc', Item5CenteredState.component, item5CenteredChild]
      let W (y : I) := if Prod.fst ∘ y.val = l then M l y.val else 0
      have hM (y : I) :
          M l y.val = X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a d.mask
            (fun _ => .regular) k i (extendChildLegs a i l) y.val := by
        unfold M Item5PrimitivePrefix.ordinaryPinnedBranchInput Item5PrimitivePrefix.ordinaryInheritedChildMass
        simp only [hc']
      have h := X.ordinaryPinnedBranchInput_taylor_activity_of_mass Y (j + 1) hD
        (Nat.succ_ne_zero j) hh hζ F κ τ b hb keep a d.mask k i hdeg (pivot i)
        (extendChildLegs a i l) (hTaylor hD)
      have hsum : Summable (fun y : I => (W y).toReal) ∧
          (∑' y : I, (W y).toReal) =
            ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * (if d.mask i l then V l else 0) := by
        simpa only [W, hM, hw, V, hD, reduceCtorEq, ite_false] using h
      have htop (y : I) : W y ≠ ⊤ := by
        unfold W
        split_ifs
        · unfold M
          exact (ordinaryPinnedBranchInput_lt_top X Y (j + 1) F κ τ keep a d.mask c k i
            (extendChildLegs a i l) y.val).ne
        · exact ENNReal.zero_ne_top
      change A l * (∑' y : I, W y) ≤ _
      rw [hA, one_mul, ← hsum.2, ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum.1]
      exact ENNReal.tsum_le_tsum fun y => (ENNReal.ofReal_toReal (htop y)).symm.le
  have hinj (l : Fin (a.words i).length → JetLeg) :
      Function.Injective (fun z : {z : Z i // ℓ z = l} => (z.val.1 : I)) := by
    intro z z' he
    apply Subtype.ext
    apply Prod.ext he
    funext e
    have hempty := item5AllocationSlots_mem owner i e
    rw [hi] at hempty
    exact False.elim (List.not_mem_nil hempty)
  have hbound (l : Fin (a.words i).length → JetLeg) :
      (∑' z : {z : Z i // ℓ z = l}, U' z.val) ≤
        N * (if d.mask i l then ENNReal.ofReal (g * V l) else 0) := by
    have hpoint (z : {z : Z i // ℓ z = l}) :
        U' z.val = ENNReal.ofReal g * (A l *
          (if Prod.fst ∘ z.val.1.val = l then M l z.val.1.val else 0)) := by
      have hz := z.property
      change ℓ z.val = l at hz
      simp only [U', U, hz, show Prod.fst ∘ z.val.1.val = l from hz, ite_true]
      ac_rfl
    simp_rw [hpoint, ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (mul_le_mul_right
      (ENNReal.tsum_comp_le_tsum_of_injective (hinj l) (fun y : I =>
        if Prod.fst ∘ y.val = l then M l y.val else 0)) (A l)) (ENNReal.ofReal g)).trans ?_
    refine (mul_le_mul_right (hslice l) (ENNReal.ofReal g)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hg]
    by_cases hl : d.mask i l
    · simp only [hl, ite_true]
      rw [show N = ENNReal.ofReal ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ from (ofReal_norm _).symm]
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      ring
    · simp [hl]
  let E := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
  rw [← ENNReal.tsum_fiberwise U' ℓ, tsum_fintype, Finset.mul_sum]
  refine (Finset.sum_le_sum fun l _ => hbound l).trans_eq ?_
  refine Fintype.sum_equiv E _ _ fun l => ?_
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) (E l) := by
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h t
      simpa [E] using h (Fin.cast (d.length i).symm t)
    · intro h t
      simpa [E] using h (Fin.cast (d.length i) t)
  congr 1
  refine if_congr hm ?_ rfl
  have hcast {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg)
      (B : (n : ℕ) → (Fin n → JetLeg) → ENNReal) :
      B n f = B n' ((Equiv.arrowCongr (finCongr h) (Equiv.refl JetLeg)) f) := by
    subst n'
    rfl
  exact hcast (d.length i) l fun n f =>
    ENNReal.ofReal (sineBranchDegreeWeight b s n *
      if D.loc = .sine then X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) n f
      else X.inheritedTaylorLabelSlice Y (j + 1) F κ τ keep k i n f)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
