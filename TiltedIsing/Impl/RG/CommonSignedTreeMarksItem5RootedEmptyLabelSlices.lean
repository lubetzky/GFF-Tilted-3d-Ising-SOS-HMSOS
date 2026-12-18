-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorSlice

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum

/-! # Complete label slices for empty allocations of a sourced branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

variable {D : KernelChart}

/-- Extend one child's complete legs to the Wick word. The values on
other children play no role in this child's cutoff mass. -/
@[expose] noncomputable def extendChildLegs {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (i : Fin r)
    (l : Fin (a.words i).length → JetLeg) : Fin N → JetLeg :=
  fun j =>
    let v := a.wordSlotsEquiv.symm j
    if h : v.1 = i then l (Fin.cast (congrArg (fun k => (a.words k).length) h) v.2)
    else (0, JetMultiIndex.zero)

theorem extendChildLegs_word {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (i : Fin r)
    (l : Fin (a.words i).length → JetLeg) :
    extendChildLegs a i l ∘ (a.words i).get = l := by
  funext j
  have he := a.wordSlotsEquiv.symm_apply_apply ⟨i, j⟩
  change a.wordSlotsEquiv.symm ((a.words i).get j) = ⟨i, j⟩ at he
  let read (v : Σ k : Fin r, Fin (a.words k).length) :=
    if h : v.1 = i then l (Fin.cast (congrArg (fun k => (a.words k).length) h) v.2)
    else (0, JetMultiIndex.zero)
  change read (a.wordSlotsEquiv.symm ((a.words i).get j)) = l j
  rw [he]
  simp [read]

theorem relativeOccurrence_childLegs {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (pivot : ∀ i, Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (z : ∀ i, Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (i : Fin r) :
    (fun j => (jetKernelOneStepRelativeOccurrence a pivot (fun v => (z v).1)
      ((a.words i).get j)).1) = Prod.fst ∘ (z i).1.val := by
  funext j
  have he : (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
      Σ i : Fin r, Fin (a.words i).length) = ⟨i, j⟩ :=
    a.wordSlotsEquiv.injective (a.get_wordSlot _)
  exact congrArg (fun v : Σ i : Fin r, Fin (a.words i).length => ((z v.1).1.val v.2).1) he

/-- The normalized degree and label array of an empty child is
independent of the canonical color. Taylor uses the full old-unit
local kernel and the sine chart uses the selected component. -/
@[expose] noncomputable def emptyChildLabelMass (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (c : Item5InputComponent) (n : ℕ) (l : Fin (n + 2) → JetLeg) :
    ENNReal :=
  ENNReal.ofReal (sineBranchDegreeWeight b (infraredScale D.shell (j + 1)) (n + 2) *
    if D.loc = .sine then X.inheritedSineLabelSlice Y j F κ τ R keep k i c (n + 2) l
    else X.inheritedTaylorLabelSlice Y (j + 1) F κ τ keep k i (n + 2) l)

/-- An empty allocation supplies one child-relative majorant and its
displacement charge. Their sum is bounded by the color restriction of
the ordinary old-unit label array. The incoming field normalization
is left outside that array. -/
theorem rootedRequestMass_empty_env_and_colorSum_of_regularMass
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hh : X.history (j + 1) = Y.history (j + 1))
    (hΓ : X.source (j + 1) = Y.source (j + 1))
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2))
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
    let g := sineBranchDegreeWeight b s (a.words i).length
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ U U' : Z i → ENNReal,
      (∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (X.source (j + 1)) [] (c i)) i (fun t => (α t, 0))).1
        Env (fun u p => e * rootedRequestMass X Y (j + 1) d pivot v F κ τ i keep u p) (U (z i)) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i)) ∧
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass X Y j F κ τ b R keep k i (c i) (d.degree i) l else 0 := by
  intro s H ζ a Z g hζ hreg hTaylor
  let ℓ (z : Z i) := Prod.fst ∘ z.1.val
  let M (l : Fin (a.words i).length → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt) :=
    X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a d.mask c k i (extendChildLegs a i l) y
  let L (l : Fin (a.words i).length → JetLeg) :=
    (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source (j + 1)) [] (c i)) i (fun t => (extendChildLegs a i l t, 0))).1
  let A (l : Fin (a.words i).length → JetLeg) := ENNReal.ofReal ((L l).elim 1 (fun _ => R))
  let U (z : Z i) := ENNReal.ofReal g * M (ℓ z) z.1.val
  let U' (z : Z i) := A (ℓ z) * U z
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
  have hdeg : 2 ≤ (a.words i).length := by rw [show (a.words i).length = d.degree i + 2 from d.length i]; omega
  refine ⟨U, U', ?_, ?_⟩
  · intro π h z x α v e L'
    have hw : α ∘ (a.words i).get = extendChildLegs a i (ℓ (z i)) ∘ (a.words i).get :=
      (relativeOccurrence_childLegs a pivot owner z i).trans (extendChildLegs_word a i _).symm
    have hmass := ordinaryPinnedBranchInput_eq_of_childWord X Y (j + 1) F κ τ keep a d.mask
      c k i hw (z i).1.val
    have hchild := rootedRequestMass_empty_env_of_ordinaryPinnedInput X Y (j + 1) (Nat.succ_ne_zero j)
      d pivot owner k i hi hh hΓ π h c z x F κ τ b hb.le keep
    have hg' : b ^ (a.words i).length / ((a.words i).length).factorial *
        s ^ (-engineeringDimension (a.words i).length 0) = g := by
      unfold g sineBranchDegreeWeight engineeringDimension
      ring_nf
    have hL : L' = L (ℓ (z i)) :=
      congrArg Prod.fst (item5CenteredChild_eq_of_wordSlots a d.mask _ i
        (funext fun t => Prod.ext (congrFun hw t) rfl))
    rw [hL]
    refine ⟨?_, le_rfl⟩
    dsimp only at hchild
    rw [hg', hmass] at hchild
    exact hchild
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
    unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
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

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
