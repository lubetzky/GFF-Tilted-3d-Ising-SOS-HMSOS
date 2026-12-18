-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum

/-! # Complete child label slices for ordinary covariance births -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At a covariance birth the children are all on the new side. Sum a
single child's fixed-label positions with its displacement radius and
engineering weight. The resulting slice is independent of the Wick
pivot and of the legs assigned to other children. -/
theorem ordinaryBirthCovariance_childSlice_le_of_mass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (i : Fin (r + 2))
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (pivot : ∀ i, Fin (d.family.words i).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let k := i + 1
    let l := α ∘ (a.words i).get
    let L := (item5CenteredChild a d.mask
      ((Item5CenteredState.localState D).component H (X.source (j + 1)) [] (c i))
      i (fun u => (α u, 0))).1
    let E := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X (j + 1) F τ keep k i)
      κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ENNReal.ofReal (sineBranchDegreeWeight b s (a.words i).length) *
      (ENNReal.ofReal (L.elim 1 (fun _ => R)) *
        ∑' p : {p : Fin (a.words i).length → Pt // p (pivot i) = 0},
          X.ordinaryPinnedBranchInput X (j + 1) F κ τ keep a d.mask c k i α
            (fun v => (l v, p.val v))) ≤
      ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        (if jetKernelOneStepWordColorMask (d.color i) (E l) then
          Item5BranchPlacementLabel.emptyChildLabelMass X X j F κ τ b R keep k i (c i)
            (d.degree i) (E l) else 0) := by
  intro s H ζ a k l L E hζ hreg htaylor
  let I := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
  let J := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
  let M (y : Fin (a.words i).length → JetLeg × Pt) :=
    X.ordinaryPinnedBranchInput X (j + 1) F κ τ keep a d.mask c k i α y
  let W (y : J) := if Prod.fst ∘ y.val = l then M y.val else 0
  let g := sineBranchDegreeWeight b s (a.words i).length
  let V (n : ℕ) (l : Fin n → JetLeg) := if D.loc = .sine then
    X.inheritedSineLabelSlice X j F κ τ R keep k i (c i) n l
    else X.inheritedTaylorLabelSlice X (j + 1) F κ τ keep k i n l
  let Q := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
  let T (p : I) : J := ⟨fun v => (l v, p.val v), p.property⟩
  have hT : Function.Injective T := by
    intro p p' h
    exact Subtype.ext (funext fun v => congrArg (fun y : J => (y.val v).2) h)
  have hle :
      (∑' p : I, M (T p).val) ≤ ∑' y : J, W y := by
    simpa only [Function.comp_apply, W, show ∀ p : I, Prod.fst ∘ (T p).val = l
      from fun _ => rfl, ite_true] using ENNReal.tsum_comp_le_tsum_of_injective hT W
  have hdeg : 2 ≤ (a.words i).length := by
    change 2 ≤ (d.family.words i).length
    rw [d.length]
    omega
  have hslice : ENNReal.ofReal (L.elim 1 (fun _ => R)) * (∑' y : J, W y) ≤
      ENNReal.ofReal (Q * (if d.mask i l then V _ l else 0)) := by
    cases hD : D.loc with
    | sine =>
      have h := Item5BranchPlacementLabel.ordinaryPinnedBranchInput_sine_tsum_le_of_labelActivity
        X X j hD rfl F κ τ b R hb hR keep a d.mask c k i hdeg pivot α hζ hreg
      simp only [V, hD, ite_true]
      dsimp only at h
      convert h using 1
      · simp only [J, L, H]
        apply congrArg (fun v : ENNReal => ENNReal.ofReal _ * v)
        apply tsum_congr
        intro y
        unfold W M l
        split_ifs <;> first | rfl | contradiction
      · simp only [l, Q, ζ, H]
        congr 2
    | taylor =>
      have hc' : c i = .regular := by
        simpa [Item5CenteredState.selection, hD] using hc
      have hA : ENNReal.ofReal (L.elim 1 (fun _ => R)) = 1 := by
        simp [L, hc', Item5CenteredState.component, item5CenteredChild]
      have hM (y : J) : M y.val =
          X.ordinaryPinnedBranchInput X (j + 1) F κ τ keep a d.mask
            (fun _ => .regular) k i α y.val := by
        unfold M ordinaryPinnedBranchInput ordinaryInheritedChildMass
        simp only [hc']
      obtain ⟨hsum, hval⟩ : Summable (fun y : J => (W y).toReal) ∧
          (∑' y : J, (W y).toReal) = Q * (if d.mask i l then V _ l else 0) := by
        have h := X.ordinaryPinnedBranchInput_taylor_activity_of_mass X (j + 1) hD (Nat.succ_ne_zero j)
          rfl hζ F κ τ b hb keep a d.mask k i hdeg (pivot i) α (htaylor hD)
        simp only [W, hM, V, hD, reduceCtorEq, ite_false]
        dsimp only at h
        let W₀ (y : J) := (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
          X.ordinaryPinnedBranchInput X (j + 1) F κ τ keep a d.mask (fun _ => .regular) k i α y.val
          else 0).toReal
        have hf : (fun y : J => (if Prod.fst ∘ y.val = l then
            X.ordinaryPinnedBranchInput X (j + 1) F κ τ keep a d.mask (fun _ => .regular) k i α y.val
            else 0).toReal) = W₀ := by
          funext y
          unfold W₀ l
          split_ifs <;> rfl
        rw [hf]
        refine ⟨h.1, h.2.trans ?_⟩
        simp only [l, Q, ζ, H]
        congr 1
      have htop (y : J) : W y ≠ ⊤ := by
        unfold W
        split_ifs
        · exact (ordinaryPinnedBranchInput_lt_top X X (j + 1) F κ τ keep
            a d.mask c k i α y.val).ne
        · exact ENNReal.zero_ne_top
      rw [hA, one_mul, ← hval, ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
      exact ENNReal.tsum_le_tsum fun y => (ENNReal.ofReal_toReal (htop y)).symm.le
  change ENNReal.ofReal g * (ENNReal.ofReal (L.elim 1 (fun _ => R)) *
    ∑' p : I, M (T p).val) ≤ _
  refine (mul_le_mul_right ((mul_le_mul_right hle _).trans hslice) _).trans_eq ?_
  have hg : 0 ≤ g := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    unfold g sineBranchDegreeWeight
    positivity
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) (E l) := by
    unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h t
      simpa [E] using h (Fin.cast (d.length i).symm t)
    · intro h t
      simpa [E] using h (Fin.cast (d.length i) t)
  have hcast {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg)
      (B : (n : ℕ) → (Fin n → JetLeg) → ENNReal) :
      B n f = B n' ((Equiv.arrowCongr (finCongr h) (Equiv.refl JetLeg)) f) := by
    subst n'
    rfl
  by_cases hl : d.mask i l
  · simp only [hl, hm.mp hl, ite_true]
    rw [← ENNReal.ofReal_mul hg, ← ofReal_norm]
    have he := hcast (d.length i) l (fun n f => ENNReal.ofReal (sineBranchDegreeWeight b s n * V n f))
    change ENNReal.ofReal (g * V _ l) = _ at he
    change ENNReal.ofReal (g * (Q * V _ l)) =
      ENNReal.ofReal Q * ENNReal.ofReal (sineBranchDegreeWeight b s (d.degree i + 2) * V _ (E l))
    rw [← he, ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    unfold Q
    ring
  · have hn : ¬jetKernelOneStepWordColorMask (d.color i) (E l) := fun h => hl (hm.mpr h)
    simp only [hl, hn, ite_false, mul_zero, ENNReal.ofReal_zero]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
