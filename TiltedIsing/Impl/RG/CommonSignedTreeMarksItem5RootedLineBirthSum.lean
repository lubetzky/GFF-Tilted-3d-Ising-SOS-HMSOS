-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedLineBirthSum
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates

import Mathlib.Tactic

/-! # Ordered line births on the actual rooted Wick placements -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_rootedLine_sites {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (v : {i : Fin (r + 1) // i ≠ root}) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
    let p := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let L := jetKernelOneStepRelativeOccurrence a pivot y b
    let R := jetKernelOneStepRelativeOccurrence a pivot y w
    let d := x.val v.val - x.val p
    (z b).2 = L.2 + (if a.owner b = v.val then d else 0) + x.val p ∧
    (z w).2 = R.2 + (if a.owner b = v.val then 0 else d) + x.val p := by
  intro G p z b w L R d
  have ho : (a.owner b = v.val ∧ a.owner w = p) ∨
      (a.owner b = p ∧ a.owner w = v.val) :=
    jetKernelOneStep_parent_slot_owners a h root v
  have hb := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x b)
  have hw := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x w)
  change (z b).2 = L.2 + x.val (a.owner b) at hb
  change (z w).2 = R.2 + x.val (a.owner w) at hw
  rw [hb, hw]
  rcases ho with ⟨ho₁, ho₂⟩ | ⟨ho₁, ho₂⟩
  · simp only [ho₁, ho₂, ite_true, add_zero, d]
    constructor
    · abel
    · trivial
  · have hp : p ≠ v.val :=
      (renormalizedAnchorParent_adj G (wickSpanningTrees_isTree h.1.property).connected root v).ne.symm
    simp only [ho₁, ho₂, hp, ite_false, add_zero, d]
    constructor
    · trivial
    · abel

/-- Sum the tree-line choices and rooted child positions at a fixed
complete Wick history and fixed relative children. The parent-edge
bijection preserves the original line order in the signed telescope.
The two endpoint displacements of each sine covariance are summed
before taking any modulus. -/
theorem Item5PrescribedExpansion.pairedTreeLineBirth_rooted_sum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let k := h.1.val.toList.length
    let s := infraredScale D.shell j
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let b (p : Fin k) := Fin.castAdd n (Fin.castAdd q (bi p))
    let w (p : Fin k) := Fin.castAdd n (Fin.natAdd q (wi p))
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let line (Z : Item5PrescribedExpansion D) (x : P) (p : Fin k) :=
      sineWickCovariance (Z.toPrimitive.paired j).value (α (bi p)) (β (wi p))
        (l (bi p), (z x (b p)).2) (m (wi p), (z x (w p)).2)
    let weight (x : P) (p : Fin k) :=
      jetKernelOneStepLineWeight κ s ((z x (b p)).2 - (z x (w p)).2)
    let C (p : Fin k) := c₁ / s *
      item5CenteredLegCost (M * s) s (α (bi p)) (l (bi p)) *
      item5CenteredLegCost (M * s) s (β (wi p)) (m (wi p))
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let factor := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    (∀ i, Summable (fun x : P => ‖item5ProductMark (line X x) (line Y x) i‖ * (∏ p, weight x p))) ∧
    (∑ i, ∑' x : P, ‖item5ProductMark (line X x) (line Y x) i‖ * (∏ p, weight x p)) ≤
      (k : ℝ) * (factor * ζ ^ (k - 1) * ∏ p, C p) := by
  intro k s bi wi b w P z line weight C ζ factor
  let V := {i : Fin (r + 1) // i ≠ root}
  let key : V ≃ Fin k := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
  let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let E₀ : (V → Pt) ≃ P := renormalizedGraphAnchorEquiv G hc root
  let E : (Fin k → Pt) ≃ P :=
    (Equiv.arrowCongr key.symm (Equiv.refl Pt)).trans E₀
  let u (p : Fin k) := (jetKernelOneStepRelativeOccurrence a pivot y (b p)).2
  let v (p : Fin k) := (jetKernelOneStepRelativeOccurrence a pivot y (w p)).2
  let rev (p : Fin k) := decide (a.owner (b p) ≠ (key.symm p).val)
  let left (p : Fin k) (t : Pt) := (l (bi p), if rev p then u p else u p + t)
  let right (p : Fin k) (t : Pt) := (m (wi p), if rev p then v p + t else v p)
  let L (Z : Item5PrescribedExpansion D) (p : Fin k) (t : Pt) :=
    sineWickCovariance (Z.toPrimitive.paired j).value (α (bi p)) (β (wi p)) (left p t) (right p t)
  let W (p : Fin k) (t : Pt) :=
    jetKernelOneStepLineWeight κ s ((left p t).2 - (right p t).2)
  have hsites (p : Fin k) (f : Fin k → Pt) :
      let x := E f
      let c := x.val (renormalizedAnchorParent G hc root (key.symm p))
      (z x (b p)).2 = (left p (f p)).2 + c ∧
        (z x (w p)).2 = (right p (f p)).2 + c := by
    intro x c
    let i := key.symm p
    have hi : key i = p := key.apply_symm_apply p
    have hdiff : x.val i.val - x.val (renormalizedAnchorParent G hc root i) = f p := by
      change E₀.symm (E₀ (fun v => f (key v))) i = f p
      rw [E₀.symm_apply_apply, hi]
    have h := item5_rootedLine_sites a h root pivot y x i
    dsimp only at h
    change (z x (b (key i))).2 =
        u (key i) + (if a.owner (b (key i)) = i.val then _ else 0) + _ ∧
      (z x (w (key i))).2 =
        v (key i) + (if a.owner (b (key i)) = i.val then 0 else _) + _ at h
    rw [hdiff, hi] at h
    by_cases hb : a.owner (b p) = i.val
    · have hrev : rev p = false := decide_eq_false (not_not_intro hb)
      simpa only [left, right, hrev, Bool.false_eq_true, ite_false, hb, ite_true, add_zero] using h
    · have hrev : rev p = true := decide_eq_true hb
      simpa only [left, right, hrev, ite_true, hb, ite_false, add_zero] using h
  have hline (Z : Item5PrescribedExpansion D) (f : Fin k → Pt) :
      line Z (E f) = fun p => L Z p (f p) := by
    funext p
    let c := (E f).val (renormalizedAnchorParent G hc root (key.symm p))
    obtain ⟨hL, hR⟩ := hsites p f
    change (z (E f) (b p)).2 = (left p (f p)).2 + c at hL
    change (z (E f) (w p)).2 = (right p (f p)).2 + c at hR
    simp only [line, hL, hR, L]
    simpa only [left, right] using
      (sineWickCovariance_translate _ (Z.toPrimitive.paired j).translate (α (bi p)) (β (wi p)) c
        (left p (f p)) (right p (f p)))
  have hweight (f : Fin k → Pt) (p : Fin k) : weight (E f) p = W p (f p) := by
    obtain ⟨hL, hR⟩ := hsites p f
    simp only [weight, W, hL, hR, add_sub_add_right_eq_sub]
  have haxis p : D.loc = .sine ∧ 0 < j ∨ α (bi p) = none ∧ β (wi p) = none :=
    haxes.imp_right fun h => ⟨h.1 _, h.2 _⟩
  have hterm (i : Fin k) (f : Fin k → Pt) :
      ‖item5ProductMark (line X (E f)) (line Y (E f)) i‖ * (∏ p, weight (E f) p) =
        ‖item5ProductMark (fun p => L X p (f p)) (fun p => L Y p (f p)) i‖ * (∏ p, W p (f p)) := by
    simp only [hline, hweight]
  refine ⟨?_, ?_⟩
  · intro i
    apply E.summable_iff.mp
    exact (X.pairedProductLineBirth_sum_le_of_shell Y j k hX hY hXY
      (l ∘ bi) (m ∘ wi) (α ∘ bi) (β ∘ wi) u v rev i haxis).1.congr (fun f => (hterm i f).symm)
  · calc
      _ = ∑ i, ∑' f : Fin k → Pt,
          ‖item5ProductMark (fun p => L X p (f p)) (fun p => L Y p (f p)) i‖ *
            (∏ p, W p (f p)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← E.tsum_eq]
        exact tsum_congr (hterm i)
      _ ≤ _ :=
        X.pairedTreeLineBirth_sum_le_of_shell Y j k hX hY hXY hd hc₁ hM
          (l ∘ bi) (m ∘ wi) (α ∘ bi) (β ∘ wi) u v rev haxis

end TiltedIsing.Impl.RG.Packet3
