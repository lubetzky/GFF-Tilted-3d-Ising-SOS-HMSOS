-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceTestedChildren
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceCofactorPivots

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyLabels
import Mathlib.Tactic

/-! # Fresh residual entries with ordered tests -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the tested residual-entry marks while retaining each ordered
source allocation. Their child cutoff sums are identical on the new prefix. -/
theorem packet9_fieldCofactorBirth_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (k : ℕ) (hr : k + 1 = d.pairs - h.1.val.toList.length)
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let Space := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i)
      (Y.addressRemainder J)
    let cap i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
          (d.degree i) l else 0
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let ζ := max ‖1 + (P.history J).2‖ ‖1 + (Q.history J).2‖
    let rel := (‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖) * (cΓ * s)
    let gram := ((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k)
    let e := finCongr hr
    let C := ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ) *
      ENNReal.ofReal gram
    1 + KernelChart.z H ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      ∑ i : Fin (k + 1), ∑ l : Fin (k + 1),
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr (.inr (e i, e l))⟩, z, x⟩
        rootedBranchFactor X Y J d pivot v κ b t τ 0 *
          (∏ i, (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a)) *
          ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      C * ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner},
            c₁ / s))) := by
  intro J X Y H s I Space g U cap N ζ rel gram e C hζ hc hreg hTaylor
  let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let V := {v : Fin (r + 2) // v ≠ owner 0}
  let ax z := packet9FieldOrientations X J d pivot owner c z
  let point := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  let total := c₁ / s
  let row (z : ∀ i, I i) (q : Fin h.1.val.toList.length) :=
    packet9FieldNormalizedLine Q.toPrimitive J d.family pivot (owner 0) h (fun i => (z i).1)
      (ax z) ((κ + τ) * Real.sqrt (Real.sqrt 2)) M (K.symm q)
  let mark (i l : Fin (k + 1)) :
      Fin h.1.val.toList.length ⊕
        (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)) :=
    .inr (e i, e l)
  let label (z : ∀ i, I i) (x : Space) (i l : Fin (k + 1)) :
      Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr (mark i l)⟩, z, x⟩
  let parent (z : ∀ i, I i) (x : Space) :=
    ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), rootedBranchFactor X Y J d pivot (label z x i l) κ b t τ 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hpoint₀ : 0 ≤ point := by unfold point; positivity
  have hparent z := packet9_fieldCofactorBirth_parent_le_testedPivotRows P Q J d pivot π owner h c z
    k hr hκ hb.le ht hts hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledQ hPQ hζP hζQ (hc z)
  have hrow z q u : 0 ≤ row z q u := ((hparent z).1 (K.symm q)).1 u
  have hpoint z (v : V) (u : Pt) : row z (K v) u ≤ point := by
    simpa only [row, point, Equiv.symm_apply_apply] using ((hparent z).1 v).2.2 u
  have htotal z (v : V) : Summable (row z (K v)) ∧ (∑' u, row z (K v) u) ≤ total := by
    simpa only [row, total, Equiv.symm_apply_apply] using ((hparent z).1 v).2.1
  refine le_trans ?_ (packet9_fieldCovariance_testedSum_le_of_labelSlices X Y j d pivot π owner h c (mark 0 0)
    sibling hsibling F keep A hb hM C hζ hc hreg hTaylor parent row (fun _ => point) (fun _ => total)
    hrow (fun _ => hpoint₀) (fun z v _ => hpoint z v) (fun z v _ => htotal z v) ?_)
  · refine le_of_eq (tsum_congr fun u => tsum_congr fun z => tsum_congr fun x => ?_)
    let B (i l : Fin (k + 1)) (v : Fin (r + 2)) :=
      ∑' a, rootedRequestMass X Y J d pivot (label z x i l) F κ τ v (keep v) u a
    have hB (i l : Fin (k + 1)) (v : Fin (r + 2)) : B i l v = B 0 0 v :=
      (rootedRequestMass_covariance_tsum_eq_diagonalSibling X Y J d pivot π owner h c z x (mark i l)
        (sibling v) v (hsibling v) F κ τ (keep v) u).trans
      (rootedRequestMass_covariance_tsum_eq_diagonalSibling X Y J d pivot π owner h c z x (mark 0 0)
        (sibling v) v (hsibling v) F κ τ (keep v) u).symm
    let proj := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
    let test := ∏ i, ‖A i (proj.2.val i)‖ₑ
    change (∑ i : Fin (k + 1), ∑ l : Fin (k + 1),
      rootedBranchFactor X Y J d pivot (label z x i l) κ b t τ 0 *
        (∏ v, B i l v) * test) = parent z x * (∏ v, B 0 0 v) * test
    simp only [hB, parent, Finset.sum_mul]
  · intro z x
    have hjet i : 0 ≤ (ax z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
      cases ax z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
    have hgram : 0 ≤ gram := by
      unfold gram rel ζ
      positivity
    have hjets := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hjet i)
    have hp := (hparent z).2 x
    rw [mul_assoc gram, ENNReal.ofReal_mul hgram, ENNReal.ofReal_mul hjets,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hjet i), ← mul_assoc] at hp
    refine hp.trans_eq ?_
    simp only [row, C, K, ax, X, Y, N, J, s, Equiv.symm_apply_apply]

end TiltedIsing.Impl.RG.Weak51
end
