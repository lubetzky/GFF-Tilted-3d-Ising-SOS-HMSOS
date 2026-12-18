-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldPins

import TiltedIsing.Impl.RG.RouteBAllocatedTests
import Mathlib.Tactic

/-! # Tested pivot sum for covariance marks -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the tested child product for a covariance mark. The line budget
may vary with the parent line, so the signed line carries its activity at
its own summed or source-pinned price. A residual-entry mark can instead
carry its activity in the parent prefactor. -/
theorem packet9_fieldCovariance_testedSum_le_of_childMass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (κ τ M : ℝ) (C : ENNReal) :
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let V (z : ∀ i, I i) (x : P) : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
    let s := infraredScale D.shell j
    let L z := packet9FieldOrientations X j d pivot owner c z
    let mass u z x i := ∑' a, rootedRequestMass X Y j d pivot (V z x) F κ τ i (keep i) u a
    let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
    ∀ (parent : (∀ i, I i) → P → ENNReal)
      (B : ∀ i, Pt → I i → ENNReal) (ordinary : ∀ i, I i → ENNReal) (cap : Fin (r + 2) → ENNReal),
    let T (i : Fin (r + 2)) x (z : I i) := B i x z *
      ∏ b : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i b).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i b)))‖ₑ
    let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    ∀ (row : (∀ i, I i) → Fin h.1.val.toList.length → Pt → ℝ)
      (point total : Fin h.1.val.toList.length → ℝ),
    let costs (z : ∀ i, I i) (x : P) := ENNReal.ofReal (∏ v,
      row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)))
    (∀ z k x, 0 ≤ row z k x) →
    (∀ k, 0 ≤ point k) →
    (∀ z (v : {v : Fin (r + 2) // v ≠ owner 0}), v.val ∈ Set.range owner →
      ∀ x, row z (K v) x ≤ point (K v)) →
    (∀ z (v : {v : Fin (r + 2) // v ≠ owner 0}), v.val ∉ Set.range owner →
      Summable (row z (K v)) ∧ (∑' x, row z (K v) x) ≤ total (K v)) →
    (∀ z x, parent z x ≤
      C * ((∏ i, charge z i) * costs z x)) →
    (∀ (u : Pt) (z : ∀ i, I i) (x : P) i, charge z i * mass u z x i ≤
      B i (item5BranchAbsolutePivot u z x i) (z i)) →
    (∀ i ∉ Set.range owner, ∀ x z, T i x z ≤ ordinary i z) →
    (∀ i ∉ Set.range owner, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ Set.range owner, (∑' x, ∑' z, T i x z) ≤ cap i) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      parent z x *
        (∏ i, mass u z x i) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      C * ((∏ i, cap i) *
        (ENNReal.ofReal (∏ v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            point (K v.val)) *
          ENNReal.ofReal (∏ v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner},
            total (K v.val)))) := by
  intro I P V s L mass charge parent B ordinary cap T K G row point total costs
    hrow hpoint₀ hpoint hline hparent hdom hfree hfreeSum hpinSum
  let test (u : Pt) (z : ∀ i, I i) (x : P) :=
    ∏ a, ‖A a (((item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)).2.val a)‖ₑ
  have hcharged (u : Pt) (z : ∀ i, I i) (x : P) :
      parent z x *
        (∏ i, mass u z x i) *
        test u z x ≤ C * (((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) *
          test u z x) * costs z x) := by
    as_aux_lemma =>
      let M i := mass u z x i
      let N i := B i (item5BranchAbsolutePivot u z x i) (z i)
      have hraw := hparent z x
      calc
        _ ≤ (C * ((∏ i, charge z i) * costs z x)) * (∏ i, M i) * test u z x := by
          gcongr
        _ = C * ((((∏ i, charge z i) * ∏ i, M i) * test u z x) * costs z x) := by ac_rfl
        _ = C * (((∏ i, charge z i * M i) * test u z x) * costs z x) := by
          rw [Finset.prod_mul_distrib]
        _ ≤ C * (((∏ i, N i) * test u z x) * costs z x) := by
          gcongr with i
          exact hdom u z x i
  have hsum := packet9_pinnedWickChildren_parentMass_le d.family pivot owner
    h.1.val h.1.property row point total hrow hpoint₀
    B A ordinary cap hpoint hline
    hfree hfreeSum hpinSum
  refine (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => hcharged u z x).trans ?_
  simp only [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum C

end TiltedIsing.Impl.RG.Weak51
end
