-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsRoot

import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.JetKernelTreeMarkedReadout
import Mathlib.Tactic

/-! # Initial-containing untrimmed roots

See the proof of Lemma 5.11 [`lem:rooted-tree`]. Restricting the sum to actual roots meeting a specified
set of children is bounded by summing over a distinguished occurrence.
The self and branching terms remain signed until their rooted norms.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The untrimmed root has a child satisfying P. The branching
condition runs over its ordered slots. -/
@[expose] def RootHasChild {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type} (P : I → Prop) : I ⊕ JetKernelTreeContractedRootIndex G h I → Prop
  | .inl i => P i
  | .inr (.inl i) => P i.2
  | .inr (.inr d) => ∃ j, P (d.2.2 j)

private noncomputable def forgetRootChild {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type} (P : I → Prop) :
    {i : I // P i} ⊕ JetKernelTreeMarkedRootIndex G h I {i : I // P i} →
      I ⊕ JetKernelTreeContractedRootIndex G h I
  | .inl i => .inl i.val
  | .inr (.inl d) => .inr (.inl (d.1, d.2.val))
  | .inr (.inr d) => .inr (.inr ⟨d.1, d.2.2.1, fun j =>
      if hji : j = d.2.1 then
        (cast (by simp [JetKernelTreeMarkedSlotIndex, hji]) (d.2.2.2 j) : {i : I // P i}).val
      else cast (by simp [JetKernelTreeMarkedSlotIndex, hji]) (d.2.2.2 j)⟩)

private theorem forgetRootChild_exists {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type} (P : I → Prop) (t : I ⊕ JetKernelTreeContractedRootIndex G h I)
    (ht : RootHasChild G h P t) : ∃ u, forgetRootChild G h P u = t := by
  classical
  rcases t with i | (d | d)
  · exact ⟨.inl ⟨i, ht⟩, rfl⟩
  · exact ⟨.inr (.inl (d.1, ⟨d.2, ht⟩)), rfl⟩
  · obtain ⟨i, hi⟩ := ht
    let s (j : Fin (d.1 + 2)) : JetKernelTreeMarkedSlotIndex I {k : I // P k} i j :=
      if hji : j = i then
        cast (by simp [JetKernelTreeMarkedSlotIndex, hji]) (⟨d.2.2 i, hi⟩ : {k : I // P k})
      else cast (by simp [JetKernelTreeMarkedSlotIndex, hji]) (d.2.2 j)
    refine ⟨.inr (.inr ⟨d.1, i, d.2.1, s⟩), ?_⟩
    simp only [forgetRootChild]
    congr 3
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = i
      · subst j
        simp [s, cast_cast]
      · simp [s, hj, cast_cast]

private theorem forgetRootChild_term {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I : Type} (P : I → Prop) (K : I → JetKernel p) (ζ : ℂ)
    (m : {i : I // P i} ⊕ JetKernelTreeMarkedRootIndex G h I {i : I // P i}) :
    (Sum.elim (fun i : {i : I // P i} => (K i.val).normalize ζ)
      (jetKernelTreeMarkedRootTerm G h K (fun i : {i : I // P i} => K i.val) ζ)) m =
      untrimmedRootTerms G h K ζ (forgetRootChild G h P m) := by
  rcases m with i | (d | d)
  · rfl
  · rfl
  · change jetKernelTreeMarkedBranchingTerm G h K (fun i : {i : I // P i} => K i.val) ζ d = _
    simp only [forgetRootChild, untrimmedRootTerms, jetKernelTreeContractedRootTerm, Sum.elim_inr,
      jetKernelTreeMarkedBranchingTerm, jetKernelTreeBranchingTerm]
    congr 3
    funext j
    unfold jetKernelTreeMarkedSlot
    split <;> rfl

/-- In the untrimmed action, the roots containing a child in P cost
one factor of the mass of that subfamily. The remaining factors are
charged to the ordinary incoming family. Each unmarked root is counted
once even if several children belong to P. -/
theorem untrimmedRootTerms_restrictedMass_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    {κ b s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hb : 0 < b) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I : Type} (P : I → Prop) (K : I → JetKernel p) (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hK : (∑' i, rootNorm (K i) κ b s) ≤ ENNReal.ofReal x)
    (hP : (∑' i : {i : I // P i}, rootNorm (K i.val) κ b s) ≤ ENNReal.ofReal m)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let G := jetKernelCanonicalIntegration g
    (∑' t : {t // RootHasChild G h P t},
      rootNorm (untrimmedRootTerms G h K ζ t.val) κ b (s / 2)) ≤
      ENNReal.ofReal ((8 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * m) := by
  let G := jetKernelCanonicalIntegration g
  let J := {i : I // P i}
  let M (i : J) := K i.val
  let T := untrimmedRootTerms G h K ζ
  let A (i : J) := (M i).normalize ζ
  let B := jetKernelTreeMarkedRootTerm G h K M ζ
  let d := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hs := jetKernelOneStep_le_self_constant 0
    norm_num at hs
    linarith
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hA : (∑' i, rootNorm (A i) κ b (s / 2)) ≤ ENNReal.ofReal (4 * m) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal 4 * rootNorm (M i) κ b s := ENNReal.tsum_le_tsum
        (fun i => (M i).rawCarry_normAt_halve_le S.kappa_nonneg hb.le S.scale_pos ζ hζ)
      _ = ENNReal.ofReal 4 * ∑' i, rootNorm (M i) κ b s := ENNReal.tsum_mul_left
      _ ≤ _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; exact mul_le_mul_right hP _
  have hB : (∑' t, rootNorm (B t) κ b (s / 2)) ≤ ENNReal.ofReal ((d + 4) * m) := by
    apply (ENNReal.tsum_le_tsum (fun t =>
      (B t).normAt_half_le_pretrimNorm κ b s S.kappa_nonneg S.scale_pos.le)).trans
    apply (jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le G h κ b s c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) ζ (S.oneStepEstimate b _ ζ hb le_rfl) hζ
      hreserve K M x m hx hm hCs hK hP (div_nonneg S.line_pos.le S.gram_pos.le) hsmall).trans
    apply ENNReal.ofReal_le_ofReal
    change (d + 4 * (c₁ / cΓ) * x) * m ≤ _
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr hsmall)]
  let u (t : {t // RootHasChild G h P t}) := (forgetRootChild_exists G h P t.val t.property).choose
  have hu (t : {t // RootHasChild G h P t}) : forgetRootChild G h P (u t) = t.val :=
    (forgetRootChild_exists G h P t.val t.property).choose_spec
  have hi : Function.Injective u := by
    intro t v he
    exact Subtype.ext ((hu t).symm.trans ((congrArg (forgetRootChild G h P) he).trans (hu v)))
  have hT (t : {t // RootHasChild G h P t}) : Sum.elim A B (u t) = T t.val :=
    (forgetRootChild_term G h P K ζ (u t)).trans (congrArg T (hu t))
  calc
    _ ≤ ∑' t, rootNorm (Sum.elim A B t) κ b (s / 2) := by
      simpa only [hT] using ENNReal.tsum_comp_le_tsum_of_injective hi
        (fun t => rootNorm (Sum.elim A B t) κ b (s / 2))
    _ ≤ _ := by
      rw [ENNReal.summable.tsum_sum ENNReal.summable]
      exact (add_le_add hA hB).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * m) (by positivity : 0 ≤ (d + 4) * m)]
        congr 1
        ring)

end TiltedIsing.Impl.RG.Packet3
