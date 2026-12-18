-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibreMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickExternalFibre

import Mathlib.Tactic

/-! # Reindexing the complete coefficient of one fixed sine mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- The original rescaled Wick row with a fixed distinguished covariance
occurrence. All ordinary child, line and cofactor coefficients use
the same ordered positions as the varied covariance. -/
@[expose] noncomputable def wickSineMarkedCompleteRow
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (z : Fin (q + q + (n + 1)) → JetLeg × Pt) : ℂ :=
  jetKernelOneStepInputProduct d
    (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) z *
    wickHistoryMarkedOccurrence d h
      (fun i j => jetKernelOneStepJetPairing s g.value
        (z (Fin.castAdd (n + 1) (Fin.castAdd q i)))
        (z (Fin.castAdd (n + 1) (Fin.natAdd q j))))
      (fun i j => jetKernelOneStepJetPairing s dg.value
        (z (Fin.castAdd (n + 1) (Fin.castAdd q i)))
        (z (Fin.castAdd (n + 1) (Fin.natAdd q j)))) o

/-- Under absolute convergence of the pinned original rows, the
coefficient with fixed retained sites is the signed sum over precisely
those complete-label fibres. The mark is held fixed in this reindexing. -/
theorem wickSineMarkedCompleteRow_eq_grouped_of_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg) (x : RGAnchoredPositionTuple n)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (hα : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let P := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
    let Y := (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val}
    let X := {y : Fin (r + 1) → Pt // y root = 0}
    let A := wickSineMarkedCompleteRow d h g dg s o mask K
    let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
    let inst (z : Fin (q + q) → JetLeg × Pt) :=
      jetKernelOneStepOccurrences z (α ∘ Fin.natAdd (q + q)) x.val
    Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z ((d.words root).get (P root))).2 = 0} => A z.val) →
    (∑' z : Fin (q + q) → JetLeg × Pt, if (fun i => (inst z i).1) = α then A (inst z) else 0) =
      ∑' u : Y × X,
        let v := ((fun i => (u.1 i).val), u.2)
        if (fun i => ((e.symm v).val i).1) = α ∧ wickCenteredExternal d root P hpin' v = x then
          wickSineJetMarkedFibre s d h g dg mask K L root pivot u.1 u.2 o
        else 0 := by
  intro P e Y X A hpin' inst hA
  let Z := {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
    (z ((d.words root).get (P root))).2 = 0}
  let out (z : Z) : RGAnchoredPositionTuple n :=
    ⟨fun i => (z.val (Fin.natAdd (q + q) i)).2,
      (congrArg (fun j => (z.val j).2) hpin').symm.trans z.property⟩
  let label (z : Z) := fun i => (z.val i).1
  let f (a : Fin (q + q + (n + 1)) → JetLeg) (y : RGAnchoredPositionTuple n) : ℂ :=
    if a = α ∧ y = x then 1 else 0
  let S : Set Z := {z | label z = α ∧ out z = x}
  have hf (z : Z) : f (label z) (out z) * A z.val = S.indicator (fun z => A z.val) z := by
    by_cases hz : z ∈ S
    · simp [f, hz, show label z = α ∧ out z = x from hz]
    · simp [f, hz, show ¬ (label z = α ∧ out z = x) from hz]
  have htest : Summable (fun z : Z => f (label z) (out z) * A z.val) := by
    simp_rw [hf]
    exact hA.indicator S
  have hzero (z : Z) (hz : ¬ ∀ i, wickSineRelativeSupport (L i) ((e z).1 i).val) :
      f (label z) (out z) * A z.val = 0 := by
    by_contra hn
    have hprod : jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) z.val ≠ 0 := by
      intro hc
      apply hn
      dsimp only [A, wickSineMarkedCompleteRow]
      rw [hc, zero_mul, mul_zero]
    have hl : label z = α := by
      by_contra hl
      apply hn
      simp [f, hl]
    apply hz
    intro i
    cases hi : L i with
    | none => trivial
    | some leaf =>
      have htag := hα i leaf hi
      have hword (k : Fin 2) : (z.val ((d.words i).get
          (Fin.cast leaf.length_eq.symm (leaf.order k)))).1 =
          α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k))) := congrFun hl _
      have hs := wickSineRelativeSupport_of_inputProduct_ne_zero d i leaf mask K s
        (hK i leaf hi) z.val hprod (by
          funext k
          change (z.val ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1 = _
          exact (hword k).trans (congrFun htag k))
      change wickSineRelativeSupport (some leaf)
        (fun k => ((z.val ((d.words i).get k)).1,
          (z.val ((d.words i).get k)).2 - (z.val ((d.words i).get (P i))).2))
      have hp : P i = leaf.fixed := by simp only [P, wickSinePivot, hi, Option.elim_some]
      rw [hp]
      exact hs
  have hi := wickInternal_tsum_eq_pinned (α ∘ Fin.natAdd (q + q)) x
    (fun z => if (fun i => (z i).1) = α then A z else 0) _ hpin'
  have hg := wickSineSpatialSupport_tsum_test_eq_grouped L root pivot hpin
    (fun z => A z.val) f htest hzero
  refine hi.trans (?_ : _ = _)
  refine (Eq.trans ?_ hg).trans ?_
  · apply tsum_congr
    intro z
    have he : (∀ j, z.val (Fin.natAdd (q + q) j) = ((α ∘ Fin.natAdd (q + q)) j, x.val j)) ↔
        (∀ j : Fin (n + 1), label z (Fin.natAdd (q + q) j) = α (Fin.natAdd (q + q) j)) ∧
          out z = x := by
      constructor
      · intro H
        exact ⟨fun j => congrArg Prod.fst (H j),
          Subtype.ext (funext fun j => congrArg Prod.snd (H j))⟩
      · rintro ⟨H, hx⟩ j
        exact Prod.ext (H j) (congrFun (congrArg Subtype.val hx) j)
    change (if ∀ j, z.val (Fin.natAdd (q + q) j) = (_, x.val j) then
      if label z = α then A z.val else 0 else 0) = f (label z) (out z) * A z.val
    simp only [he]
    by_cases hl : label z = α
    · simp [f, hl]
    · simp [f, hl]
  · apply tsum_congr
    intro u
    let v := ((fun i => (u.1 i).val), u.2)
    let c := (fun i => ((e.symm v).val i).1) = α ∧ wickCenteredExternal d root P hpin' v = x
    let F := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      A (((wickSineSpatialSupportEquiv L root pivot).symm (u.1, b, u.2)).val.val)
    change (if c then (1 : ℂ) else 0) * F = if c then F else 0
    split_ifs <;> simp

end TiltedIsing.Impl.RG.Packet3
