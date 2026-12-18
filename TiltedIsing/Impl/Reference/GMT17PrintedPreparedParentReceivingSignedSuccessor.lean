-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedStep
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingRawMass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingThirdBranchChild
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshNullCarry
import Mathlib.Tactic

/-! # The signed successor on the actual receiving root addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- A unary tree at each depth, used to tag the zero fresh fast addresses. -/
@[expose] def receivingUnaryShape : (j : ℕ) → ShellTree j
  | 0 => ⟨0, fun _ => .plaquette⟩
  | j + 1 => .inl (receivingUnaryShape j)

/-- Receiving tags, with a fixed unary tree assigned to the zero fresh fast addresses. -/
@[expose] def receivingChildTag {j : ℕ} {I : Type} (child : I → ShellTree j)
    (i : I ⊕ PrintedFastIx (Unit ⊕ I)) : ShellTree (j + 1) :=
  (printedPreparedReceivedTag child i).elim (fun _ => receivingUnaryShape (j + 1)) id

private def receivingInheritedEquiv {j : ℕ} {I : Type} (child : I → ShellTree j)
    (τ : ShellTree (j + 1)) :
    {v : I ⊕ PrintedFastIx (Unit ⊕ I) // printedPreparedReceivedTag child v = .inr τ} ≃
      {v : ContractIx (Unit ⊕ I) // printedPreparedOutputTree child v = .inr τ} where
  toFun
    | ⟨.inl i, hi⟩ => ⟨.inl (.inr i), hi⟩
    | ⟨.inr i, hi⟩ => ⟨.inr i, hi⟩
  invFun
    | ⟨.inl (.inl ()), hi⟩ => nomatch hi
    | ⟨.inl (.inr i), hi⟩ => ⟨.inl i, hi⟩
    | ⟨.inr i, hi⟩ => ⟨.inr i, hi⟩
  left_inv := by rintro ⟨i | i, hi⟩ <;> rfl
  right_inv := by
    rintro ⟨(⟨⟩ | i) | i, hi⟩
    · cases hi
    · rfl
    · rfl

private theorem receivingRepresentative_irrelevant (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) :
    (printedPreparedReceivingRepresentative D l K).IsIrrelevant :=
  (((chartTwoStartUnitCandidate D).rem_isIrrelevant l K).add
    (@JetKernel.trim_isIrrelevant chartCellSampler _ _ D l)).add
    (printedPreparedQuadraticCorrection_irrelevant D l K)

private theorem receivingRoots_irrelevant (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (j : ℕ) :
    ∀ i : (printedPreparedReceivingRoots D a w z j).Ix,
      ((printedPreparedReceivingRoots D a w z j).term i).IsIrrelevant := by
  induction j with
  | zero => exact fun i => receivingRepresentative_irrelevant D 1 _
  | succ j ih =>
    intro i
    change ((Sum.elim _ _ : (printedPreparedReceivingRoots D a w z j).Ix ⊕
      PrintedFastIx _ → JetKernel chartCellFermi) i).IsIrrelevant
    rcases i with i | i
    · exact (ih i).normalize _
    · exact receivingRepresentative_irrelevant D (j + 2) _

/-- Transport every inherited contraction tag to the next prepared
root sum. The incoming carry is already irrelevant. At the fresh
fast-unary addresses the prepared low form is zero, so assigning
those addresses a tree tag adds a zero sum. -/
theorem printedPreparedReceivingRoots_signedSuccessor_of_output {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (child : (printedPreparedReceivingRoots D a w z j).Ix → ShellTree j)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hhalf : ‖(z (j + 1) : ℂ)‖ ≤ 1 / 2) :
    let s : ShellHistory (j + 1) := fun i => (w i, z i)
    let R := printedPreparedReceivingRoots D a w z j
    let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
    let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    let P := printedPreparedReceivingRoots D a w z (j + 1)
    let K (i : O.Ix) := (O.term i).normalize (1 + (z (j + 2) : ℂ))
    (∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0) →
    (∀ i : Fin (j + 2), dressingDefined i.val (s i).2) →
    (∑' i, (wickJoinedReweight (K i) κ (infraredScale D (j + 1))).pretrimNorm κ b
      (infraredScale D (j + 1))) < ⊤ →
    (∑' i, (K i).normAt κ b (infraredScale D (j + 2))) < ⊤ →
    (∀ (τ : ShellTree (j + 1)) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr τ} =>
        (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a j s d q (.inr τ))) →
    PrintedPreparedSignedIncoming D a (z (j + 2)) s P (receivingChildTag child) := by
  intro s R U O P K hZ hD hpre hK hraw τ d q
  let J := {i : O.Ix // printedPreparedOutputTree child i = .inr τ}
  let I := {i : P.Ix // printedPreparedReceivedTag child i = .inr τ}
  let A := {i : P.Ix // receivingChildTag child i = τ}
  let e : I ≃ J := receivingInheritedEquiv child τ
  let t := infraredScale D (j + 2)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hfin (i : O.Ix) : (K i).FiniteAt κ b t := (ENNReal.le_tsum i).trans_lt hK
  have H := printedPreparedReceiving_hasSum_of_rawFibre D a (z (j + 2)) s τ hZ hD
    (hhalf.trans_lt (by norm_num)) (fun i : J => O.term i.val) hκ hb
    ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt hpre)
    ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt hK)
    (hraw τ) d q
  have hterm (i : I) :
      P.term i.val = printedPreparedReceivingRepresentative D (j + 2) (K (e i).val) := by
    rcases i with ⟨i | i, hi⟩
    · let u : O.Ix := .inl (.inr i)
      have hI : (K u).IsIrrelevant := (receivingRoots_irrelevant D a w z j i).normalize _
      exact (printedPreparedReceivingRepresentative_eq_of_irrelevant D (j + 2) (K u)
        hI (hfin u) hκ hb' ht).symm
    · rfl
  let v (i : A) := (P.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  let B : Set A := {i | printedPreparedReceivedTag child i.val = .inr τ}
  have hsupport : Function.support v ⊆ B := by
    intro i hi
    by_contra hn
    have hnot : printedPreparedReceivedTag child i.val ≠ .inr τ := hn
    have htag : printedPreparedReceivedTag child i.val = .inl () := by
      cases he : printedPreparedReceivedTag child i.val with
      | inl u => cases u; rfl
      | inr θ =>
        have hθ : θ = τ := by simpa only [receivingChildTag, he, Sum.elim_inr, id_eq] using i.property
        exact False.elim (hnot (he.trans (congrArg Sum.inr hθ)))
    rcases i with ⟨i | (⟨k, ⟨⟩ | u⟩ | t'), hi⟩
    · cases htag
    · let u : O.Ix := .inr (.inl (k, .inl ()))
      have hz := printedPreparedFreshSelf_nextRepresentative_lowEquivalent_zero_of_finiteAt
        D (j + 1) (Nat.succ_pos j) (preparedParentCellFiniteHistory s) hhalf (w (j + 1))
        (1 + (z (j + 2) : ℂ)) k hκ hb' ht (hfin u)
      have hh := hz (2 * d) (preparedParentCellProbe D q)
        (preparedParentCellProbe_summableFirst D (by omega) q)
      have hz0 : (JetKernel.zero chartCellFermi).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
        simp [JetKernel.lowForm, JetKernel.zero]
      exact hi (hh.trans hz0)
    · cases htag
    · cases htag
  let e' : B ≃ I :=
    ⟨fun i => ⟨i.val.val, i.property⟩, fun i => ⟨⟨i.val, by
      simp only [receivingChildTag, i.property, Sum.elim_inr, id_eq]⟩, i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  have hI := (e.hasSum_iff.mpr H).congr_fun
    (g := fun i : I => (P.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
    (fun i => congrArg
      (fun L : JetKernel chartCellFermi => L.lowForm (2 * d) (preparedParentCellProbe D q)) (hterm i))
  exact (e'.hasSum_iff.mpr hI).congr_fun fun _ => rfl

end TiltedIsing.Impl.Reference.GMT17Printed
