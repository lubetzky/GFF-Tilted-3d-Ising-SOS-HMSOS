-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedFullClass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedFullClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchSum
import Mathlib.Tactic

/-! # Substitution of the prepared branching children at receiver two -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Lift the contraction tag to the prepared root index after receiving. -/
def printedPreparedShellTwoLiftTag {I : Type} (child : I → ShellTree 0) :
    I ⊕ PrintedFastIx (Unit ⊕ I) → ShellTree 1
  | .inl u => .inl (child u)
  | .inr v =>
    (printedPreparedOutputTree child (.inr v)).elim
      (fun _ => .inl ⟨0, fun _ => BareEndpoint.plaquette⟩) id

/-- The address of each receiver-two root retains its shell-one branching
tag. A fresh fast unary address is placed in a unary tag. The convention
on the unary tags plays no role in the branching fibres. -/
def printedPreparedShellTwoTree (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) :
    (printedPreparedReceivingRoots D a w z 1).Ix → ShellTree 1 :=
  printedPreparedShellTwoLiftTag (printedPreparedShellOneTree D a (z 1))

private def shellTwoBranchEquiv {I : Type} (child : I → ShellTree 0) {k : ℕ}
    (children : Fin (k + 2) → Unit ⊕ ShellTree 0) :
    {v : I ⊕ PrintedFastIx (Unit ⊕ I) // printedPreparedShellTwoLiftTag child v = .inr ⟨k, children⟩} ≃
      {v : ContractIx (Unit ⊕ I) // printedPreparedOutputTree child v = .inr (.inr ⟨k, children⟩)} where
  toFun
    | ⟨.inl u, hu⟩ => by
      change Sum.inl (child u) = (.inr ⟨k, children⟩ : ShellTree 1) at hu
      exact nomatch hu
    | ⟨.inr v, hv⟩ => ⟨.inr v, by
        change ((printedPreparedOutputTree child (.inr v)).elim
          (fun _ => (Sum.inl ⟨0, fun _ => BareEndpoint.plaquette⟩ : ShellTree 1)) id) = (.inr ⟨k, children⟩ : ShellTree 1) at hv
        cases h : printedPreparedOutputTree child (.inr v) with
        | inl u =>
          rw [h] at hv
          exact nomatch hv
        | inr σ =>
          rw [h] at hv
          exact congrArg Sum.inr hv⟩
  invFun
    | ⟨.inl (.inl u), hu⟩ => nomatch hu
    | ⟨.inl (.inr u), hu⟩ => nomatch hu
    | ⟨.inr v, hv⟩ => ⟨.inr v, by
        change ((printedPreparedOutputTree child (.inr v)).elim
          (fun _ => (Sum.inl ⟨0, fun _ => BareEndpoint.plaquette⟩ : ShellTree 1)) id) = _
        rw [hv]
        rfl⟩
  left_inv := by
    rintro ⟨v | v, hv⟩
    · change Sum.inl (child v) = (.inr ⟨k, children⟩ : ShellTree 1) at hv
      exact nomatch hv
    · rfl
  right_inv := by
    rintro ⟨(u | u) | v, hv⟩
    · exact nomatch hv
    · exact nomatch hv
    · rfl

private theorem shellTwo_branchTerm_eq (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (hw₀ : w 0 = bareCoordinate a) (hz₀ : z 0 = 0) :
    let R := printedPreparedShellOneSeed D a (z 1)
    let U := R.insert (preparedParentPrintedQuarticKernel D 1 (w 1))
    let O := U.contract ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory ![(bareCoordinate a, 0), (w 1, z 1)]))
    ∀ v : PrintedFastIx U.Ix,
      (printedPreparedReceivingRoots D a w z 1).term (.inr v) =
        printedPreparedReceivingRepresentative D 2 ((O.term (.inr v)).normalize (1 + (z 2 : ℂ))) := by
  intro R U O v
  have hhist : (fun i : Fin 2 => (w i.val, z i.val)) = ![(bareCoordinate a, 0), (w 1, z 1)] := by
    funext i
    fin_cases i <;> simp [hw₀, hz₀]
  apply congrArg (fun K : JetKernel chartCellFermi =>
    printedPreparedReceivingRepresentative D 2 (K.normalize (1 + (z 2 : ℂ))))
  change ((U.contract ((chartTwoStartUnitCandidate D).pair
    (preparedParentCellFiniteHistory (fun i : Fin 2 => (w i.val, z i.val))))).term (.inr v)) =
      O.term (.inr v)
  dsimp only [O]
  rw [hhist]

private theorem shellTwo_branchTreeFibre_tsum
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (hw₀ : w 0 = bareCoordinate a) (hz₀ : z 0 = 0) {k : ℕ}
    (children : Fin (k + 2) → Unit ⊕ ShellTree 0) :
    let R := printedPreparedShellOneSeed D a (z 1)
    let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w 1))).contract
      ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory ![(bareCoordinate a, 0), (w 1, z 1)]))
    let τ : ShellTree 1 := .inr ⟨k, children⟩
    let P := printedPreparedReceivingRoots D a w z 1
    JetKernel.tsum (fun v : {v : P.Ix // printedPreparedShellTwoTree D a w z v = τ} => P.term v.val) =
      JetKernel.tsum (fun v : {v : O.Ix //
        printedPreparedOutputTree (printedPreparedShellOneTree D a (z 1)) v = .inr τ} =>
          printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z 2 : ℂ)))) := by
  intro R O τ P
  let child := printedPreparedShellOneTree D a (z 1)
  let U := R.insert (preparedParentPrintedQuarticKernel D 1 (w 1))
  let I := {v : P.Ix // printedPreparedShellTwoTree D a w z v = τ}
  let J := {v : O.Ix // printedPreparedOutputTree child v = .inr τ}
  let e : I ≃ J := shellTwoBranchEquiv child children
  let F (v : J) := printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z 2 : ℂ)))
  apply JetKernel.ext_value
  funext n α x
  change (∑' v : I, (P.term v.val).value n α x) = ∑' v : J, (F v).value n α x
  rw [← e.tsum_eq (fun v => (F v).value n α x)]
  apply tsum_congr
  rintro ⟨v | v, hv⟩
  · change Sum.inl (child v) = (.inr ⟨k, children⟩ : ShellTree 1) at hv
    exact nomatch hv
  · exact congrArg (fun T : JetKernel chartCellFermi => T.value n α x)
      (shellTwo_branchTerm_eq D a w z hw₀ hz₀ v)

/-- The prepared-child signed fibre clause at receiver two for a branching
tag, on the actual root family of the addressed recursion. -/
theorem printedPreparedReceivingRoots_two_branchChild_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r → |w 1| < r →
      |z 1| ≤ 1 / 96 → |z 2| ≤ 1 / 96 →
      ∀ {k : ℕ} (children : Fin (k + 2) → Unit ⊕ ShellTree 0) (d : ℕ)
        (q : Probe 2 (2 * (d + 1))),
      let P := printedPreparedReceivingRoots D a w z 1
      let τ : ShellTree 1 := .inr ⟨k, children⟩
      let s : ShellHistory 1 := fun i => (w i.val, z i.val)
      HasSum (fun v : {v : P.Ix // printedPreparedShellTwoTree D a w z v = τ} =>
        (P.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions 1, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord (z 2))) d γ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum_printed D
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hw hz₁ hz₂ k children d q P τ s
  let R := printedPreparedShellOneSeed D a (z 1)
  let child := printedPreparedShellOneTree D a (z 1)
  let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w 1))).contract
    ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory ![(bareCoordinate a, 0), (w 1, z 1)]))
  let I := {v : P.Ix // printedPreparedShellTwoTree D a w z v = τ}
  let J := {v : O.Ix // printedPreparedOutputTree child v = .inr τ}
  let e : I ≃ J := shellTwoBranchEquiv child children
  let F (v : J) :=
    (printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z 2 : ℂ)))).lowForm
      (2 * d) (preparedParentCellProbe D q)
  have hhist : s = ![(bareCoordinate a, 0), (w 1, z 1)] := by
    funext i
    fin_cases i <;> simp [s, hw₀, hz₀]
  have h := H a (w 1) (z 1) (z 2) ha hw hz₁ hz₂ children d q
  change HasSum F _ at h
  rw [hhist]
  refine (e.hasSum_iff.mpr h).congr_fun ?_
  rintro ⟨v | v, hv⟩
  · change Sum.inl (child v) = (.inr ⟨k, children⟩ : ShellTree 1) at hv
    exact nomatch hv
  · exact congrArg (fun K : JetKernel chartCellFermi => K.lowForm (2 * d) (preparedParentCellProbe D q))
      (shellTwo_branchTerm_eq D a w z hw₀ hz₀ v)

/-- When each inherited child is a branching tree from the preceding
positive shell, its actual receiver-two fibre can be replaced by the
sampled child in the next signed colour sum. Fresh children can be
inserted at the same vertex, and the insertion factorial is retained. -/
theorem printedPreparedShellTwo_branch_hasSum_of_branchingChildren (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r → |w 1| < r →
      |z 1| ≤ 1 / 96 → |z 2| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 1),
      (∀ i (τ : ShellTree 0), trees i ≠ .inr (.inl τ)) →
      ∀ (d : ℕ) (q : Probe 3 (2 * (d + 1))),
      let R := printedPreparedReceivingRoots D a w z 1
      let s : ShellHistory 2 := fun i => (w i.val, z i.val)
      let past : ShellHistory 1 := fun i => (w i.val, z i.val)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let U := R.insert (preparedParentPrintedQuarticKernel D 2 (w 2))
      let O := U.contract g
      let L (i : Fin (k + 2)) := printedPreparedSampledChildKernel D a 1 past (w 2) (z 2) (trees i)
      ∀ (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
        (_S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
        (_hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
        (x : ℝ) (_hx : 0 ≤ x) (_hsmall : (c₁ / cΓ) * x ≤ 1),
        (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
        HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellTwoTree D a w z) v =
            .inr (.inr ⟨k, trees⟩)} =>
          (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (∑' t : JetKernelOneStepColorDatum (k + 2),
            ((JetKernel.oneStepColorContraction g (k + 2) t L).smul
              (((k + 2).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)) := by
  obtain ⟨r, hr, hfibre⟩ := printedPreparedShellOne_mixedBranch_prepared_lowEquivalent D
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hw hz₁ hz₂ k trees htrees d q R s past g U O L Q c₁ cΓ S hreserve x hx hsmall hMass
  let child := printedPreparedShellTwoTree D a w z
  let B := preparedParentPrintedQuarticKernel D 2 (w 2)
  let Q₀ : JetKernelTreeNormParameters := {Q with κ := 0}
  let S₀ : JetKernelTreeShellControl g Q₀.κ Q₀.s c₁ cΓ := receivingShellControl_zeroWeight S
  have hMass₀ : (∑' v, (U.term v).normAt Q₀.κ Q₀.ρ Q₀.s) ≤ ENNReal.ofReal x :=
    (ENNReal.tsum_le_tsum fun v =>
      (U.term v).normAt_le_of_spatialWeight_le Q.scale_pos.le S.kappa_nonneg).trans hMass
  have hhist : past = ![(bareCoordinate a, 0), (w 1, z 1)] := by
    funext i
    fin_cases i <;> simp [past, hw₀, hz₀]
  obtain ⟨hZ, hD, _⟩ := mixed_history_guards a (w 1) (z 1) hz₁
  rw [← hhist] at hZ hD
  have hL (i : Fin (k + 2)) : (L i).FiniteAt Q₀.κ Q₀.ρ Q₀.s :=
    printedPreparedSampledChildKernel_finiteAt_zero D a 1 past hZ hD (w 2) (z 2) (trees i) Q.ρ Q.s
  have hguard : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1 := by
    change ‖(z 2 : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz₂.trans_lt (by norm_num)
  refine printedPreparedOutputBranch_hasSum_of_preparedClasses D s hguard R Q₀ S₀
    le_rfl hreserve x hx hsmall child trees L hL d q hMass₀ ?_
  intro i
  change (JetKernel.tsum (fun v : {v : U.Ix // v.map id child = trees i} =>
    U.term v.val)).LowEquivalent (chartCellSamplingRadius D 2) (L i)
  rw [insertFibre_tsum R B child (trees i)]
  dsimp only [L]
  rcases h : trees i with ⟨⟩ | (τ | ⟨m, children⟩)
  · exact printedPreparedFresh_lowEquivalent_sampled D a 1 past hZ hD (w 2) (z 2)
  · exact False.elim (htrees i τ h)
  · change (JetKernel.tsum (fun v : {v : R.Ix // child v = .inr ⟨m, children⟩} =>
      R.term v.val)).LowEquivalent (chartCellSamplingRadius D 2)
        (printedPreparedSampledChildKernel D a 1 past (w 2) (z 2) (.inr (.inr ⟨m, children⟩)))
    rw [shellTwo_branchTreeFibre_tsum D a w z hw₀ hz₀ children, hhist]
    exact hfibre a (w 1) (z 1) (w 2) (z 2) ha hw hz₁ hz₂ children

end TiltedIsing.Impl.Reference.GMT17Printed
