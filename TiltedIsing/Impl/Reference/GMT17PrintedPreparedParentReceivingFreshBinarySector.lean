-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryDegrees
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import Mathlib.Tactic

/-! # Finite canonical sectors for two fresh positive-shell children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The finite colour and selection sector of a pair of quartics. The
bare plaquette supplies only the arity four in this index type. -/
abbrev PrintedPreparedFreshBinarySector (d : ℕ) :=
  PrintedPreparedBareBranchSector (fun _ : Fin 2 => BareEndpoint.plaquette) d

/-- The two fresh child fibres are singletons. At the actual binary
parent tag, only the finite sector with both complete input degrees
four and the tested external degree survives. The branch factorial is
retained in the sum. -/
theorem printedPreparedOutputTree_freshBinary_hasSum_sector
    (D : InfraredShellData) (j : ℕ) (s : ShellHistory (j + 1))
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let O := (R.insert K).contract g
    let τ : ShellTree (j + 1) := .inr ⟨0, fun _ => .inl ()⟩
    letI := printedPreparedBareBranchSectorFintype (by decide : 0 < 2)
      (fun _ => BareEndpoint.plaquette) d
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr τ} =>
      (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (∑ A : PrintedPreparedFreshBinarySector d,
        ((JetKernel.oneStepColorContraction g 2 A.val (fun _ => K)).smul
          (((2 : ℕ).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)) := by
  classical
  intro K g O τ
  letI := printedPreparedBareBranchSectorFintype (by decide : 0 < 2)
    (fun _ => BareEndpoint.plaquette) d
  let E := branchAddressEquiv child (fun _ : Fin 2 => (Sum.inl () : Unit ⊕ ShellTree j))
  let y (i : Fin 2) : {v : Unit ⊕ R.Ix // v.map id child = .inl ()} := ⟨.inl (), rfl⟩
  let e (A : PrintedPreparedFreshBinarySector d) := (A.val, y)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  let U := R.insert K
  let F (u : JetKernelOneStepColorDatum 2 × (∀ i : Fin 2,
      {v : Unit ⊕ R.Ix // v.map id child = .inl ()})) :=
    ((JetKernel.oneStepColorContraction g 2 u.1 (fun i => U.term (u.2 i).val)).smul
      (((2 : ℕ).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)
  have hy (u : ∀ i, {v : Unit ⊕ R.Ix // v.map id child = .inl ()}) : u = y := by
    funext i
    apply Subtype.ext
    rcases u i with ⟨v | v, hv⟩
    · cases v
      rfl
    · cases hv
  have hz (u : _) (hu : u ∉ Set.range e) : F u = 0 := by
    obtain ⟨A, v⟩ := u
    rw [hy v]
    have hA : ¬ (A.degree = (fun _ => 2) ∧ A.external = 2 * d + 2) := by
      intro hA
      apply hu
      exact ⟨⟨A, hA⟩, Prod.ext rfl (hy v).symm⟩
    let L := JetKernel.oneStepColorContraction g 2 A (fun _ => K)
    change (L.smul _).lowForm (2 * d) (preparedParentCellProbe D q) = 0
    have hvalue (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        L.value (2 * d + 2) α x = 0 := by
      by_cases h : A.external = 2 * d + 2
      · have hdeg : A.degree ≠ fun _ => 2 := fun hd => hA ⟨hd, h⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hdeg
        exact printedPreparedFreshBinary_value_zero_of_wrong_degree D (j + 1)
          (preparedParentCellFiniteHistory s) (fun _ => (s (Fin.last (j + 1))).1)
          A (2 * d + 2) α x (Or.inl ⟨i, hi⟩)
      · unfold L JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
        exact dite_eq_right (Ne.symm h)
    simp only [JetKernel.lowForm, JetKernel.smul, hvalue, mul_zero, zero_mul, tsum_zero,
      Finset.sum_const_zero]
  apply E.symm.hasSum_iff.mp
  change HasSum F _
  exact (he.hasSum_iff hz).mp (hasSum_fintype (F ∘ e))

end TiltedIsing.Impl.Reference.GMT17Printed
