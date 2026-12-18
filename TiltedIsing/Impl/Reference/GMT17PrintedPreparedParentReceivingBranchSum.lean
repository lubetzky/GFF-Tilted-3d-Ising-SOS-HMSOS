-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchFibre
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
import Mathlib.Tactic

/-! # Summation on the actual positive-shell branching tag -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private def branchAddressEquiv {j k : ℕ} {I : Type} (child : I → ShellTree j)
    (trees : Fin (k + 2) → Unit ⊕ ShellTree j) :
    {i : ContractIx (Unit ⊕ I) //
      printedPreparedOutputTree child i = .inr (.inr ⟨k, trees⟩)} ≃
      JetKernelOneStepColorDatum (k + 2) ×
        (∀ i, {v : Unit ⊕ I // v.map id child = trees i}) where
  toFun u := by
    rcases u with ⟨u, hu⟩
    rcases u with (u | u) | ⟨d, u | u⟩ | ⟨l, a, v⟩
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · have he := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hu))
      obtain ⟨h, ht⟩ := he
      subst l
      exact ⟨a, fun i => ⟨v i, congrFun (eq_of_heq ht) i⟩⟩
  invFun u :=
    ⟨.inr (.inr ⟨k, u.1, fun i => (u.2 i).val⟩), by
      change (Sum.inr (Sum.inr ⟨k, fun i => (u.2 i).val.map id child⟩) :
        Unit ⊕ ShellTree (j + 1)) = _
      exact congrArg (fun t : Fin (k + 2) → Unit ⊕ ShellTree j =>
        (Sum.inr (Sum.inr ⟨k, t⟩) : Unit ⊕ ShellTree (j + 1)))
        (funext fun i => (u.2 i).property)⟩
  left_inv := by
    rintro ⟨(u | u) | ⟨d, u | u⟩ | ⟨l, a, v⟩, hu⟩
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · obtain ⟨h, _⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hu))
      subst l
      rfl
  right_inv := by
    intro u
    rfl

/-- At every positive-shell branching tag, sum the actual ordered child
fibres before contracting. The outer sum retains every color datum and its
insertion factorial. The bound supplies a summable majorant for the full
tested fibre from the incoming mass, independently of the tag. -/
theorem printedPreparedOutputBranch_hasSum_of_childMass {j k : ℕ}
    (R : KernelRoots chartCellFermi) (fresh : JetKernel chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hMass : (∑' v, ((R.insert fresh).term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x)
    (child : R.Ix → ShellTree j) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    {L : ℝ} (n : ℕ) (φ : JetLowFamily L (n + 2)) (hφ : φ.SummableFirst) :
    let U := R.insert fresh
    let O := U.contract g
    let C (i : Fin (k + 2)) := JetKernel.tsum (fun v : {v : U.Ix // v.map id child = trees i} =>
      U.term v.val)
    HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} =>
      (O.term v.val).lowForm n φ)
      (∑' a : JetKernelOneStepColorDatum (k + 2),
        ((JetKernel.oneStepColorContraction g (k + 2) a C).smul
          (((k + 2).factorial : ℂ)⁻¹)).lowForm n φ) := by
  intro U O C
  let J (i : Fin (k + 2)) := {v : U.Ix // v.map id child = trees i}
  let A := JetKernelOneStepColorDatum (k + 2)
  let F (v : A × (∀ i, J i)) := ((JetKernel.oneStepColorContraction g (k + 2) v.1
    (fun i => U.term (v.2 i).val)).smul (((k + 2).factorial : ℂ)⁻¹)).lowForm n φ
  let G := jetKernelCanonicalIntegration (fun _ => g)
  let T := jetKernelTreeBranchingTerm G 0 U.term 1
  have hA : G.OneStepEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate Q.ρ 0 1 Q.rho_pos (by norm_num)
  have hpre := jetKernelTreeBranchingTerm_sum_pretrimNorm_le G 0 Q.κ Q.ρ Q.s c₁ cΓ
    jetKernelOneStepSelfConstant 0 1 hA (by simp) (by simpa using hreserve) U.term x hx hMass
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hnorm : (∑' v, (T v).normAt Q.κ Q.ρ (Q.s / 2)) < ⊤ :=
    (ENNReal.tsum_le_tsum fun v =>
      (T v).normAt_half_le_pretrimNorm _ _ _ hκ Q.scale_pos.le).trans_lt
      (hpre.trans_lt ENNReal.ofReal_lt_top)
  have htest := GMT17NativeShell.lowForm_sectorMass_bound T hκ Q.rho_pos
    (half_pos Q.scale_pos) hnorm n φ hφ
  let e : A × (∀ i, J i) → JetKernelTreeBranchingIndex G 0 U.Ix :=
    fun v => ⟨k, v.1, fun i => (v.2 i).val⟩
  have he : Function.Injective e := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    have heq : (a, fun i => (u i).val) = (b, fun i => (v i).val) :=
      (Sigma.mk.inj_iff.mp h).2.eq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    exact Prod.ext h₁ (funext fun i => Subtype.ext (congrFun h₂ i))
  have hF : Summable (fun v => ‖F v‖) := by
    apply (htest.comp_injective he).congr
    intro v
    change ‖((_ : JetKernel chartCellFermi).normalize 1).lowForm n φ‖ = _
    simp only [JetKernel.lowForm, JetKernel.normalize, inv_one, one_pow, one_mul]
    rfl
  have hchild (i : Fin (k + 2)) : (∑' v : J i, (U.term v.val).normAt Q.κ Q.ρ Q.s) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt
      (hMass.trans_lt ENNReal.ofReal_lt_top)
  have hfib (a : A) := branchFibre_hasSum_oneDatum_of_childMass Q S hκ hreserve k a
    (fun i (v : J i) => U.term v.val) hchild n φ hφ
  have htotal := hF.of_norm.hasSum.prod_fiberwise hfib
  let E := branchAddressEquiv child trees
  change HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} =>
    (O.term v.val).lowForm n φ) _
  apply (E.symm.hasSum_iff).mp
  change HasSum F _
  exact htotal.tsum_eq.symm ▸ hF.of_norm.hasSum

end TiltedIsing.Impl.Reference.GMT17Printed
