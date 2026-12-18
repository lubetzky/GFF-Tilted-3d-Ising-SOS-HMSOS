-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquette
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
import Mathlib.Tactic

/-! # Summation on an inherited unary address -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem inheritedUnary_normalize_one (K : JetKernel chartCellFermi) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.normalize, inv_one, one_pow, one_mul]

private theorem inheritedUnary_fastMass
    (g : JetKernelOneStepPairingData chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    {I : Type} (K : I → JetKernel chartCellFermi)
    (hK : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤) :
    (∑' v : JetKernelOneStepCanonicalSelfIndex × I,
      (JetKernel.oneStepCanonicalSelf g v.1 (K v.2)).normAt Q.κ Q.ρ (Q.s / 2)) < ⊤ := by
  let G := jetKernelCanonicalIntegration (fun _ => g)
  have hA : G.OneStepEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate Q.ρ 0 1 Q.rho_pos (by norm_num)
  have hpre := jetKernelTree_self_sum_of_oneStepNormEstimate Q.κ Q.ρ Q.s c₁ cΓ
    jetKernelOneStepSelfConstant 0 1 (G.branchingDatum 0) (G.selfDatum 0)
    (G.branching 0) (G.self 0) hA (by simp) (by simpa using hreserve) K
  change (∑' d : JetKernelOneStepCanonicalSelfIndex, ∑' i : I,
    ((JetKernel.oneStepCanonicalSelf g d (K i)).normalize 1).pretrimNorm Q.κ Q.ρ Q.s) ≤ _ at hpre
  simp only [inheritedUnary_normalize_one] at hpre
  rw [ENNReal.tsum_prod']
  apply lt_of_le_of_lt _ (hpre.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK))
  exact ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum fun i =>
    (JetKernel.oneStepCanonicalSelf g d (K i)).normAt_half_le_pretrimNorm Q.κ Q.ρ Q.s hκ Q.scale_pos.le

/-- Before taking the prepared output at the next receiver, the signed
unary fibre is the carry of its assembled child plus the self contraction
of that same child. The absolute majorant includes the joint sum of all
fast data and all child addresses. -/
theorem printedPreparedOutputUnary_hasSum_of_childMass {j : ℕ}
    (R : KernelRoots chartCellFermi) (fresh : JetKernel chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (child : R.Ix → ShellTree j) (τ : ShellTree j)
    (hMass : (∑' i : {i : R.Ix // child i = τ},
      (R.term i.val).normAt Q.κ Q.ρ Q.s) < ⊤)
    {L : ℝ} (n : ℕ) (φ : JetLowFamily L (n + 2)) (hφ : φ.SummableFirst) :
    let O := (R.insert fresh).contract g
    let C := JetKernel.tsum (fun i : {i : R.Ix // child i = τ} => R.term i.val)
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)} =>
      (O.term i.val).lowForm n φ)
      (C.lowForm n φ + ∑' d : JetKernelOneStepCanonicalSelfIndex,
        (JetKernel.oneStepCanonicalSelf g d C).lowForm n φ) := by
  intro O C
  let I := {i : R.Ix // child i = τ}
  let A := JetKernelOneStepCanonicalSelfIndex
  let K (i : I) := R.term i.val
  let T (v : A × I) := JetKernel.oneStepCanonicalSelf g v.1 (K v.2)
  let t := Q.s / 2
  have ht : 0 < t := half_pos Q.scale_pos
  have hT : (∑' v, (T v).normAt Q.κ Q.ρ t) < ⊤ :=
    inheritedUnary_fastMass g Q S hκ hreserve K hMass
  have hTrow (d : A) : (∑' i, (T (d, i)).normAt Q.κ Q.ρ t) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => (Prod.mk.inj h).2) _).trans_lt hT
  have hfastRow (d : A) : HasSum (fun i : I => (T (d, i)).lowForm n φ)
      ((JetKernel.oneStepCanonicalSelf g d C).lowForm n φ) := by
    have h := (GMT17NativeShell.lowForm_sectorMass_bound (fun i => T (d, i))
      hκ Q.rho_pos ht (hTrow d) n φ hφ).of_norm.hasSum
    rw [← JetKernel.lowForm_tsum_of_norms _ hκ Q.rho_pos ht (hTrow d) n φ hφ] at h
    rw [show JetKernel.tsum (fun i => T (d, i)) = JetKernel.oneStepCanonicalSelf g d C from
      (S.self_tsum Q.ρ Q.rho_pos d K hMass).symm] at h
    exact h
  have hcarry := (GMT17NativeShell.lowForm_sectorMass_bound K hκ Q.rho_pos Q.scale_pos
    hMass n φ hφ).of_norm.hasSum
  rw [← JetKernel.lowForm_tsum_of_norms K hκ Q.rho_pos Q.scale_pos hMass n φ hφ] at hcarry
  have hfast := (GMT17NativeShell.lowForm_sectorMass_bound T hκ Q.rho_pos ht hT n φ hφ).of_norm.hasSum
  have hgroup := hfast.prod_fiberwise hfastRow
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)}) :=
    (O.term i.val).lowForm n φ
  exact (E.hasSum_iff (f := F)).mp (HasSum.sum (f := F ∘ E) hcarry (hgroup.tsum_eq ▸ hfast))

end TiltedIsing.Impl.Reference.GMT17Printed
