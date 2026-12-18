-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex
import Mathlib.Tactic

/-! # Splitting the canonical shell series into its three bulk contributions -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

/-- The canonical shell datum with its arity factorial and field normalization. -/
@[expose] noncomputable def witnessGridShellDatum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : JetKernel p)
    (ζ : ℂ) (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) : JetKernel p :=
  ((JetKernel.oneStepColorContraction g (r + 1) d (fun _ => V)).smul
    (((r + 1).factorial : ℂ)⁻¹)).normalize ζ

/-- The unary arity factorial is one. -/
theorem witnessGridShellDatum_unary
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : JetKernel p)
    (ζ : ℂ) (d : JetKernelOneStepColorDatum 1) :
    witnessGridShellDatum g V ζ 0 d =
      (JetKernel.oneStepColorContraction g 1 d (fun _ => V)).normalize ζ := by
  unfold witnessGridShellDatum
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one]

private theorem unary_split
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel] (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ : ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : (∑' d, (witnessGridShellDatum g V ζ 0 d).normAt κ ρ s) < ⊤) :
    JetKernel.tsum (witnessGridShellDatum g V ζ 0) =
      (JetKernel.tsum (fun d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} =>
        witnessGridShellDatum g V ζ 0 d.val)).add
        (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V).normalize ζ) := by
  classical
  rw [JetKernelIntegration.selfPart, JetKernel.normalize_tsum]
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let B := witnessGridShellDatum g V ζ 0
    have hin := JetKernel.coefficient_summable_of_sum_normAt_lt_top B κ ρ s hρ hs hB k a x
    change (∑' d, (B d).value (k + 2) a x) =
      (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs}, (B d.val).value (k + 2) a x) +
      ∑' z : JetKernelOneStepCanonicalSelfIndex,
        ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).value (k + 2) a x
    rw [← witnessGridCanonicalSelfEquiv.symm.tsum_eq (fun z : JetKernelOneStepCanonicalSelfIndex =>
      ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).value (k + 2) a x)]
    rw [← (hin.tsum_subtype_add_tsum_subtype_compl {d | 0 < d.pairs}), add_comm]
    congr 1
    apply tsum_congr
    intro d
    have hz : (witnessGridCanonicalSelfEquiv.symm d).datum = d.val := by
      rw [← witnessGridCanonicalSelfEquiv_apply, Equiv.apply_symm_apply]
    change _ = ((JetKernel.oneStepColorContraction g 1
      (witnessGridCanonicalSelfEquiv.symm d).datum (fun _ => V)).normalize ζ).value (k + 2) a x
    dsimp only [B]
    rw [hz, witnessGridShellDatum_unary]
  · rw [JetKernel.support _ n a (fun h => hn h.1), JetKernel.support _ n a (fun h => hn h.1)]

private theorem branching_eq
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    (g : JetKernelOneStepPairingData p) (V : JetKernel p) (ζ : ℂ) :
    JetKernel.tsum (fun r => JetKernel.tsum (witnessGridShellDatum g V ζ (r + 1))) =
      (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V).normalize ζ) := by
  rw [JetKernelIntegration.branchingPart, JetKernel.normalize_tsum]
  apply congrArg JetKernel.tsum
  funext r
  rw [JetKernel.normalize_tsum]
  rfl

/-- Split the normalized canonical series by arity and then by the presence
of contractions in the unary summand. The resulting self and branching
parts are those of the actual bulk integration. -/
theorem witnessGridCanonicalSeries_split
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    (g : JetKernelOneStepPairingData p) (V : JetKernel p) (ζ : ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : (∑' r, ∑' d, (witnessGridShellDatum g V ζ r d).normAt κ ρ s) < ⊤) :
    JetKernel.tsum (fun r => JetKernel.tsum (witnessGridShellDatum g V ζ r)) =
      ((JetKernel.tsum (fun d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} =>
        witnessGridShellDatum g V ζ 0 d.val)).add
        (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V).normalize ζ)).add
        (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V).normalize ζ) := by
  let K r := JetKernel.tsum (witnessGridShellDatum g V ζ r)
  have hnorm : (∑' r, (K r).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun _ => JetKernel.tsum_normAt_le _ κ ρ s)).trans_lt hB
  rw [← branching_eq, ← unary_split g V ζ κ ρ s hρ hs ((ENNReal.le_tsum 0).trans_lt hB)]
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hout := JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ s hρ hs hnorm k a x
    exact tsum_eq_zero_add' (hout.comp_injective Nat.succ_injective)
  · rw [JetKernel.support _ n a (fun h => hn h.1), JetKernel.support _ n a (fun h => hn h.1)]

end TiltedIsing.Impl.Transfer
