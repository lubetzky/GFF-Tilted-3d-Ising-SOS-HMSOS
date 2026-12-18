-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedDatum
import Mathlib.Tactic

/-! # Complete-degree bound over marked branching colors -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- At fixed complete and retained degree vectors, the signed raw
branching data have finite retained jet masses. Summing their absolute
masses pays only the multiplicity of retained occurrence sets, since
the color masks partition the input mass at each selection
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBranchingAnchoredColorSum_le_of_completeDegreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d i + 2))
    (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) :
    let F i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (U i)
    (∀ i, Summable (F i)) →
    let Sel := JetKernelOneStepSelections (fun i => d i + 2) e
    let datum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    let B (S : Sel) (c : JetKernelOneStepColorFiber d e S)
        (u : (Fin (datum S c).external → JetLeg) × (Fin (datum S c).external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖sourceRGRawColorContraction g (r + 1) (datum S c) U
          (datum S c).external u.1 u.2‖) / ((datum S c).external.factorial : ℝ)
    let q := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
    (∀ S c, Summable (B S c)) ∧
      (∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, ∑' u, B S c u) ≤
        (∏ i, ((d i + 2).choose (e i) : ℝ)) *
          ((1 / ∏ i, ((d i + 2).factorial : ℝ)) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
              ((cΓ * s) ^ (q - r) * (c₁ * s) ^ r))) * ∏ i, ∑' y, F i y := by
  intro F hF Sel datum B q
  let N (S : Sel) (c : JetKernelOneStepColorFiber d e S) i :=
    ∑' z, if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1) then F i z else 0
  let L : ℝ := (1 / ∏ i, ((d i + 2).factorial : ℝ)) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ((cΓ * s) ^ (q - r) * (c₁ * s) ^ r))
  have hs := G.scale_pos
  have hc₁ := G.line_pos
  have hcΓ := G.gram_pos
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hN (S : Sel) (c : JetKernelOneStepColorFiber d e S) i : 0 ≤ N S c i := by
    apply tsum_nonneg
    intro z
    dsimp only [F, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hdatum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
      Summable (B S c) ∧ (∑' u, B S c u) ≤ L * ∏ i, N S c i := by
    let z := datum S c
    have hinputs := (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot κ s 0
      U hU hF).1 c
    have h := z.sourceAnchoredJetMass_le_of_inputs G root
      (fun i => Fin.cast (z.length i).symm (pivot i)) U (N S c) (hN S c) hinputs
    have ht : (∑ i, (d i + 2)) = z.pairs + z.pairs + z.external := z.total_degree
    have hn : z.external = ∑ i, e i := z.external_eq
    have hq : z.pairs = q := by dsimp only [q]; omega
    change Summable (B S c) ∧ _ at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    have hd : z.degree = d := rfl
    have he : z.retained = e := rfl
    dsimp only [L]
    simp_rw [z.length]
    rw [hd, he, hq]
    ring
  refine ⟨fun S c => (hdatum S c).1, ?_⟩
  change _ ≤ (∏ i, ((d i + 2).choose (e i) : ℝ)) * L * _
  calc
    _ ≤ ∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, L * ∏ i, N S c i :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun c _ => (hdatum S c).2
    _ ≤ ∑ _ : Sel, L * ∏ i, ∑' y, F i y := by
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot κ s 0 U hU hF).2 hL
    _ = _ := by
      simp only [Sel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card]
      push_cast
      ring

end TiltedIsing.Impl.RG
