-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedPrefixEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath
import Mathlib.Tactic

/-! # Lifting the addressed marked envelopes to operators -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- A fixed marked suffix factors out a scalar from its distinguished seed.
The fixed trims and the selected ordered replacement both preserve this scalar. -/
theorem KernelChart.item4Propagate_smul (D : KernelChart) {I : Type}
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (k : ℕ) (K : I → JetKernel D.p) (c : ℂ)
    (n : ℕ) (i : Item4SuffixIx k I n) :
    D.item4Propagate V u g k (fun j => (K j).smul c) n i =
      (D.item4Propagate V u g k K n i).smul c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let L := k + n + 1
    let H : Hist L := fun j => u j.val
    let R := (D.item4AddressedOut V u g (k + n)).map (D.rem L)
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let A (j : Item4SuffixIx k I n) := D.item4Propagate V u g k K n j
    let B (j : Item4SuffixIx k I n) := D.item4Propagate V u g k (fun j => (K j).smul c) n j
    let ζ := 1 + KernelChart.z H
    let N := jetPropagatorMarkNormalizeLinear D.p ζ
    have h (j : Item4SuffixIx k I n) :
        (D.rem L (B j)).normalize ζ = ((D.rem L (A j)).normalize ζ).smul c := by
      change N (D.rem L (B j)) = c • N (D.rem L (A j))
      rw [show B j = (A j).smul c from ih j, D.rem_smul]
      exact N.map_smul c _
    change U.endpointMarkedContract (g L) (fun j => (D.rem L (B j)).normalize ζ) i =
      (U.endpointMarkedContract (g L) (fun j => (D.rem L (A j)).normalize ζ) i).smul c
    simp only [h]
    exact U.item4_endpointMarkedContract_smul (g L) (fun j => (D.rem L (A j)).normalize ζ) c i

private theorem item4_normAt_half_degree_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    K.normAt κ (b / 2) s ≤ K.normAt κ b s := by
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  have h : b / 2 ≤ b := by linarith
  gcongr

/-- Unit-direction bounds at the working degree weight imply the
finite-norm hypotheses of the addressed linearity induction. After field
normalization, additivity can be checked at half the degree weight. -/
theorem KernelChart.item4Propagate_linear_of_unitEnvelope
    (D : KernelChart) {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (k N : ℕ) (K : I → E →ₗ[ℂ] JetKernel D.p)
    (κ b c₁ cΓ : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hValid : ∀ n ≤ N, @JetSamplingKernel.Valid D.sampler D.shell (k + n + 1))
    (hShell : ∀ n < N, Nonempty (JetKernelTreeShellControl (g (k + n + 1)) κ
      (infraredScale D.shell (k + n + 1)) c₁ cΓ)) :
    let R (n : ℕ) := (D.item4AddressedOut V u g (k + n)).map (D.rem (k + n + 1))
    let H (n : ℕ) : Hist (k + n + 1) := fun j => u j.val
    let U (n : ℕ) := D.rootInput (H n) ((R n).insert (D.oldLocal (H n)))
    let F (n : ℕ) (v : E) := D.item4Propagate V u g k (fun i => K i v) n
    (∀ n < N, ∀ i, ((U n).term i).FiniteAt κ (b / 2) (infraredScale D.shell (k + n + 1))) →
    (∀ n < N, ‖(1 + KernelChart.z (H n))⁻¹‖ ≤ 2) →
    (∀ n ≤ N, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
      let s := infraredScale D.shell (k + n + 1)
      (F n v i).FiniteAt κ b s ∧ (D.rem (k + n + 1) (F n v i)).FiniteAt κ b s) →
    ∀ i : Item4SuffixIx k I N,
      ∃ L T : E →ₗ[ℂ] JetKernel D.p,
        ∀ v, L v = F N v i ∧ T v = D.rem (k + N + 1) (F N v i) := by
  intro R H U F hOrd hDiv hUnit i
  have hb₂ : 0 < b / 2 := by positivity
  have hAll (n : ℕ) (hn : n ≤ N) (v : E) (j : Item4SuffixIx k I n) :
      let s := infraredScale D.shell (k + n + 1)
      (F n v j).FiniteAt κ b s ∧ (D.rem (k + n + 1) (F n v j)).FiniteAt κ b s := by
    let m := max 1 ‖v‖
    have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
    let c : ℂ := (m : ℝ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    let w := c⁻¹ • v
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w, c]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le,
        inv_mul_eq_div]
      exact (div_le_one hm).mpr (le_max_right _ _)
    have hv : c • w = v := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hScale : F n v j = (F n w j).smul c := by
      rw [← hv]
      change D.item4Propagate V u g k (fun a => K a (c • w)) n j = _
      simp only [map_smul]
      exact D.item4Propagate_smul V u g k (fun a => K a w) c n j
    rw [hScale, D.rem_smul]
    exact ⟨JetKernel.FiniteAt.smul (hUnit n hn w hw j).1 c,
      JetKernel.FiniteAt.smul (hUnit n hn w hw j).2 c⟩
  have hRaw (n : ℕ) (hn : n < N) (v : E) (j : Item4SuffixIx k I n) :
      (F n v j).FiniteAt κ (b / 2) (infraredScale D.shell (k + n + 1)) :=
    (item4_normAt_half_degree_le _ _ _ _ hb.le (div_pos D.shell.dStar.property (by positivity)).le).trans_lt
      (hAll n hn.le v j).1
  have hTrim (n : ℕ) (hn : n < N) (v : E) (j : Item4SuffixIx k I n) :
      ((D.rem (k + n + 1) (F n v j)).normalize (1 + KernelChart.z (H n))).FiniteAt
        κ (b / 2) (infraredScale D.shell (k + n + 1)) := by
    have hs : 0 ≤ infraredScale D.shell (k + n + 1) :=
      (div_pos D.shell.dStar.property (by positivity)).le
    have h := normalize_normAt_le_of_degree_reserve (κ := κ) (D.rem (k + n + 1) (F n v j))
      (1 + KernelChart.z (H n)) hb₂.le hs (by norm_num) (hDiv n hn)
    rw [show b / 2 * 2 = b by ring] at h
    exact h.trans_lt (hAll n hn.le v j).2
  obtain ⟨L, hL⟩ := D.item4Propagate_linear_of_finiteAt V u g k N K κ (b / 2) c₁ cΓ
    hκ hb₂ (fun n hn => hValid n hn.le) hShell hOrd hRaw hTrim i
  refine ⟨L, ?_, ?_⟩
  · refine
      { toFun := fun v => D.rem (k + N + 1) (L v)
        map_add' := fun v w => ?_
        map_smul' := fun c v => ?_ }
    · rw [map_add]
      exact D.item4_rem_add_of_finiteAt
        ((hL v).symm ▸ (hAll N le_rfl v i).1) ((hL w).symm ▸ (hAll N le_rfl w i).1)
        hκ hb (k + N + 1) rfl (hValid N le_rfl)
    · rw [map_smul]
      exact D.rem_smul _ _ _
  · exact fun v => ⟨hL v, congrArg (D.rem (k + N + 1)) (hL v)⟩

end TiltedIsing.Impl.RG.Packet3
