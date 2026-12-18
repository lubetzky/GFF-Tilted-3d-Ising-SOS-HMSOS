-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

import Mathlib.Tactic

/-! # Restricting the independent coordinates to a visited prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

private def item4PrefixCoordinates
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J)
    (x : Item4EndpointCoordinates p Q J) : Item4EndpointCoordinates p Q K :=
  (x.1, (fun i => x.2.1 (Fin.castLE (Nat.succ_le_succ hK) i)),
    ((x.2.2.1.1, fun i => x.2.2.1.2 (Fin.castLE hK i)), x.2.2.2))

private theorem item4PrefixCoordinates_norm_le
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J)
    (x : Item4EndpointCoordinates p Q J) : ‖item4PrefixCoordinates hK x‖ ≤ ‖x‖ := by
  change max ‖x.1‖ (max ‖fun i : Fin (K + 1) => x.2.1 (Fin.castLE (Nat.succ_le_succ hK) i)‖
    (max (max ‖x.2.2.1.1‖ ‖fun i : Fin K => x.2.2.1.2 (Fin.castLE hK i)‖) ‖x.2.2.2‖))
      ≤ ‖x‖
  refine max_le (norm_fst_le x) (max_le ?_ (max_le (max_le ?_ ?_) ?_))
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (fun i =>
      (norm_le_pi_norm _ _).trans ((norm_fst_le x.2).trans (norm_snd_le x)))
  · exact (norm_fst_le x.2.2.1).trans
      ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (fun i =>
      (norm_le_pi_norm _ _).trans ((norm_snd_le x.2.2.1).trans
        ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))))
  · exact (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))

/-- Restrict the independent covariance and history schedules without
changing the endpoint or the two scalar coordinates. The sup norms make
this a contraction between observation depths on the same input reserve. -/
noncomputable def Item4EndpointCoordinates.prefixCLM
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J) :
    Item4EndpointCoordinates p Q J →L[ℂ] Item4EndpointCoordinates p Q K := by
  let F : Item4EndpointCoordinates p Q J →ₗ[ℂ] Item4EndpointCoordinates p Q K :=
    { toFun := item4PrefixCoordinates hK
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact F.mkContinuous 1 (fun x => (item4PrefixCoordinates_norm_le hK x).trans_eq (one_mul _).symm)

/-- The restriction sends each activity-scaled ball into the same ball
at the shorter prefix. -/
theorem Item4EndpointCoordinates.prefixCLM_mem_ball
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J)
    {x : Item4EndpointCoordinates p Q J} {r : ℝ} (hx : x ∈ ball 0 r) :
    prefixCLM hK x ∈ ball 0 r :=
  mem_ball_zero_iff.mpr ((item4PrefixCoordinates_norm_le hK x).trans_lt (mem_ball_zero_iff.mp hx))

/-- The old-unit covariance amplitudes agree at every retained shell. -/
theorem Item4EndpointCoordinates.prefixCLM_covariance
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J)
    (x : Item4EndpointCoordinates p Q J) (ε : ℝ) (η : ℕ → ℝ) (zRef : ℂ)
    (k : ℕ) (hk : k ≤ K) :
    ((prefixCLM hK x).pencil ε η zRef).1.covariance k =
      (x.pencil ε η zRef).1.covariance k := by
  simp only [Item4EndpointCoordinates.pencil, PrimitivePencilCoordinates.covariance,
    dite_eq_left (Nat.lt_succ_of_le hk), dite_eq_left (Nat.lt_succ_of_le (hk.trans hK))]
  rfl

/-- The local and incoming-ratio variations agree at each visited shell. -/
theorem Item4EndpointCoordinates.prefixCLM_history
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {K J : ℕ} (hK : K ≤ J)
    (x : Item4EndpointCoordinates p Q J) (ε : ℝ) (η : ℕ → ℝ) (zRef : ℂ)
    (k : ℕ) (hk : k ≤ K) :
    ((prefixCLM hK x).pencil ε η zRef).history k = (x.pencil ε η zRef).history k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hkK : k < K := hk
    have hkJ := hkK.trans_le hK
    simp only [Item4Coordinates.history, dite_eq_left hkK, dite_eq_left hkJ]
    rfl

private theorem item4_integration_congr_at {p : Fin 2 → ℝ × ℝ}
    (g g' : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (h : g j = g' j) (V : JetKernel p) :
    (jetKernelCanonicalIntegration g).integration j V =
      (jetKernelCanonicalIntegration g').integration j V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, h]

/-- The production action through a shell is determined by the prescribed
history and prepared covariance through that shell. -/
theorem KernelChart.item4PairedAction_congr_prefix (D : KernelChart) (V : JetKernel D.p)
    (u u' : ℕ → JetFlowLocalVector × ℂ) (g g' : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ)
    (hu : ∀ k ≤ j, u k = u' k) (hg : ∀ k ≤ j, g k = g' k) :
    D.item4PairedAction V u g j = D.item4PairedAction V u' g' j := by
  induction j with
  | zero =>
    have hH : (fun i : Fin 1 => u i.val) = fun i => u' i.val := by
      funext i
      exact hu i.val (Nat.le_of_lt_succ i.isLt)
    simp only [KernelChart.item4PairedAction, hH]
    exact item4_integration_congr_at g g' 0 (hg 0 le_rfl) _
  | succ j ih =>
    have hH : (fun i : Fin (j + 2) => u i.val) = fun i => u' i.val := by
      funext i
      exact hu i.val (Nat.le_of_lt_succ i.isLt)
    have hPrev := ih (fun k hk => hu k (hk.trans (Nat.le_succ j)))
      (fun k hk => hg k (hk.trans (Nat.le_succ j)))
    simp only [KernelChart.item4PairedAction, hH, hPrev]
    exact item4_integration_congr_at g g' (j + 1) (hg (j + 1) le_rfl) _

/-- On a longer coordinate domain, evaluating at a visited shell gives
the production action of the restricted pencil through that shell.
This connects the depth induction to the same endpoint direction. -/
theorem Item4Pencil.action_prefixCLM_eq
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {K J : ℕ}
    (P : Item4Pencil D) (hK : K ≤ J) (x : Item4EndpointCoordinates D.p Q J) :
    let y := Item4EndpointCoordinates.prefixCLM hK x
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    P.action y = D.item4PairedAction (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g K := by
  intro y a u g
  let a' := y.pencil P.activity P.relativeActivity P.ratio
  let u' := P.history + a'.history
  let g' := D.item4Pair P.history u' P.covarianceDirection a'.1.covariance
  have hy : y.endpoint = x.endpoint := rfl
  change D.item4PairedAction (P.V.add ((y.endpoint.smul (P.activity : ℂ)).smul 1)) u' g' K = _
  rw [JetKernel.oneStep_smul_one, hy]
  have hCov k (hk : k ≤ K) : a'.1.covariance k = a.1.covariance k :=
    Item4EndpointCoordinates.prefixCLM_covariance hK x P.activity P.relativeActivity P.ratio k hk
  have hHist k (hk : k ≤ K) : u' k = u k :=
    congrArg (P.history k + ·) (Item4EndpointCoordinates.prefixCLM_history hK x
      P.activity P.relativeActivity P.ratio k hk)
  apply D.item4PairedAction_congr_prefix _ u' u g' g K hHist
  intro k hk
  cases k with
  | zero => simp only [g', g, KernelChart.item4Pair, hCov 0 hk]
  | succ k => simp only [g', g, KernelChart.item4Pair, hCov (k + 1) hk, hHist (k + 1) hk]

end TiltedIsing.Impl.RG.Packet3
