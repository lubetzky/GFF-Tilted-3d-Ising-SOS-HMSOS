-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

import Mathlib.Tactic

/-! # Agreement of the independent item 4 pencil with production -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_perturb_zero {p : Fin 2 → ℝ × ℝ}
    (g dg : JetKernelOneStepPairingData p) : g.perturb dg 0 = g := by
  have hv : (g.perturb dg 0).value = g.value := by
    funext l m
    change g.value l m + 0 * dg.value l m = g.value l m
    simp
  generalize g.perturb dg 0 = q at hv ⊢
  cases g
  cases q
  cases hv
  rfl

/-- The independent pencil has the actual production pairing at its centre. -/
theorem KernelChart.item4Pair_base (D : KernelChart)
    (h : ℕ → JetFlowLocalVector × ℂ) (dg : ℕ → JetKernelOneStepPairingData D.p)
    (k : ℕ) (hr : ∀ j, j ≤ k → 1 + (h j).2 ≠ 0) :
    D.item4Pair h h dg (fun _ => 0) k = D.pair (j := k) (fun i => h i.val) := by
  cases k with
  | zero => exact item4_perturb_zero _ _
  | succ k =>
    rw [KernelChart.item4Pair, item4_perturb_zero]
    exact D.rescale_oldUnitPair (j := k + 1) (fun i => h i.val) (hr _ le_rfl)

private theorem item4_history_zero (J : ℕ) :
    (0 : Item4Coordinates J).history = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    rw [Item4Coordinates.history]
    split <;> rfl

private theorem item4_action_base (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (hr : ∀ j, j ≤ J → 1 + (h j).2 ≠ 0) :
    D.item4PairedAction V h (D.item4Pair h h dg (fun _ => 0)) J =
      D.step (j := J) (fun i => h i.val) (D.prescribed V h J) := by
  induction J with
  | zero =>
    apply JetKernel.ext_value
    change sourceRGRawGaussianStep (D.item4Pair h h dg (fun _ => 0) 0)
      (D.input (j := 0) (fun i => h i.val) V).value = _
    rw [D.item4Pair_base h dg 0 hr, D.step_value]
    rfl
  | succ J ih =>
    have hPrev := ih (fun j hj => hr j (hj.trans (Nat.le_succ J)))
    rw [KernelChart.item4PairedAction, hPrev]
    apply JetKernel.ext_value
    let H : Hist (J + 1) := fun i => h i.val
    change sourceRGRawGaussianStep (D.item4Pair h h dg (fun _ => 0) (J + 1))
      (D.input H (D.next H (D.step (j := J) (fun i => h i.val) (D.prescribed V h J)))).value = _
    rw [D.item4Pair_base h dg (J + 1) hr, D.step_value]
    rfl

/-- The independent pencil has the prescribed production action at its centre. -/
theorem KernelChart.item4Action_zero (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (hr : ∀ j, j ≤ J → 1 + (h j).2 ≠ 0) :
    D.item4Action V K h dg J 0 =
      D.step (j := J) (fun i => h i.val) (D.prescribed V h J) := by
  have hCov : (0 : Item4Coordinates J).1.covariance = fun _ => 0 := by
    funext k
    unfold PrimitivePencilCoordinates.covariance
    split <;> rfl
  have hEnd : V.add (K.smul (0 : ℂ)) = V := by
    apply JetKernel.ext_value
    funext n a x
    change V.value n a x + 0 * K.value n a x = V.value n a x
    simp
  unfold KernelChart.item4Action
  simp only [item4_history_zero, add_zero, hCov]
  change D.item4PairedAction (V.add (K.smul 0)) h
    (D.item4Pair h h dg (fun _ => 0)) J = _
  rw [hEnd]
  exact item4_action_base D V h dg J hr

private theorem item4_joinedReweight_inverse {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) :
    wickJoinedReweight (wickJoinedReweight K (-κ) s) κ s = K := by
  apply JetKernel.ext_value
  funext n a x
  let A := Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
  let B := Real.exp (κ * Real.sqrt (s * jetPositionDiameter x))
  have hA : A ≠ 0 := (Real.exp_pos _).ne'
  have hB : B ≠ 0 := (Real.exp_pos _).ne'
  have hab : A / B * (A⁻¹ / B⁻¹) = 1 := by field_simp
  simp only [wickJoinedReweight, jetPositionWeight, neg_mul, Real.exp_neg, ← mul_assoc,
    ← Complex.ofReal_mul]
  change (↑(A / B * (A⁻¹ / B⁻¹)) : ℂ) * K.value n a x = _
  rw [hab, Complex.ofReal_one, one_mul]

/-- The full endpoint coordinate is isometric to its unweighted kernel with
the joined length in the spatial factor. -/
theorem Item4EndpointCoordinates.endpoint_joinedNorm {p : Fin 2 → ℝ × ℝ}
    {Qin : JetKernelTreeNormParameters} {J : ℕ} (x : Item4EndpointCoordinates p Qin J) :
    wickJoinedNormAt x.endpoint Qin.κ Qin.ρ Qin.s = ENNReal.ofReal ‖x.1‖ := by
  rw [← wickJoinedReweight_normAt _ _ _ _ Qin.scale_pos.le]
  change (wickJoinedReweight (wickJoinedReweight x.1.val (-Qin.κ) Qin.s) Qin.κ Qin.s).normAt
    Qin.κ Qin.ρ Qin.s = _
  rw [item4_joinedReweight_inverse, jetKernelFiniteInputSpace_norm_eq]

/-- The activity-scaled pencil on the full endpoint space starts from
the prescribed production action. -/
theorem KernelChart.item4EndpointAction_zero (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (ε : ℝ) (η : ℕ → ℝ) (zRef : ℂ) (Qin : JetKernelTreeNormParameters)
    (hr : ∀ j, j ≤ J → 1 + (h j).2 ≠ 0) :
    let x : Item4EndpointCoordinates D.p Qin J := 0
    D.item4Action V (x.endpoint.smul (ε : ℂ)) h dg J (x.pencil ε η zRef) =
      D.step (j := J) (fun i => h i.val) (D.prescribed V h J) := by
  intro x
  have hzero : x.endpoint = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a y
    change (wickJoinedReweight (JetKernel.zero D.p) (-Qin.κ) Qin.s).value n a y = 0
    simp only [wickJoinedReweight, JetKernel.zero, mul_zero]
  let v := x.pencil ε η zRef
  have hhist : v.history = 0 := by
    have he : v.2 = (0 : Item4Coordinates J).2 := by
      change (((ε : ℂ) • (0 : ℂ), (ε : ℂ) • (0 : Fin J → JetFlowLocalVector × ℂ)),
        (1 + zRef) * 0) = 0
      simp
    funext k
    cases k with
    | zero =>
      have he' : v.2.1.1 = 0 := congrArg (fun t => t.1.1) he
      rw [Item4Coordinates.history, he']
      rfl
    | succ k =>
      rw [Item4Coordinates.history]
      split_ifs with hk
      · exact congrArg (fun t => t.1.2 ⟨k, hk⟩) he
      · rfl
  have hcov : v.1.covariance = fun _ => 0 := by
    funext k
    rw [PrimitivePencilCoordinates.covariance]
    split_ifs with hk
    · exact zero_div _
    · rfl
  have hV : V.add ((x.endpoint.smul (ε : ℂ)).smul v.1.1) = V := by
    apply JetKernel.ext_value
    funext n a y
    rw [hzero]
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
  change D.item4Action V (x.endpoint.smul (ε : ℂ)) h dg J v = _
  simp only [KernelChart.item4Action, hhist, hcov, add_zero, hV]
  exact item4_action_base D V h dg J hr

end TiltedIsing.Impl.RG.Packet3
