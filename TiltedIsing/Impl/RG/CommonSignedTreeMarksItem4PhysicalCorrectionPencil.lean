-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRebase
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
import Mathlib.Tactic

/-! # The correction pencil at the moved physical endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4Physical_perturb_inverse_error {p : Fin 2 → ℝ × ℝ}
    (g q : JetKernelOneStepPairingData p) (c : ℂ) (hc : c ≠ 0) :
    g.perturb (rescalePairing (g.perturb q (-1)) (-c⁻¹)) c = q := by
  have he : (g.perturb (rescalePairing (g.perturb q (-1)) (-c⁻¹)) c).value = q.value := by
    funext l m
    change g.value l m + c * (-(c⁻¹) * (g.value l m + (-1) * q.value l m)) = q.value l m
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc]
    ring
  generalize g.perturb (rescalePairing (g.perturb q (-1)) (-c⁻¹)) c = p' at he ⊢
  cases p'
  cases q
  cases he
  rfl

private theorem item4Physical_pairedAction_congr (D : KernelChart)
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g g' : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (hg : ∀ k ≤ J, g k = g' k) :
    D.item4PairedAction V u g J = D.item4PairedAction V u g' J := by
  letI sampler := D.sampler
  induction J with
  | zero =>
    exact jetKernelTree_integration_eq_of_shell_eq g' g 0 (hg 0 le_rfl) _
  | succ j ih =>
    simp only [KernelChart.item4PairedAction, ih (fun k hk => hg k (hk.trans (Nat.le_succ j)))]
    exact jetKernelTree_integration_eq_of_shell_eq g' g (j + 1) (hg (j + 1) le_rfl) _

/-- Centre the correction pencil at the actual moved physical pairing.
Turning on the signed correction reaches the affine tangent along the
same prepared history and endpoint. -/
theorem KernelChart.item4Action_eq_at_reverseCorrection (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J)
    (c : ℂ) (hc : c ≠ 0) (hu : ∀ k ≤ J, 1 + ((h + x.history) k).2 ≠ 0) :
    let u := h + x.history
    let V' := V.add (K.smul x.1.1)
    let e k := rescalePairing
      ((D.physicalItem4Pair u k).perturb ((D.physicalItem4Pair h k).perturb (dg k) (x.1.covariance k)) (-1))
      (-c⁻¹)
    let y : Item4Coordinates J := ((0, fun _ => c), 0)
    D.item4Action V' K u e J 0 =
      D.step (j := J) (fun i => u i.val) (D.prescribed V' u J) ∧
    D.item4Action V' K u e J y = D.item4Action V K h dg J x
    := by
  intro u V' e y
  refine ⟨D.item4Action_zero V' K u e J (fun k hk => hu k hk), ?_⟩
  have hy : y.history = 0 := by
    funext k
    cases k with
    | zero => rfl
    | succ k => simp [y, Item4Coordinates.history]
  have hV : V'.add (K.smul y.1.1) = V' := by
    apply JetKernel.ext_value
    funext n a q
    change V'.value n a q + 0 * K.value n a q = V'.value n a q
    simp
  change D.item4PairedAction (V'.add (K.smul y.1.1)) (u + y.history)
    (D.item4Pair u (u + y.history) e y.1.covariance) J =
    D.item4PairedAction V' u (D.item4Pair h u dg x.1.covariance) J
  rw [hV, hy, add_zero]
  apply item4Physical_pairedAction_congr
  intro k hk
  have hycov : y.1.covariance k = c := by
    simp only [y, PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk)]
  cases k with
  | zero =>
    simp only [KernelChart.item4Pair, e, KernelChart.physicalItem4Pair, hycov]
    exact item4Physical_perturb_inverse_error _ _ _ hc
  | succ k =>
    simp only [KernelChart.item4Pair, e, KernelChart.physicalItem4Pair, hycov]
    rw [item4Physical_perturb_inverse_error _ _ _ hc]

end TiltedIsing.Impl.RG.Packet3
