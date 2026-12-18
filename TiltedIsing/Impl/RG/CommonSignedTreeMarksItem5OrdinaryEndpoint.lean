-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint

import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Empty allocated subwords at the initial endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- An ordinary endpoint coefficient in the cover norm from the
manuscript's endpoint hypothesis (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The first field is translated to the origin, preserving the joint
cover and the norm of the signed coefficient. -/
theorem item5_ordinaryEndpointCoefficient_le_of_joinedMass {p} (K : JetKernel p)
    {κ b s A : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hA : 0 ≤ A)
    (hK : wickJoinedNormAt K κ b s ≤ ENNReal.ofReal A)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    ‖K.value (n + 2) a x‖ * (b ^ (n + 2) / (n + 2).factorial) *
      s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) ≤ A := by
  let y : RGAnchoredPositionTuple (n + 1) := ⟨fun i => x i + -x 0, add_neg_cancel _⟩
  let w (c : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :=
    ENNReal.ofReal (s ^ jetWordOrder c * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
      ‖K.value (n + 2) c z.val‖ₑ
  let f (k : ℕ) := ENNReal.ofReal (b ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (k + 2) : ENNReal)⁻¹ *
    (∑' c : Fin (k + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (k + 1),
      ENNReal.ofReal (s ^ jetWordOrder c * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
        ‖K.value (k + 2) c z.val‖ₑ)
  let bₙ := ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹
  have h : bₙ * w a y ≤ ENNReal.ofReal A := by
    apply le_trans ?_ hK
    change _ ≤ ∑' k, f k
    apply le_trans ?_ (ENNReal.le_tsum (f := f) n)
    exact mul_le_mul' le_rfl
      ((ENNReal.le_tsum (f := w a) y).trans (ENNReal.le_tsum (f := fun c => ∑' z, w c z) a))
  have hspace : wickSpatialLength (wickSpatialSites s y.val) =
      wickSpatialLength (wickSpatialSites s x) :=
    wickSpatialLength_sites_translate s x (-x 0)
  have hnorm : ‖K.value (n + 2) a y.val‖ = ‖K.value (n + 2) a x‖ :=
    K.norm_translate _ a x (-x 0)
  have hfac : (Nat.factorial (n + 2) : ENNReal)⁻¹ =
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos (n + 2)),
      ENNReal.ofReal_natCast]
  apply (ENNReal.ofReal_le_ofReal_iff hA).mp
  convert h using 1
  simp only [bₙ, w, hfac, hspace, ← ofReal_norm, hnorm, Nat.cast_add, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤
      b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) * ((n + 2).factorial : ℝ)⁻¹)]
  congr 1
  ring

/-- The actual empty-word input on the initial shell is the ordinary
endpoint on either chart, also on the simultaneous cutoff. -/
theorem Item5PrimitivePrefix.jointFiniteInput_zero_nil {D : KernelChart}
    (B : Item5PrimitivePrefix D) (F : Item5JointWindow) (hz : (B.history 0).2 = 0) :
    B.jointFiniteInput F 0 [] = B.ordinary.value := by
  let H : Hist 0 := fun i => B.history i.val
  have hH : KernelChart.z H = 0 := hz
  exact congrArg JetKernel.value (D.first_input_eq_endpoint H hH B.ordinary)

/-- The inherited initial mark on an empty allocation uses the
joined norm of the literal ordinary endpoint difference. -/
theorem Item5PrimitivePrefix.jointFiniteInput_zero_ordinaryMark_le_of_joinedMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hx : (X.history 0).2 = 0) {κ b A : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A)
    (h : wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κ b
      (infraredScale D.shell 0) ≤ ENNReal.ofReal A)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let s := infraredScale D.shell 0
    ‖(X.replaceBefore Y 0).jointFiniteInput F 0 [] (n + 2) a x -
      X.jointFiniteInput F 0 [] (n + 2) a x‖ * (b ^ (n + 2) / (n + 2).factorial) *
      s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) ≤ A := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [(X.replaceBefore Y 0).jointFiniteInput_zero_nil F hx, X.jointFiniteInput_zero_nil F hx]
  simpa only [Item5PrimitivePrefix.replaceBefore, JetKernel.add, JetKernel.smul, neg_one_mul,
    sub_eq_add_neg] using item5_ordinaryEndpointCoefficient_le_of_joinedMass _ hb hs hA h n a x

end TiltedIsing.Impl.RG.Packet3
