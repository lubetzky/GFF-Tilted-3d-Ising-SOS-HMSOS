-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksChartPencilDerivative

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelEndpointSeed
import Mathlib.Tactic

/-! # The actual endpoint pays the first covariance pencil input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- With the prescribed zero normalization increment at shell zero,
the prepared input is exactly the endpoint on either chart. -/
theorem KernelChart.first_input_eq_endpoint (D : KernelChart)
    (H : Hist 0) (hZ : KernelChart.z H = 0) (V : JetKernel D.p) :
    D.input H V = V := by
  have hkin : D.kin 0 0 = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    cases h : D.loc
    all_goals
      simp [KernelChart.kin, KernelChart.embed, h, JetKernel.localize, JetKernel.add,
        JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul,
        JetKernel.zero]
  apply JetKernel.ext_value
  funext n a x
  simp only [KernelChart.input, hZ, hkin, ite_true, JetKernel.normalize, JetKernel.add,
    JetKernel.smul, JetKernel.zero, mul_zero, add_zero, inv_one, one_pow, one_mul]

/-- The physical full-jet endpoint estimate supplies the prepared norm
for the first production covariance pencil, independently of the
localization chart. -/
theorem KernelChart.firstInput_norm_le_of_endpoint (D : KernelChart)
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b)
    (ε : ConditionalRGDegreeParameter) (hε : b ≤ ε.val⁻¹)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p) (δ : ℝ)
    (hW : conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ)
    (H : Hist 0) (hZ : KernelChart.z H = 0) :
    (D.input H (hp ▸ W.toJetKernel)).normAt κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
  rw [D.first_input_eq_endpoint H hZ]
  have hs : infraredScale D.shell 0 = D.shell.dStar.val := by simp [infraredScale]
  rw [hs]
  have he {p p' : Fin 2 → ℝ × ℝ} (h : p = p') (K : JetKernel p) :
      (h ▸ K : JetKernel p').normAt κ.val b D.shell.dStar.val =
        K.normAt κ.val b D.shell.dStar.val := by
    cases h
    rfl
  rw [he hp]
  apply le_trans _ ((W.initialMomentNorm_le_endpointNorm ε D.shell.dStar κ b (by linarith) hε).trans hW)
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply (W.toJetKernel.degreeNorm_le_initialMomentMass κ.val D.shell.dStar.val
    D.shell.dStar.property.le n).trans
  apply mul_le_mul_left
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (show n + 1 ≤ n + 2 by omega)

end TiltedIsing.Impl.RG.Packet3
