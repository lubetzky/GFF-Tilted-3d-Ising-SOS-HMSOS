-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm

import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # The slope correction in the literal sine trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Only the inserted sine slope contributes a correction to the
ordinary fixed sampled trim. The on-site mass and quartic components
vanish under the literal sampler. The coefficient of the slope
correction is read from the same kernel being trimmed. -/
theorem KernelChart.sineRem_eq_trim_sub_sineSlopes (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (K : JetKernel D.p) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hK : K.FiniteAt κ b (infraredScale D.shell k)) (hvalid : @JetSamplingKernel.Valid D.sampler D.shell k) :
    let t := infraredScale D.shell k
    let u := K.localReadout t
    let P := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
      (sineSlope D.p wa.1 wa.2).smul (u.slope wa.1 wa.2))
    D.rem k K = (@JetKernel.trim D.sampler D.p K D.shell k).add
      ((@JetKernel.trim D.sampler D.p P D.shell k).smul (-1)) := by
  letI sampler : JetSamplingKernel := D.sampler
  intro t u P
  let L := JetKernel.localize D.p t ⟨u.nu, fun _ _ => 0, u.quartic⟩
  have he : D.embed k u = L.add P := by simp [KernelChart.embed, hD, t, L, P]
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hL : L.FiniteAt κ b t := JetKernel.localize_finiteAt _ _ _ _ _
  have hP : P.FiniteAt κ b t := by
    apply (JetKernel.finSum_normAt_le _ κ b t ht.le).trans_lt
    apply ENNReal.sum_lt_top.mpr
    intro wa _
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt _ _ _ _ _ _)
  have hemb : (D.embed k u).FiniteAt κ b t := by
    rw [he]
    exact hL.add hP ht.le
  have hneg : ((D.embed k u).smul (-1)).FiniteAt κ b t := by
    unfold JetKernel.FiniteAt
    rw [JetKernel.smul_normAt, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
    exact hemb
  have hb' := zero_lt_one.trans_le hb
  unfold KernelChart.rem
  rw [hD]
  change (K.add ((D.embed k u).smul (-1))).trim D.shell k =
    (K.trim D.shell k).add ((P.trim D.shell k).smul (-1))
  rw [JetKernel.trim_add_of_finiteAt hK hneg hκ hb' ht D.shell k hvalid,
    JetKernel.trim_smul, he, JetKernel.trim_add_of_finiteAt hL hP hκ hb' ht D.shell k hvalid]
  have hz : L.trim D.shell k = JetKernel.zero D.p := JetKernel.trim_localize _ _ _ _ _
  rw [hz]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.smul, JetKernel.zero]

end TiltedIsing.Impl.RG.Packet3
