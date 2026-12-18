-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSecondShell

import TiltedIsing.Impl.RG.JetKernelCarry
import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-! # Pure carries of the finite irrelevant sine remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- For a finite irrelevant input the signed readout vanishes, and the
actual fixed sine remainder preserves the kernel. -/
theorem KernelChart.sineRem_eq_of_irrelevant_finiteAt (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (K : JetKernel D.p) (hI : K.IsIrrelevant) {κ b s : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) (hK : K.FiniteAt κ b s) :
    D.rem k K = K := by
  let sampler : JetSamplingKernel := D.sampler
  have hread := hI.localReadout_eq_zero hK hκ hb hs (infraredScale D.shell k)
  unfold KernelChart.rem
  rw [hD, hread]
  have hz : K.add ((D.embed k ⟨0, 0, 0⟩).smul (-1)) = K := by
    apply JetKernel.ext_value
    funext n l x
    simp [KernelChart.embed, hD, JetKernel.add, JetKernel.smul, JetKernel.finSum,
      JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
  change (K.add ((D.embed k ⟨0, 0, 0⟩).smul (-1))).trim D.shell k = K
  rw [hz]
  exact hI.trim_eq D.shell k

/-- The actual pure-carry addresses of already irrelevant finite roots
inject into every later output, preserving the initial-tag predicate.
The exact sine readout removes the local part before applying the
one-shell normalized carry estimate. -/
theorem KernelChart.sineRootOut_carryGap_of_small (D : KernelChart) (hD : D.loc = .sine)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j d : ℕ) (κ b : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hz : ∀ k < d, ‖(h (j + k + 1)).2‖ ≤ 1 / 96) :
    ∃ e : (D.rootOut V h j).Ix ↪ (D.rootOut V h (j + d)).Ix, ∀ i,
      (D.rootOut V h (j + d)).initialR (e i) = (D.rootOut V h j).initialR i ∧
      let K := (D.rootOut V h j).term i
      let L := (D.rootOut V h (j + d)).term (e i)
      K.IsIrrelevant → K.FiniteAt κ b (infraredScale D.shell (j + 1)) →
        L.IsIrrelevant ∧ L.normAt κ b (infraredScale D.shell (j + d + 1)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ d *
            K.normAt κ b (infraredScale D.shell (j + 1)) := by
  induction d with
  | zero =>
    exact ⟨Function.Embedding.refl _, fun _ => ⟨rfl, fun hi _ => ⟨hi, by simp⟩⟩⟩
  | succ d ih =>
    obtain ⟨e, he⟩ := ih (fun k hk => hz k (hk.trans (Nat.lt_succ_self d)))
    let H : Hist (j + d + 1) := fun i => h i.val
    obtain ⟨f, hf⟩ := D.successorCarry_address H (D.rootOut V h (j + d))
    refine ⟨e.trans f, fun i => ⟨(hf (e i)).2.trans (he i).1, ?_⟩⟩
    intro K L hi hfin
    obtain ⟨hi', hm⟩ := (he i).2 hi hfin
    let M := (D.rootOut V h (j + d)).term (e i)
    let s := infraredScale D.shell (j + d + 1)
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hfin' : M.FiniteAt κ b s :=
      hm.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hfin)
    have hrem := D.sineRem_eq_of_irrelevant_finiteAt hD (j + d + 1) M hi' hκ hb hs hfin'
    have hterm : L = (D.rem (j + d + 1) M).normalize (1 + KernelChart.z H) := (hf (e i)).1
    rw [hrem] at hterm
    have hr : ‖1 + KernelChart.z H - 1‖ ≤ 1 / 96 := by
      rw [add_sub_cancel_left]
      exact hz d (Nat.lt_succ_self d)
    refine ⟨hterm ▸ hi'.normalize _, ?_⟩
    rw [hterm, show j + (d + 1) + 1 = (j + d + 1) + 1 by omega, infraredScale_succ]
    let c := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
    calc
      _ ≤ c * M.normAt κ b s := hi'.carry_bound _ hr κ b s hκ.le hb.le hs
      _ ≤ c * (c ^ d * K.normAt κ b (infraredScale D.shell (j + 1))) := by gcongr
      _ = _ := by rw [← mul_assoc, ← pow_succ']

end TiltedIsing.Impl.RG.Packet3
