-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstRootEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap

/-! # Carry values and fixed trims on the positive-shell reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- An inherited carry keeps its joined damping after the fixed trim,
on both charts. -/
theorem KernelChart.item4_inheritedCarry_bound_of_joined (D : KernelChart) (j : ℕ)
    (K : JetKernel D.p) (hI : K.IsIrrelevant) (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (κ b : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (w : ℝ) (hw : 0 ≤ w)
    (hK : wickJoinedNormAt K κ b (infraredScale D.shell j) ≤ ENNReal.ofReal w) :
    let t := infraredScale D.shell (j + 1)
    let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
    (K.normalize ζ).normAt κ b t ≤ ENNReal.ofReal (c * w) ∧
      wickJoinedNormAt (D.rem (j + 1) (K.normalize ζ)) κ b t ≤ ENNReal.ofReal (c * w) := by
  intro t c
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have he : t = s / 2 := infraredScale_succ _ _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hnorm : wickJoinedNormAt (K.normalize ζ) κ b t ≤ ENNReal.ofReal (c * w) := by
    rw [he, ENNReal.ofReal_mul hc]
    exact (wickJoinedNormAt_irrelevant_carry_bound hI ζ hz κ b s hκ.le hb.le hs).trans
      (mul_le_mul_right hK _)
  have hraw := (wickNormAt_le_joinedNormAt (K.normalize ζ) κ b t hκ.le ht.le).trans hnorm
  refine ⟨hraw, ?_⟩
  have hr : D.rem (j + 1) (K.normalize ζ) = K.normalize ζ := by
    cases hD : D.loc
    · let sampler := D.sampler
      unfold KernelChart.rem
      rw [hD]
      exact (hI.normalize ζ).trim_eq _ _
    · exact D.sineRem_eq_of_irrelevant_finiteAt hD (j + 1) _ (hI.normalize ζ) hκ hb ht
        (hraw.trans_lt ENNReal.ofReal_lt_top)
  rw [hr]
  exact hnorm

/-- Each prescribed positive-shell carry has zero joined fixed-trim mass.
Use the carry bound on the empty inherited family to isolate these
three literal addresses. -/
theorem KernelChart.item4_localCarry_trimMass_zero (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (κ b : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hz : ‖KernelChart.z H‖ ≤ 1 / 96) :
    let R : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
    let U := D.rootInput H (R.insert (D.oldLocal H))
    ∀ i, wickJoinedNormAt (D.rem (j + 2) (U.term i)) κ b (infraredScale D.shell (j + 2)) = 0 := by
  intro R U i
  let t := infraredScale D.shell (j + 2)
  let ζ := 1 + KernelChart.z H
  have hζ : ζ ≠ 0 := by
    intro h
    have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left]
    rw [h] at hz'
    norm_num at hz'
  have hmass : (∑' i, wickJoinedNormAt (D.rem (j + 2) (U.term i)) κ b t) ≤ 0 := by
    cases hD : D.loc
    · have hu : U = (D.taylorMarkInput H R).map (JetKernel.normalize ζ) :=
        (D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ).trans
          (congrArg (fun W => W.map (JetKernel.normalize ζ)) (D.taylorMarkInput_eq H R).symm)
      unfold U
      have h := (D.taylorPreparedCarry_joinedMass_of_small hD H R κ b hκ.le hb.le hz
        (fun i => i.elim)).1
      rw [show D.rootInput H (R.insert (D.oldLocal H)) =
        (D.taylorMarkInput H R).map (JetKernel.normalize ζ) from hu]
      exact h.trans_eq (by change _ * (∑' _ : Empty, _) = _; simp)
    · have h := (D.sineRootInput_trimmedCarry_joinedMass_of_small hD H R κ b hκ hb hz
        (fun i => i.elim) (fun i => i.elim)).1
      exact h.trans_eq (by change _ * (∑' _ : Empty, _) = _; simp)
  exact le_antisymm ((ENNReal.le_tsum i).trans hmass) bot_le

end TiltedIsing.Impl.RG.Packet3
