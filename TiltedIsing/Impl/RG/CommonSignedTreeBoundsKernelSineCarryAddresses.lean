-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap
import Mathlib.Tactic

/-! # The entire carry family in the sine split budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem sineOldLocal_eq_embed (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist j) :
    D.oldLocal H = D.embed j
      ⟨(H (Fin.last j)).1.1,
        fun w a => (H (Fin.last j)).1.2.1 w a + KernelChart.z H * D.unitJet w a, 0⟩ := by
  apply JetKernel.ext_value
  funext n a x
  rw [D.oldLocal_sine_value hD H]
  simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]

private theorem sineKinNeg_eq_embed (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) :
    (D.kin j z).smul (-1) = D.embed j ⟨0, fun w a => -(z * D.unitJet w a), 0⟩ := by
  apply JetKernel.ext_value
  funext n a x
  rw [D.kin_sub_sine_value hD j z]
  simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]

private theorem sineQuartic_eq_embed (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (c : ℂ) :
    jetLocalQuartic D.p c = D.embed j ⟨0, 0, c⟩ := by
  apply JetKernel.ext_value
  funext n a x
  simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
    jetLocalQuadratic, JetKernel.onsite]

/-- In the actual prepared sine input, all three local carry addresses
vanish under the next fixed remainder. Each inherited spatial address
carries its original initial tag and the joined remainder contracts by
the same (2^{-15/16}) factor. -/
theorem KernelChart.sineRootInput_trimmedCarry_joinedMass_of_small
    (D : KernelChart) (hD : D.loc = .sine) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) (κ b : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hz : ‖KernelChart.z H‖ ≤ 1 / 96)
    (hI : ∀ i, (R.term i).IsIrrelevant)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b (infraredScale D.shell (j + 1)) < ⊤) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let c := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
    (∑' i, wickJoinedNormAt (D.rem (j + 2) (U.term i)) κ b t) ≤
        c * ∑' i, wickJoinedNormAt (R.term i) κ b s ∧
      (∑' i : {i : U.Ix // U.initialR i = true},
        wickJoinedNormAt (D.rem (j + 2) (U.term i.val)) κ b t) ≤
        c * ∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s := by
  intro U s t c
  let z := KernelChart.z H
  let ζ := 1 + z
  let V := R.insert (D.oldLocal H)
  let W := (V.insert ((D.kin (j + 1) z).smul (-1))).map (JetKernel.normalize ζ)
  let Q := W.insert (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2)
  have hU : U = Q := by
    unfold U KernelChart.rootInput
    rw [ite_eq_right (Nat.succ_ne_zero j)]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have htp : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by dsimp only [ζ, z]; rwa [add_sub_cancel_left]
  let F (K : JetKernel D.p) := wickJoinedNormAt (D.rem (j + 2) K) κ b t
  have hlocal : F ((D.oldLocal H).normalize ζ) = 0 := by
    unfold F
    rw [sineOldLocal_eq_embed D hD H, D.sineEmbed_normalize_rem_eq_zero hD]
    simp [wickJoinedNormAt, JetKernel.zero]
  have hkin : F ((((D.kin (j + 1) z).smul (-1)).normalize ζ)) = 0 := by
    unfold F
    rw [sineKinNeg_eq_embed D hD, D.sineEmbed_normalize_rem_eq_zero hD]
    simp [wickJoinedNormAt, JetKernel.zero]
  have hquartic : F (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2) = 0 := by
    unfold F
    rw [sineQuartic_eq_embed D hD (j + 2), D.sineEmbed_rem_eq_zero hD]
    simp [wickJoinedNormAt, JetKernel.zero]
  have hcarry i : F ((R.term i).normalize ζ) ≤ c * wickJoinedNormAt (R.term i) κ b s := by
    have h := wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hζ κ b s hκ.le hb.le hs
    have hfin : ((R.term i).normalize ζ).FiniteAt κ b t := by
      rw [ht]
      exact (wickNormAt_le_joinedNormAt _ κ b (s / 2) hκ.le (by positivity)).trans_lt
        (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hR i)))
    unfold F
    rw [D.sineRem_eq_of_irrelevant_finiteAt hD _ _ ((hI i).normalize ζ) hκ hb
      htp hfin, ht]
    exact h
  change (∑' i, F (U.term i)) ≤ _ ∧ (∑' i : {i : U.Ix // U.initialR i = true}, F (U.term i.val)) ≤ _
  rw [hU]
  let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
  let G (i : I) := Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun i => F ((R.term i).normalize ζ)))) i
  have hG : (fun i : Q.Ix => F (Q.term i)) = G := by
    funext i
    rcases i with i | i | i | i
    · exact hquartic
    · exact hkin
    · exact hlocal
    · rfl
  constructor
  · rw [hG]
    change (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, G i) ≤ _
    simp only [G, ENNReal.summable.tsum_sum ENNReal.summable, Sum.elim_inl, Sum.elim_inr,
      tsum_zero, zero_add]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hcarry
  · let e : {i : R.Ix // R.initialR i = true} ≃ {i : Q.Ix // Q.initialR i = true} :=
      { toFun i := ⟨Sum.inr (Sum.inr (Sum.inr i.val)), i.property⟩
        invFun i := match i with
          | ⟨.inl _, he⟩ => nomatch he
          | ⟨.inr (.inl _), he⟩ => nomatch he
          | ⟨.inr (.inr (.inl _)), he⟩ => nomatch he
          | ⟨.inr (.inr (.inr k)), he⟩ => ⟨k, he⟩
        left_inv _ := rfl
        right_inv i := by
          rcases i with ⟨i | i | i | i, hi⟩
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · rfl }
    calc
      _ = ∑' i : {i : R.Ix // R.initialR i = true}, F ((R.term i.val).normalize ζ) :=
        (e.tsum_eq (fun i => F (Q.term i.val))).symm
      _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum (fun i => hcarry i.val)

end TiltedIsing.Impl.RG.Packet3
