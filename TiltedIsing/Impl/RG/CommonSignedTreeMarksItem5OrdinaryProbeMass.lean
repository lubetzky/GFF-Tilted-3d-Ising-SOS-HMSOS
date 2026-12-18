-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5IrrelevantProbes

import TiltedIsing.Impl.RG.CommonSignedTreeMarksExteriorReassembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass

/-! # Mass of a single finite ordinary trim column -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The weight of one ordinary row with independently specified
spatial and engineering scales, including the output field factorial. -/
@[expose] noncomputable def weight (i : Item5OrdinaryRow) (κ b s t : ℝ) : ENNReal :=
  ENNReal.ofReal (b ^ (i.1 + 1) * t ^ (((i.1 + 1 : ℕ) : ℝ) / 2 - 2)) *
    ((i.1 + 1).factorial : ENNReal)⁻¹ *
    ENNReal.ofReal (t ^ jetWordOrder i.2.1 *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val)))

theorem weight_lt_top (i : Item5OrdinaryRow) (κ b s t : ℝ) :
    i.weight κ b s t < ⊤ := by
  unfold weight
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos (i.1 + 1))))
    ENNReal.ofReal_lt_top

/-- The joined pretrim mass of a restored unit coefficient is charged
to its original anchored input, with the exterior average at unit cost. -/
theorem basis_joinedPretrim_le (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow)
    (κ b s : ℝ) (hs : 0 ≤ s) :
    (wickJoinedReweight (i.basis p) κ s).pretrimNorm κ b s ≤
      i.weight κ b s (s / 2) := by
  let f (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) : ℂ :=
    if (⟨n, (a, x)⟩ : Item5OrdinaryRow) = i then 1 else 0
  change (wickJoinedReweight (JetKernel.ofRelative p f) κ s).pretrimNorm κ b s ≤ _
  refine (ofRelative_joinedPretrim_le p f κ b s hs).trans ?_
  have hzero (n : ℕ) (hn : n ≠ i.1) : joinedRelativeMass f κ s (s / 2) n = 0 := by
    have h (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) : f n a x = 0 := by
      exact ite_eq_right fun he => hn (congrArg Sigma.fst he)
    simp only [joinedRelativeMass, h, enorm_zero, zero_mul, tsum_zero]
  obtain ⟨n, a, x⟩ := i
  cases n with
  | zero =>
    have he (l : ℕ) : joinedRelativeMass f κ s (s / 2) (l + 1) = 0 :=
      hzero _ (Nat.succ_ne_zero _)
    simp only [he, mul_zero, tsum_zero, zero_le]
  | succ n =>
    rw [tsum_eq_single n (fun l hl => by rw [hzero _ (fun he => hl (Nat.succ.inj he)),
      mul_zero, mul_zero])]
    have hmass : joinedRelativeMass f κ s (s / 2) (n + 1) =
        ENNReal.ofReal ((s / 2) ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) := by
      unfold joinedRelativeMass
      rw [tsum_eq_single a]
      · rw [tsum_eq_single x]
        · simp [f]
        · intro y hy
          simp [f, hy]
      · intro a' ha'
        simp [f, ha']
    rw [hmass]
    simp only [weight, mul_assoc, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]

/-- The correction used by the canonical ordinary probe, as a whole
output kernel for one input column. -/
@[expose] noncomputable def correction (D : KernelChart) (j : ℕ) (i : Item5OrdinaryRow) :
    JetKernel D.p :=
  (D.rem (j + 1) (i.basis D.p)).add ((i.basis D.p).retainIrrelevant.smul (-1))

/-- The correction is irrelevant by itself, at the level of a single
column of the finite projection. -/
theorem correction_isIrrelevant (D : KernelChart) (j : ℕ) (i : Item5OrdinaryRow) :
    (i.correction D j).IsIrrelevant := by
  let B := i.basis D.p
  have h := B.retainIrrelevant_isIrrelevant
  have hn : (B.retainIrrelevant.smul (-1)).IsIrrelevant := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha x
      simp only [JetKernel.smul, h.1 a ha x, mul_zero]
    · intro a ha x
      simp only [JetKernel.smul, h.2.1 a ha x, mul_zero]
    · intro a ha x
      simp only [JetKernel.smul, h.2.2 a ha x, mul_zero]
  exact (D.rem_isIrrelevant _ _).add hn

/-- A uniform bound for each canonical correction column of the actual
finite ordinary trim. It applies on either chart and needs only
validity of the shared sampler on the outgoing shell. -/
theorem correction_joinedMass_bound (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 1 ≤ b → ∀ j : ℕ,
        D.sampler.Valid D.shell (j + 1) → ∀ i : Item5OrdinaryRow,
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          wickJoinedNormAt (i.correction D j) κ b t ≤
            ENNReal.ofReal C * i.weight κ b s t := by
  obtain ⟨cap, hcap, hOut⟩ := D.rootFamilies_raw_and_rem_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hTrim⟩ := hOut κ hκ hk
  refine ⟨C + 1, by positivity, ?_⟩
  intro b hb j hv i s t
  let W := i.weight κ b s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hB : (wickJoinedReweight (i.basis D.p) κ s).pretrimNorm κ b s ≤ W := by
    change _ ≤ i.weight κ b s t
    rw [ht]
    exact i.basis_joinedPretrim_le D.p κ b s hs.le
  have hW : W < ⊤ := i.weight_lt_top ..
  have hW' : ENNReal.ofReal W.toReal = W := ENNReal.ofReal_toReal hW.ne
  have hRem := (hTrim b hb j hv (fun _ : Unit => i.basis D.p) W.toReal (by
    simpa only [tsum_fintype, Fintype.sum_unique, hW'] using hB)).2
  simp only [tsum_fintype, Fintype.sum_unique, ENNReal.ofReal_mul hC.le, hW'] at hRem
  have hKeep : wickJoinedNormAt ((i.basis D.p).retainIrrelevant) κ b t ≤ W := by
    let B := i.basis D.p
    have he : wickJoinedReweight B.retainIrrelevant κ t =
        (wickJoinedReweight B κ t).retainIrrelevant := by
      apply JetKernel.ext_value
      funext n a x
      simp only [wickJoinedReweight, JetKernel.retainIrrelevant, mul_ite, mul_zero]
    have ht₀ : 0 ≤ t := ht ▸ (by positivity : 0 ≤ s / 2)
    calc
      _ = ((wickJoinedReweight B κ t).retainIrrelevant).normAt κ b t := by
        rw [← wickJoinedReweight_normAt _ _ _ _ ht₀, he]
      _ ≤ (wickJoinedReweight B κ t).normAt κ b t :=
        JetKernel.retainIrrelevant_normAt_le _ _ _ _
      _ ≤ W := by
        rw [wickJoinedReweight_normAt _ _ _ _ ht₀, ht]
        exact (wickJoinedNormAt_half_le_reweight_pretrim _ κ b s hκ.le hs).trans hB
  unfold correction
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans ?_
  rw [wickJoinedNormAt_neg, ENNReal.ofReal_add hC.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add hRem hKeep

end Item5OrdinaryRow

end TiltedIsing.Impl.RG.Packet3
