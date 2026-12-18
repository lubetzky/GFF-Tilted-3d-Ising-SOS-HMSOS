-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedBranch
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import Mathlib.Tactic

/-! # Propagation through the printed receiving preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem mixedMark_self_joinedPretrim_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ m : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I : Type} (mark : I → JetKernel p)
    (hMark : (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal m) :
    let M (a : JetKernelOneStepCanonicalSelfIndex × I) :=
      (JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize ζ
    (∑' a, (wickJoinedReweight (M a) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m) := by
  intro M
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
  have hfin i : wickJoinedNormAt (mark i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hMark.trans_lt ENNReal.ofReal_lt_top)
  apply (ENNReal.tsum_le_tsum (fun i => wickJoined_canonical_self_pretrim_estimate_of_finite
    S hb hκ ζ hζ hreserve (mark i) (hfin i))).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hMark _

private theorem mixedMark_fast_receiving_le
    (D : InfraredShellData) (l : ℕ) {κ b B v : ℝ} (hB : 0 ≤ B)
    {I : Type} (fast : I → JetKernel chartCellFermi)
    (hprepare : ∀ K : JetKernel chartCellFermi,
      let N := (wickJoinedReweight K κ (infraredScale D l)).pretrimNorm κ b (infraredScale D l)
      N < ⊤ → (printedPreparedReceivingRepresentative D (l + 1) K).IsIrrelevant ∧
        wickJoinedNormAt (printedPreparedReceivingRepresentative D (l + 1) K)
          κ b (infraredScale D (l + 1)) ≤ ENNReal.ofReal B * N)
    (hfast : (∑' i, (wickJoinedReweight (fast i) κ (infraredScale D l)).pretrimNorm
      κ b (infraredScale D l)) ≤ ENNReal.ofReal v) :
    (∀ i, (printedPreparedReceivingRepresentative D (l + 1) (fast i)).IsIrrelevant) ∧
      (∑' i, wickJoinedNormAt (printedPreparedReceivingRepresentative D (l + 1) (fast i))
        κ b (infraredScale D (l + 1))) ≤ ENNReal.ofReal (B * v) := by
  have H (i : I) := hprepare (fast i)
    ((ENNReal.le_tsum i).trans_lt (hfast.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun i => (H i).1, ?_⟩
  rw [ENNReal.ofReal_mul hB]
  refine (ENNReal.tsum_le_tsum (fun i => (H i).2)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hfast _

/-- A receiving step for an inherited mark with the two ordered sibling
families kept in the branching terms. The all-slow address is carried
with its normalization. Every fast address uses the printed receiving
representative on that address's own normalized output. -/
theorem printedPreparedMixedMark_receivingStep (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 1 ≤ b →
      ∀ (l : ℕ) {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ x m : ℝ},
        let s := infraredScale D l
        let t := infraredScale D (l + 1)
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        ∀ (ζ : ℂ), ‖ζ - 1‖ ≤ 1 / 96 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ {I J : Type} (canonical printed : I → JetKernel chartCellFermi)
          (mark : J → JetKernel chartCellFermi),
          0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, wickJoinedNormAt (canonical i) κ b s) +
            (∑' i, wickJoinedNormAt (printed i) κ b s) ≤ ENNReal.ofReal x →
          (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal m →
          (∀ i, (mark i).IsIrrelevant) →
          let fast : (JetKernelOneStepCanonicalSelfIndex × J) ⊕
              SingleMarkBranchIx I J → JetKernel chartCellFermi :=
            Sum.elim (fun a => (JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize ζ)
              (preparedParentMixedBranchTerm g canonical printed mark ζ)
          let next := Sum.elim (fun i => (mark i).normalize ζ)
            (fun a => printedPreparedReceivingRepresentative D (l + 1) (fast a))
          (∀ i, (next i).IsIrrelevant) ∧
            (∑' i, wickJoinedNormAt (next i) κ b t) ≤ ENNReal.ofReal
              (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
                B * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 +
                  2 * (c₁ / cΓ) * x)) * m) := by
  obtain ⟨cap, hc, hP⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  refine ⟨cap, hc, fun κ hκ hk => ?_⟩
  obtain ⟨B, hB, hP⟩ := hP κ hκ hk
  refine ⟨B, hB, ?_⟩
  intro b hb l g c₁ cΓ x m s t S ζ hz hreserve I J canonical printed mark hx hm hsmall
    hSides hMark hI fast next
  have hζ : ζ ≠ 0 := by
    intro h
    simp [h] at hz
    norm_num at hz
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hL₀ : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hcarry : (∑' i, wickJoinedNormAt ((mark i).normalize ζ) κ b t) ≤ ENNReal.ofReal (c * m) := by
    rw [show t = s / 2 from infraredScale_succ D l, ENNReal.ofReal_mul hc₀]
    refine (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hz
      κ b s hκ.le (zero_le_one.trans hb) S.scale_pos)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hMark _
  have hself := mixedMark_self_joinedPretrim_le S hκ.le (zero_lt_one.trans_le hb) ζ hz
    hreserve mark hMark
  have hbranch := preparedParentMixedBranch_joinedPretrim_le S hκ.le (zero_lt_one.trans_le hb)
    ζ hζ hreserve canonical printed mark hx hm hsmall hSides hMark
  have hfast : (∑' a, (wickJoinedReweight (fast a) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal ((L + 2 * lam * x) * m) := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    refine (add_le_add hself hbranch).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hL₀ hm) (by positivity)]
    congr 1
    ring
  obtain ⟨hNextI, hNext⟩ := mixedMark_fast_receiving_le D l hB.le fast
    (fun K hN => ⟨(hP b hb l K hN).1, (hP b hb l K hN).2.1⟩) hfast
  refine ⟨fun i => Sum.rec (fun i => (hI i).normalize ζ) hNextI i, ?_⟩
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  refine (add_le_add hcarry hNext).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
