-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Memory of an inherited mark on ordered mixed successors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The descendants of one marked family. The ordinary inputs at each
shell share their occurrence index. A branch records the new marked
slot and the previous mark's address independently of its siblings. -/
@[expose] noncomputable def printedPreparedMixedMarkSuffix
    (D : InfraredShellData) (k : ℕ)
    (ordinary : ℕ → Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi))
    (g : ℕ → JetKernelOneStepPairingData chartCellFermi) (ζ : ℕ → ℂ)
    (seed : Σ J : Type, J → JetKernel chartCellFermi) :
    ℕ → Σ J : Type, J → JetKernel chartCellFermi
  | 0 => seed
  | n + 1 =>
    let l := k + n
    let R := ordinary l
    let M := printedPreparedMixedMarkSuffix D k ordinary g ζ seed n
    let fast : (JetKernelOneStepCanonicalSelfIndex × M.1) ⊕
        SingleMarkBranchIx R.1 M.1 → JetKernel chartCellFermi :=
      Sum.elim (fun a => (JetKernel.oneStepCanonicalSelf (g l) a.1 (M.2 a.2)).normalize (ζ l))
        (preparedParentMixedBranchTerm (g l) R.2.1 R.2.2 M.2 (ζ l))
    ⟨_, Sum.elim (fun i => (M.2 i).normalize (ζ l))
      (fun a => printedPreparedReceivingRepresentative D (l + 1) (fast a))⟩

private theorem mixedMark_choose_reserves (B c₁ cΓ : ℝ) (hB : 0 < B)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    ∃ b₀ X : ℝ, 1 ≤ b₀ ∧ 0 < X ∧ (c₁ / cΓ) * X ≤ 1 ∧
      ∀ b : ℝ, b₀ ≤ b →
        ((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
          B * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 +
            2 * (c₁ / cΓ) * X)) ≤ jetFlowDecay ∧
        ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
  obtain ⟨b₀, hb₀, hGram, hSelf⟩ := jetFlow_choose_degree B cΓ
  let lam := c₁ / cΓ
  let gap := jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let C := 2 * B * lam
  let X := min (1 / lam) (gap / (2 * C))
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hgap : 0 < gap := sub_pos.mpr jetSharp_rate_gap
  have hC : 0 < C := by dsimp only [C]; positivity
  have hX : 0 < X := lt_min (by positivity) (by positivity)
  have hx : lam * X ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hlam).mp (min_le_left _ _)
  have hCX : C * X ≤ gap / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right (1 / lam) (gap / (2 * C)))
    nlinarith only [h]
  refine ⟨b₀, X, hb₀, hX, hx, ?_⟩
  intro b hb
  have hS : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hWeight := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hb₀) hb
  have hSelfB : (4 * B * jetKernelOneStepSelfConstant) * (Real.sqrt cΓ / b) ^ 2 ≤ gap / 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg cΓ) (zero_le_one.trans (hb₀.trans hb))) hWeight 2)
      (mul_nonneg (mul_nonneg (by norm_num) hB.le) hS)).trans hSelf
  have hGramB := (mul_le_mul_of_nonneg_left hWeight (by norm_num : (0 : ℝ) ≤ 4)).trans hGram
  refine ⟨?_, fun ζ hζ => ?_⟩
  · change (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
        B * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * lam * X) ≤ _
    dsimp only [C, gap] at hCX hSelfB
    nlinarith only [hCX, hSelfB]
  · have h := jetSharp_normalization_reserve ζ hζ
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith only [h, hGramB]

/-- An irrelevant seed above its birth shell propagates with
three-quarter memory. The smallness is for the two ordinary prepared
families together, at every receiver. The same schedule of pairings
and outgoing normalizations is used in the recursion and the bounds. -/
theorem printedPreparedMixedMarkSuffix_joinedMass_of_seed_and_sides
    (D : InfraredShellData) (c₁ cΓ : ℝ) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ X : ℝ, 1 ≤ b₀ ∧ 0 < X ∧ ∀ b : ℝ, b₀ ≤ b →
      ∀ (k N : ℕ)
        (ordinary : ℕ → Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi))
        (g : ℕ → JetKernelOneStepPairingData chartCellFermi) (ζ : ℕ → ℂ)
        (seed : Σ J : Type, J → JetKernel chartCellFermi) (m : ℝ),
        0 ≤ m → (∀ i, (seed.2 i).IsIrrelevant) →
        (∑' i, wickJoinedNormAt (seed.2 i) κ b (infraredScale D k)) ≤ ENNReal.ofReal m →
        (∀ n < N,
          let l := k + n
          let s := infraredScale D l
          let R := ordinary l
          Nonempty (JetKernelTreeShellControl (g l)
            (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧ ‖ζ l - 1‖ ≤ 1 / 96 ∧
          (∑' i, wickJoinedNormAt (R.2.1 i) κ b s) +
            (∑' i, wickJoinedNormAt (R.2.2 i) κ b s) ≤ ENNReal.ofReal X) →
        ∀ n ≤ N, let M := printedPreparedMixedMarkSuffix D k ordinary g ζ seed n
          (∑' i, wickJoinedNormAt (M.2 i) κ b (infraredScale D (k + n))) ≤
            ENNReal.ofReal (m * memory (3 / 4) (k + n) k) := by
  obtain ⟨cap, hcap, H⟩ := printedPreparedMixedMark_receivingStep D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨B, hB, H⟩ := H κ hκ hk
  obtain ⟨b₀, X, hb₀, hX, hx, hReserve⟩ := mixedMark_choose_reserves B c₁ cΓ hB h₁ hΓ
  refine ⟨b₀, X, hb₀, hX, ?_⟩
  intro b hb k N ordinary g ζ seed m hm hSeedI hSeed hData
  obtain ⟨hCoef, hGuard⟩ := hReserve b hb
  have hDecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  let F := printedPreparedMixedMarkSuffix D k ordinary g ζ seed
  have hMass (n : ℕ) (hn : n ≤ N) :
      (∀ i, ((F n).2 i).IsIrrelevant) ∧
        (∑' i, wickJoinedNormAt ((F n).2 i) κ b (infraredScale D (k + n))) ≤
          ENNReal.ofReal (jetFlowDecay ^ n * m) := by
    induction n with
    | zero =>
      simpa only [F, printedPreparedMixedMarkSuffix, Nat.add_zero, pow_zero, one_mul] using
        And.intro hSeedI hSeed
    | succ n ih =>
      let l := k + n
      let R := ordinary l
      have ⟨⟨S⟩, hz, hSide⟩ := hData n (by omega)
      obtain ⟨hI, hM⟩ := ih (by omega)
      have hm' := mul_nonneg (pow_nonneg hDecay n) hm
      obtain ⟨hNextI, hNext⟩ := H b (hb₀.trans hb) l S (ζ l) hz (hGuard _ hz)
        R.2.1 R.2.2 (F n).2 hX.le hm' hx hSide hM hI
      refine ⟨hNextI, hNext.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      calc
        _ ≤ jetFlowDecay * (jetFlowDecay ^ n * m) := mul_le_mul_of_nonneg_right hCoef hm'
        _ = _ := by rw [pow_succ']; ring
  intro n hn M
  refine (hMass n hn).2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmem : jetFlowDecay ^ n ≤ memory (3 / 4) (k + n) k := by
    unfold jetFlowDecay memory
    rw [Nat.add_sub_cancel_left, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_comm m]
  exact mul_le_mul_of_nonneg_right hmem hm

end TiltedIsing.Impl.Reference.GMT17Printed
