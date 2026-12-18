-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePairingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePencilReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRoots

import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
import Mathlib.Tactic

/-! # Positive-shell sine bounds on the closed primitive covariance disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- On one sine shell, the pencil uses the actual carry, unary and branching
addresses. The same joined reserve controls the contracted output on the
closed disc and its fixed trim. This uses the shell convention of manuscript
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.sinePencilStep_mass_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {g dg : JetKernelOneStepPairingData D.p} {b c₁ cΓ M d : ℝ},
        1 ≤ b → 0 < d →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        ∀ (S : SineBranchShellControl g κ s c₁ cΓ M)
          (T : SineBranchShellControl dg κ s (d * c₁) (d * cΓ) M),
        S.radius = T.radius →
        let ζ := 1 + KernelChart.z H
        ‖KernelChart.z H‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 →
        (∀ i, (R.term i).IsIrrelevant) →
        ∀ x n q : ℝ, 0 ≤ x → 0 ≤ n → 0 ≤ q → (c₁ / cΓ) * x ≤ 1 →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal n →
        b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖ ≤ q →
        (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
          D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x →
        ∀ θ : ℂ, ‖θ‖ ≤ d⁻¹ →
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing (g.perturb dg θ) ζ)
        let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
        let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
        let a₀ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
        let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
        let m := L * (n + q) + 2 * (c₁ / cΓ) * x ^ 2
        ((∑' i : A, (O.term (.inr (.inl i))).normAt κ b t) +
          ∑' i : B, (O.term (.inr (.inr i))).normAt κ b t) ≤ ENNReal.ofReal m ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t) ≤
          ENNReal.ofReal (a₀ * n + C * m) := by
  obtain ⟨ca, hca, ha⟩ := D.markedFamilies_readout_and_sineRem_of_pretrim hD
  obtain ⟨cb, hcb, hb⟩ := D.sinePreparedBranch_pretrimMass_of_pairing hD
  refine ⟨min ca cb, lt_min hca hcb, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, ha⟩ := ha κ hκ (hk.trans (min_le_left _ _))
  refine ⟨C, hC, ?_⟩
  intro j H R hvalid g dg b c₁ cΓ M d hb' hd s t S T hRadius ζ hz hdegree hI
    x n q hx hn hq hsmall hR hquartic hF θ hθ U O A B a₀ L m
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left] using hz
  have hne : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  let P := S.perturbWithSharedRadius T hRadius hd θ hθ
  have hPR : P.val.radius = S.radius := P.property
  have hf (i : R.Ix) : wickJoinedNormAt (R.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hr : (2 * c₁) / (2 * cΓ) = c₁ / cΓ := mul_div_mul_left _ _ (by norm_num)
  have hF' : (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
      D.sineInputActivity H R a u κ b s P.val.radius) ≤ ENNReal.ofReal x := by
    rw [hPR]
    exact hF
  have hbranch := hb κ hκ (hk.trans (min_le_right _ _)) H R (g.perturb dg θ) hvalid P.val.shell P.val.displacement
    P.val.radius_nonneg rfl hb' hf P.val.lines hne hdegree x hx
      (by rw [hr]; exact hsmall) hF'
  rw [hr] at hbranch
  have hunary := D.sineRootInput_self_pretrimMass_of_pairing hD H R
    hκ.le (zero_lt_one.trans_le hb') P.val.shell hζ hdegree hf
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hu : (∑' i : A, (wickJoinedReweight (O.term (.inr (.inl i))) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (L * (n + q)) := by
    refine hunary.trans ?_
    rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_add hn hq]
    exact mul_le_mul_right (add_le_add hR (ENNReal.ofReal_le_ofReal hquartic)) _
  have hratio : 0 ≤ c₁ / cΓ := div_nonneg S.shell.line_pos.le S.shell.gram_pos.le
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  let N i := O.term (Sum.inr (α := U.Ix) (β := A ⊕ B) i)
  have hi : (∑' i, (wickJoinedReweight (N i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => (wickJoinedReweight (N i) κ s).pretrimNorm κ b s)]
    rw [show ENNReal.ofReal m =
      ENNReal.ofReal (L * (n + q)) + ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) by
        exact ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hu hbranch
  obtain ⟨hraw, _, hrem⟩ := ha b hb' (j + 1) hvalid N m hi
  have hcarry := (D.sineRootInput_trimmedCarry_joinedMass_of_small
    hD H R κ b hκ (zero_lt_one.trans_le hb') hz hI hf).1
  have ha₀ : 0 ≤ a₀ := Real.rpow_nonneg (by norm_num) _
  constructor
  · rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => (N i).normAt κ b t)] at hraw
    exact hraw
  · let F (i : O.Ix) := wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t
    have he := (U.contract_sum_split (rescalePairing (g.perturb dg θ) ζ) F).1
    change (∑' i, F i) ≤ _
    rw [he, add_assoc, ENNReal.ofReal_add (mul_nonneg ha₀ hn) (mul_nonneg hC.le hm),
      ENNReal.ofReal_mul ha₀]
    apply add_le_add (hcarry.trans (mul_le_mul_right hR _))
    rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => wickJoinedNormAt (D.rem (j + 2) (N i)) κ b t)] at hrem
    exact hrem

end TiltedIsing.Impl.RG.Packet3
