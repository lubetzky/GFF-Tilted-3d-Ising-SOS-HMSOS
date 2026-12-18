-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRoots

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
import Mathlib.Tactic

/-! # Positive-shell Taylor bounds on the closed primitive covariance disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The Taylor pencil bounds the actual ordered contractions uniformly
on the covariance disc. Its local carry cancels termwise after the fixed trim.
The ordinary and perturbed fields use the same prescribed ratios, as in
§5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.taylorPencilStep_mass_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {g dg : JetKernelOneStepPairingData D.p} {b c₁ cΓ d : ℝ},
        1 ≤ b → 0 < d →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (d * c₁) (d * cΓ) →
        let ζ := 1 + KernelChart.z H
        ‖KernelChart.z H‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 →
        (∀ i, (R.term i).IsIrrelevant) →
        ∀ x n : ℝ, 0 ≤ x → 0 ≤ n → (c₁ / cΓ) * x ≤ 1 →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal n →
        let Q := D.taylorMarkInput H R
        (∑' i, wickJoinedNormAt (Q.term i) κ b s) ≤ ENNReal.ofReal x →
        ∀ θ : ℂ, ‖θ‖ ≤ d⁻¹ →
        let U := Q.map (JetKernel.normalize ζ)
        let O := U.contract (rescalePairing (g.perturb dg θ) ζ)
        let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
        let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
        let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
        let m := L * x + 2 * (c₁ / cΓ) * x ^ 2
        ((∑' i : A, (O.term (.inr (.inl i))).normAt κ b t) +
          ∑' i : B, (O.term (.inr (.inr i))).normAt κ b t) ≤ ENNReal.ofReal m ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t) ≤
          ENNReal.ofReal (jetFlowCarryDecay * n + C * m) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro j H R hv g dg b c₁ cΓ d hb hd s t S T ζ hz hdegree hI x n hx hn hsmall hR Q hQ θ hθ U O A B L m
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hne : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hb₀ := zero_lt_one.trans_le hb
  let G := g.perturb dg θ
  let P := S.perturb T hd θ hθ
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hratio : 0 ≤ c₁ / cΓ := div_nonneg S.line_pos.le S.gram_pos.le
  have hr : (2 * c₁) / (2 * cΓ) = c₁ / cΓ := mul_div_mul_left _ _ (by norm_num)
  have hf (i : Q.Ix) : wickJoinedNormAt (Q.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hQ.trans_lt ENNReal.ofReal_lt_top)
  have hu := Q.self_joinedPretrimMass_of_joined P hκ.le hb₀ ζ hζ hdegree hf
  have hb' := Q.branch_joinedPretrimMass_of_joined P hκ.le hb₀ ζ hne hdegree x hx
    (by rw [hr]; exact hsmall) hQ
  rw [hr] at hb'
  let N i := O.term (Sum.inr (α := U.Ix) (β := A ⊕ B) i)
  have he (i : A ⊕ B) :
      N i = ((Q.contract G).term (.inr i)).normalize ζ :=
    Q.contract_fieldUnits G ζ hne (.inr i)
  have hi : (∑' i, (wickJoinedReweight (N i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => (wickJoinedReweight (N i) κ s).pretrimNorm κ b s)]
    rw [show ENNReal.ofReal m = ENNReal.ofReal (L * x) + ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) by
      exact ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [he]
    exact add_le_add (hu.trans (by rw [ENNReal.ofReal_mul hL]; exact mul_le_mul_right hQ _)) hb'
  obtain ⟨hraw, _, hrem⟩ := htrim b hb (j + 1) hv N m hi
  have hcarry := (D.taylorPreparedCarry_joinedMass_of_small hD H R κ b hκ.le hb₀.le hz hI).1
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have ha₀ : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  constructor
  · rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => (N i).normAt κ b t)] at hraw
    exact hraw
  · let F (i : O.Ix) := wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t
    have hsplit := (U.contract_sum_split (rescalePairing G ζ) F).1
    change (∑' i, F i) ≤ _
    rw [hsplit, add_assoc, ENNReal.ofReal_add (mul_nonneg ha₀ hn) (mul_nonneg hC.le hm),
      ENNReal.ofReal_mul ha₀]
    apply add_le_add (hcarry.trans (mul_le_mul_right hR _))
    rw [ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : A ⊕ B => wickJoinedNormAt (D.rem (j + 2) (N i)) κ b t)] at hrem
    exact hrem

end TiltedIsing.Impl.RG.Packet3
