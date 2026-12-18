-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import Mathlib.Tactic

/-! # Uniform first-shell occurrence bounds on the complex pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Both fixed trims accept the same joined pretrim estimate at an
appropriately chosen spatial rate. -/
theorem KernelChart.rootFamilies_raw_and_rem_of_joinedPretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
          (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
          (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m) := by
  cases hD : D.loc
  all_goals
    obtain ⟨cap, hcap, hh⟩ :=
      (by first | exact D.markedFamilies_readout_and_taylorRem_of_pretrim hD
                | exact D.markedFamilies_readout_and_sineRem_of_pretrim hD :
      ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
        ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
          @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
          ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
            let s := infraredScale D.shell j
            let t := infraredScale D.shell (j + 1)
            (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
            (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
            (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
            (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m))
    refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
    obtain ⟨C, hC, hCmass⟩ := hh κ hκ hk
    refine ⟨C, hC, ?_⟩
    intro b hb j hv I K m s t hm
    obtain ⟨hr, _, hf⟩ := hCmass b hb j hv K m hm
    exact ⟨hr, hf⟩

/-- The first-shell carry, unary and branching addresses admit one mass
bound for the entire affine covariance disc. At this shell the incoming
field ratio is one. Both sides use the original siblings and the fixed
trim, in the convention of §5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.firstPencil_mass_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
        ∀ (U : KernelRoots D.p), @JetSamplingKernel.Valid D.sampler D.shell 1 →
        ∀ {g dg : JetKernelOneStepPairingData D.p} {b c₁ cΓ d : ℝ},
          1 ≤ b → 0 < d →
          let s := infraredScale D.shell 0
          let t := infraredScale D.shell 1
          JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (d * c₁) (d * cΓ) →
          1 / Real.sqrt 2 + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 →
          ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
          ∀ θ : ℂ, ‖θ‖ ≤ d⁻¹ →
          let O := U.contract (g.perturb dg θ)
          (∑' i, (O.term i).normAt κ b t) ≤ ENNReal.ofReal (C * x) ∧
          (∑' i, wickJoinedNormAt (D.rem 1 (O.term i)) κ b t) ≤ ENNReal.ofReal (C * x) := by
  obtain ⟨cap, hcap, htrim⟩ := D.rootFamilies_raw_and_rem_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hk
  let A := 4 + 4 * jetKernelOneStepSelfConstant
  have hJ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨max A (C * A), hA.trans_le (le_max_left _ _), ?_⟩
  intro U hv g dg b c₁ cΓ d hb hd s t S T hdegree x hx hsmall hU θ hθ O
  let G := g.perturb dg θ
  let P := S.perturb T hd θ hθ
  let L := 4 * jetKernelOneStepSelfConstant
  have hb₀ := zero_lt_one.trans_le hb
  have hL : 0 ≤ L := mul_nonneg (by norm_num) hJ
  have hr : (2 * c₁) / (2 * cΓ) = c₁ / cΓ := mul_div_mul_left _ _ (by norm_num)
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hdegree
  have hf (i : U.Ix) : wickJoinedNormAt (U.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  have hn (K : JetKernel D.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hτ : (Real.sqrt (2 * cΓ) / b) ^ 2 ≤ 1 := by
    have h := show 0 ≤ 1 / Real.sqrt (2 : ℝ) by positivity
    exact pow_le_one₀ (by positivity) (by linarith)
  let F (i : O.Ix) := (wickJoinedReweight (O.term i) κ s).pretrimNorm κ b s
  have hcarry : (∑' i : U.Ix, F (.inl i)) ≤ ENNReal.ofReal (2 * x) := by
    have hpoint (i : U.Ix) : F (.inl i) ≤ 2 * wickJoinedNormAt (U.term i) κ b s := by
      change (wickJoinedReweight (U.term i) κ s).pretrimNorm κ b s ≤ _
      have hh := (wickJoinedReweight (U.term i) κ s).pretrimNorm_le_twice_normAt κ b s hb₀ P.scale_pos
      rw [wickJoinedReweight_normAt _ _ _ _ P.scale_pos.le] at hh
      exact hh
    refine (ENNReal.tsum_le_tsum hpoint).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hU _
  have hu := U.self_joinedPretrimMass_of_joined P hκ.le hb₀ 1 (by norm_num) hres hf
  let I := JetKernelOneStepCanonicalSelfIndex × U.Ix
  have hself : (∑' a : I, F (.inr (.inl a))) ≤ ENNReal.ofReal (L * x) := by
    have hbound : (∑' a : I, F (.inr (.inl a))) ≤
        ENNReal.ofReal (L * (Real.sqrt (2 * cΓ) / b) ^ 2) *
          ∑' i, wickJoinedNormAt (U.term i) κ b s := by
      change (∑' a : I, (wickJoinedReweight
        (JetKernel.oneStepCanonicalSelf G a.1 (U.term a.2)) κ s).pretrimNorm κ b s) ≤ _
      simpa only [hn] using hu
    rw [ENNReal.ofReal_mul hL]
    exact hbound.trans (mul_le_mul
      (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hτ hL]))
      hU bot_le bot_le)
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
  have hbranch : (∑' a : B, F (.inr (.inr a))) ≤ ENNReal.ofReal (2 * x) := by
    have h := U.branch_joinedPretrimMass_of_joined P hκ.le hb₀ 1 one_ne_zero hres x hx
      (by rw [hr]; exact hsmall) hU
    rw [hr] at h
    have he : 2 * (c₁ / cΓ) * x ^ 2 ≤ 2 * x := by
      calc
        _ = (2 * x) * ((c₁ / cΓ) * x) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
    change (∑' a : B, (wickJoinedReweight
      ((JetKernel.oneStepColorContraction G (a.1 + 2) a.2.1
        (fun i => U.term (a.2.2 i))).smul ((a.1 + 2).factorial : ℂ)⁻¹) κ s).pretrimNorm κ b s) ≤ _
    exact (by simpa only [hn] using h : _ ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)).trans
      (ENNReal.ofReal_le_ofReal he)
  have hmass : (∑' i, F i) ≤ ENNReal.ofReal (A * x) := by
    rw [(U.contract_sum_split G F).1]
    refine (add_le_add (add_le_add hcarry hself) hbranch).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [L, A]
    ring
  obtain ⟨hraw, hrem⟩ := htrim b hb 0 hv O.term _ hmass
  exact ⟨hraw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)),
    hrem.trans (ENNReal.ofReal_le_ofReal (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx))⟩

end TiltedIsing.Impl.RG.Packet3
