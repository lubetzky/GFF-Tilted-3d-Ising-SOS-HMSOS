-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount

import Mathlib.Tactic

/-! # Joined fixed remainder of the canonical unary addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The fixed sine remainder summed over all canonical self contractions
of a family of joined inputs. The same estimate holds on the actual
initial-tagged addresses, since a unary contraction inherits its
child's tag. Constants are uniform over positive output shells. -/
theorem KernelChart.sineContract_self_joinedMass_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p) (c₁ cΓ : ℝ),
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          ∀ ζ : ℂ, ‖ζ - 1‖ ≤ (1 / 96 : ℝ) →
            1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
            (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
            let A := JetKernelOneStepCanonicalSelfIndex × R.Ix
            let O := R.contract g
            let F (a : A) := wickJoinedNormAt
              (D.rem (j + 1) ((O.term (.inr (.inl a))).normalize ζ)) κ b t
            let L := ENNReal.ofReal (C * (Real.sqrt cΓ / b) ^ 2)
            (∑' a, F a) ≤ L * (∑' i, wickJoinedNormAt (R.term i) κ b s) ∧
              (∑' a : {a : A // O.initialR (.inr (.inl a)) = true}, F a.val) ≤
                L * ∑' i : {i : R.Ix // R.initialR i = true},
                  wickJoinedNormAt (R.term i.val) κ b s := by
  obtain ⟨cap, hcap, htrim⟩ := D.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt hD
  refine ⟨cap, hcap, fun κ hκ hcapκ => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hcapκ
  have hCs : 0 < jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  refine ⟨C * (4 * jetKernelOneStepSelfConstant), by positivity, ?_⟩
  intro b hb j hvalid R g c₁ cΓ s t P ζ hζ hreserve hR A O F L
  have hb' : 0 < b := by linarith
  let S (z : JetKernelOneStepCanonicalSelfIndex) (i : R.Ix) :=
    (JetKernel.oneStepCanonicalSelf g z (R.term i)).normalize ζ
  let w (z : JetKernelOneStepCanonicalSelfIndex) (i : R.Ix) :=
    (wickJoinedReweight (S z i) κ s).pretrimNorm κ b s
  let q := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpre (i : R.Ix) : (∑' z, w z i) ≤
      ENNReal.ofReal q * wickJoinedNormAt (R.term i) κ b s :=
    wickJoined_canonical_self_pretrim_estimate_of_finite
      P hb' hκ.le ζ hζ hreserve (R.term i) (hR i)
  have hfin (z : JetKernelOneStepCanonicalSelfIndex) (i : R.Ix) : w z i < ⊤ :=
    (ENNReal.le_tsum z).trans_lt ((hpre i).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hR i)))
  have hfixed (i : R.Ix) : (∑' z : JetKernelOneStepCanonicalSelfIndex, F (z, i)) ≤
      L * wickJoinedNormAt (R.term i) κ b s := by
    calc
      _ ≤ ∑' z, ENNReal.ofReal C * w z i := ENNReal.tsum_le_tsum
        (fun z => htrim b hb j hvalid (S z i) (hfin z i))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        refine (mul_le_mul_right (hpre i) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
        simp only [q, L, mul_assoc]
  constructor
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hfixed
  · let e : {a : A // O.initialR (.inr (.inl a)) = true} ≃
        {i : R.Ix // R.initialR i = true} × JetKernelOneStepCanonicalSelfIndex :=
      ⟨fun a => (⟨a.val.2, a.property⟩, a.val.1),
        fun a => ⟨(a.2, a.1.val), a.1.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← e.symm.tsum_eq (fun a => F a.val), ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun i => hfixed i.val)

end TiltedIsing.Impl.RG.Packet3
