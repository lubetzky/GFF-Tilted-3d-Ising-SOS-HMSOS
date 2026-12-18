-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount

import Mathlib.Tactic

/-! # Ordinary unary addresses for the fixed Taylor remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Summing actual unary self-contractions and applying the fixed Taylor
trim costs two contracted field activities. The original child's tag
selects the unary part of the initial-containing sum. -/
theorem KernelChart.taylorPreparedSelf_joinedMass_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist j) (Q : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {c₁ cΓ b : ℝ}, 1 ≤ b →
        let s := infraredScale D.shell j
        let g := D.oldUnitPair H
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 → ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ x m : ℝ,
          (∑' a, wickJoinedNormAt (Q.term a) κ b s) ≤ ENNReal.ofReal x →
          (∑' a : {a : Q.Ix // Q.initialR a = true}, wickJoinedNormAt (Q.term a.val) κ b s) ≤
            ENNReal.ofReal m →
          let O := (Q.map (JetKernel.normalize ζ)).contract (D.pair H)
          let U := JetKernelOneStepCanonicalSelfIndex × Q.Ix
          let K (a : U) := D.rem (j + 1) (O.term (.inr (.inl a)))
          let t := infraredScale D.shell (j + 1)
          (∑' a, wickJoinedNormAt (K a) κ b t) ≤ ENNReal.ofReal (C * (Real.sqrt cΓ / b) ^ 2 * x) ∧
          (∑' a : {a : U // O.initialR (.inr (.inl a)) = true}, wickJoinedNormAt (K a.val) κ b t) ≤
            ENNReal.ofReal (C * (Real.sqrt cΓ / b) ^ 2 * m) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  have hJs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  refine ⟨C * (4 * jetKernelOneStepSelfConstant), by positivity, ?_⟩
  intro j H Q hvalid c₁ cΓ b hb s g S ζ hζ hz hreserve x m hQ htag O U K t
  let V (a : U) := O.term (.inr (.inl a))
  let P (a : U) := (wickJoinedReweight (V a) κ s).pretrimNorm κ b s
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hterm (a : U) : V a = (JetKernel.oneStepCanonicalSelf g a.1 (Q.term a.2)).normalize ζ := by
    have he := Q.contract_fieldUnits g ζ hζ (.inr (.inl a))
    rw [D.rescale_oldUnitPair H hζ] at he
    exact he
  have hsum (i : Q.Ix) : (∑' d, P (d, i)) ≤ ENNReal.ofReal L * wickJoinedNormAt (Q.term i) κ b s := by
    have hfin := (ENNReal.le_tsum i).trans_lt (hQ.trans_lt ENNReal.ofReal_lt_top)
    dsimp only [P]
    simp_rw [hterm]
    exact wickJoined_canonical_self_pretrim_estimate_of_finite S (zero_lt_one.trans_le hb)
      hκ.le ζ hz hreserve _ hfin
  have hp : (∑' a, P a) ≤ ENNReal.ofReal (L * x) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    refine (ENNReal.tsum_le_tsum hsum).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hQ _
  let e : (JetKernelOneStepCanonicalSelfIndex × {i : Q.Ix // Q.initialR i = true}) ≃
      {a : U // O.initialR (.inr (.inl a)) = true} :=
    ⟨fun a => ⟨(a.1, a.2.val), a.2.property⟩,
      fun a => (a.val.1, ⟨a.val.2, a.property⟩), fun _ => rfl, fun _ => rfl⟩
  let J := {i : Q.Ix // Q.initialR i = true}
  let F (a : JetKernelOneStepCanonicalSelfIndex × J) := P (a.1, a.2.val)
  have hf : (∑' a, F a) ≤ ENNReal.ofReal (L * m) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    have hg (i : J) : (∑' d, F (d, i)) ≤ ENNReal.ofReal L * wickJoinedNormAt (Q.term i.val) κ b s :=
      hsum i.val
    refine (ENNReal.tsum_le_tsum hg).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right htag _
  have hpt : (∑' a : {a : U // O.initialR (.inr (.inl a)) = true}, P a.val) ≤ ENNReal.ofReal (L * m) :=
    (e.tsum_eq (fun a => P a.val)).symm.le.trans hf
  obtain ⟨_, _, h⟩ := htrim b hb j hvalid V _ hp
  obtain ⟨_, _, ht⟩ := htrim b hb j hvalid
    (fun a : {a : U // O.initialR (.inr (.inl a)) = true} => V a.val) _ hpt
  exact ⟨h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [L]; ring)),
    ht.trans_eq (congrArg ENNReal.ofReal (by dsimp only [L]; ring))⟩

end TiltedIsing.Impl.RG.Packet3
