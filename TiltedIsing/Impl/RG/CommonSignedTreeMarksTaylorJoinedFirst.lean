-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorJoinedStep

import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import Mathlib.Tactic

/-! # The ordinary Taylor joined remainder at the initial shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- At unit incoming ratio the initial-shell prepared family is the
old-unit family itself. This keeps all actual carry and contraction addresses. -/
theorem KernelChart.taylorRootInput_unit_eq_oldUnitInput (D : KernelChart)
    (H : Hist 0) (R : KernelRoots D.p) (hz : KernelChart.z H = 0) :
    D.rootInput H R = D.oldUnitRootInput H R := by
  have e := D.rootInput_eq_oldUnitMap H R (by simp [hz])
  have e₁ : JetKernel.normalize (p := D.p) 1 = id := by
    funext K
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  rw [e, hz, add_zero, e₁]
  rfl

/-- From the joined activity of the actual prepared endpoint, the first
fixed Taylor remainder has joined mass proportional to that activity.
The sampler is applied to every canonical output term separately. -/
theorem KernelChart.taylorFirst_joinedRemainderMass_of_prepared
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
        ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ), (h 0).2 = 0 →
          @JetSamplingKernel.Valid D.sampler D.shell 1 →
          ∀ {c₁ cΓ b : ℝ}, 1 ≤ b →
          let H : Hist 0 := fun i => h i.val
          let s := infraredScale D.shell 0
          JetKernelTreeShellControl (D.pair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
          let U := D.rootInput H (D.initialRoots V)
          (∑' a, wickJoinedNormAt (U.term a) κ b s) ≤ ENNReal.ofReal x →
          let R := (D.rootOut V h 0).map (D.rem 1)
          let t := infraredScale D.shell 1
          (∑' a, wickJoinedNormAt (R.term a) κ b t) ≤ ENNReal.ofReal (C * x) := by
  obtain ⟨cb, hcb, hbranch⟩ := D.taylorPreparedBranch_joinedMass_of_joined hD
  obtain ⟨cs, hcs, hself⟩ := D.taylorPreparedSelf_joinedMass_of_joined hD
  obtain ⟨cr, hcr, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨min cb (min cs cr), lt_min hcb (lt_min hcs hcr), fun κ hκ hk => ?_⟩
  obtain ⟨Cb, hCb, hbranch⟩ := hbranch κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨Cs, hCs, hself⟩ := hself κ hκ ((hk.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨Cr, hCr, htrim⟩ := htrim κ hκ ((hk.trans (min_le_right _ _)).trans (min_le_right _ _))
  refine ⟨Cr * 2 + Cs + Cb, by positivity, ?_⟩
  intro V h hz hvalid c₁ cΓ b hb H s S hreserve x hx hsmall U hU R t
  let ζ := 1 + KernelChart.z H
  have hzH : KernelChart.z H = 0 := hz
  have hz₁ : ζ = 1 := by simp [ζ, hzH]
  have hζ : ζ ≠ 0 := hz₁ ▸ one_ne_zero
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by rw [hz₁]; norm_num
  have hreserve' : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    simpa only [hz₁, norm_one, mul_one] using hreserve
  have hg : D.oldUnitPair H = D.pair H := by simp [KernelChart.oldUnitPair, rescalePairing, hzH]
  let P : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ := hg.symm ▸ S
  let Q := D.oldUnitRootInput H (D.initialRoots V)
  have hQ : Q = U := (D.taylorRootInput_unit_eq_oldUnitInput H (D.initialRoots V) hzH).symm
  have hM : (∑' a, wickJoinedNormAt (Q.term a) κ b s) ≤ ENNReal.ofReal x := hQ.symm ▸ hU
  have htag : (∑' a : {a : Q.Ix // Q.initialR a = true}, wickJoinedNormAt (Q.term a.val) κ b s) ≤
      ENNReal.ofReal x := (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hM
  let A := Q.map (JetKernel.normalize ζ)
  have hA : A = U := (D.rootInput_eq_oldUnitMap H (D.initialRoots V) hζ).symm
  let O := A.contract (D.pair H)
  have hO : O = D.rootOut V h 0 := congrArg (fun q => q.contract (D.pair H)) hA
  let G (a : O.Ix) := wickJoinedNormAt (D.rem 1 (O.term a)) κ b t
  have hC : (∑' a : A.Ix, G (.inl a)) ≤ ENNReal.ofReal (Cr * (2 * x)) := by
    have he (a : A.Ix) : (wickJoinedReweight (A.term a) κ s).pretrimNorm κ b s ≤
        2 * wickJoinedNormAt (A.term a) κ b s := by
      rw [← wickJoinedReweight_normAt _ _ _ _ S.scale_pos.le]
      exact (wickJoinedReweight (A.term a) κ s).pretrimNorm_le_twice_normAt κ b s
        (zero_lt_one.trans_le hb) S.scale_pos
    have ha : (∑' a, wickJoinedNormAt (A.term a) κ b s) ≤ ENNReal.ofReal x := hA.symm ▸ hU
    have hc : (∑' a : A.Ix, (wickJoinedReweight (A.term a) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (2 * x) := by
      refine (ENNReal.tsum_le_tsum he).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right ha _
    exact (htrim b hb 0 hvalid A.term _ hc).2.2
  have hS := (hself H Q hvalid hb P hζ hz' hreserve' x x hM htag).1
  have hB := (hbranch H Q hvalid hb P hζ hreserve' x x hx hx hsmall hM htag).1
  have hτ : (Real.sqrt cΓ / b) ^ 2 ≤ 1 := by
    have ht : Real.sqrt cΓ / b ≤ 1 := by
      linarith [show 0 ≤ 1 / Real.sqrt (2 : ℝ) by positivity]
    exact pow_le_one₀ (by positivity) ht
  have hRatio : Cb * (c₁ / cΓ) * x ^ 2 ≤ Cb * x := by
    calc
      _ = (Cb * x) * ((c₁ / cΓ) * x) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  have hself' : Cs * (Real.sqrt cΓ / b) ^ 2 * x ≤ Cs * x := by
    nlinarith only [mul_le_mul_of_nonneg_left hτ (mul_nonneg hCs.le hx)]
  let I := A.Ix
  let J := JetKernelOneStepCanonicalSelfIndex × I
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)
  have htail : (∑' a : I ⊕ J ⊕ B, G a) ≤ ENNReal.ofReal ((Cr * (2 * x) + Cs * x) + Cb * x) := by
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ Cr * (2 * x) + Cs * x) (by positivity : 0 ≤ Cb * x),
      ENNReal.ofReal_add (by positivity : 0 ≤ Cr * (2 * x)) (by positivity : 0 ≤ Cs * x)]
    refine (taylor_tsum_three (fun a : I ⊕ J ⊕ B => G a)).le.trans ?_
    rw [← add_assoc]
    exact add_le_add (add_le_add hC (hS.trans (ENNReal.ofReal_le_ofReal hself')))
      (hB.trans (ENNReal.ofReal_le_ofReal hRatio))
  have hsum : (∑' a, G a) ≤ ENNReal.ofReal ((Cr * 2 + Cs + Cb) * x) :=
    htail.trans_eq (congrArg ENNReal.ofReal (by ring))
  change (∑' a, wickJoinedNormAt (((D.rootOut V h 0).map (D.rem 1)).term a) κ b t) ≤ _
  rw [← hO]
  exact hsum

end TiltedIsing.Impl.RG.Packet3
