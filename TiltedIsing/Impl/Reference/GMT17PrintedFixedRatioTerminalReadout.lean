-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReadoutFibreSum
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.RG.CoefficientRgOrdinarySignedBetaRoot
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # The signed readout of an assembled fast contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The terminal raw contractions have finite ordinary norm on the
outgoing scale. Both sides use their joined input masses and the same
line control. The mark uses the actual mixed branch estimate. -/
theorem printedFixedRatioTerminal_norm_finiteness_of_joined
    (D : InfraredShellData) (l : ℕ) {g : JetKernelOneStepPairingData chartCellFermi}
    {κ b c₁ cΓ x m : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I J : Type} (C P : I → JetKernel chartCellFermi) (M : J → JetKernel chartCellFermi)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hSides : (∑' i, wickJoinedNormAt (C i) κ b (infraredScale D l)) +
      (∑' i, wickJoinedNormAt (P i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x)
    (hM : (∑' m, wickJoinedNormAt (M m) κ b (infraredScale D l)) ≤ ENNReal.ofReal m) :
    let t := infraredScale D (l + 1)
    (∑' i, (printedFixedRatioTerminalFast g C i).normAt κ b t) < ⊤ ∧
    (∑' i, (printedFixedRatioTerminalFast g P i).normAt κ b t) < ⊤ ∧
    (∀ i, (printedFixedRatioTerminalMarks g C P M i).FiniteAt κ b t) := by
  intro t
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hout (K : I → JetKernel chartCellFermi)
      (hK : (∑' i, wickJoinedNormAt (K i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x) :
      (∑' i, (printedFixedRatioTerminalFast g K i).normAt κ b t) < ⊤ := by
    let R : KernelRoots chartCellFermi := ⟨I, K, fun _ => false⟩
    have H := normalizedFast_receivingNorm_le D l R g S hκ hb 1 one_ne_zero hOne hres hx hsmall hK
    have he : printedFixedRatioTerminalFast g K =
        fun i : PrintedFastIx I => ((R.contract g).term (.inr i)).normalize 1 := by
      funext i
      cases i <;> rfl
    rw [he]
    exact H.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hout C (le_self_add.trans hSides), hout P (le_add_self.trans hSides), ?_⟩
  let s := infraredScale D l
  let U (i : JetKernelOneStepCanonicalSelfIndex × J) :=
    (JetKernel.oneStepCanonicalSelf g i.1 (M i.2)).normalize 1
  let V := preparedParentMixedBranchTerm g C P M 1
  have hU := (mixedMark_self_joinedPretrim_le S hκ hb 1 hOne hres M hM).trans_lt ENNReal.ofReal_lt_top
  have hV := (preparedParentMixedBranch_joinedPretrim_le S hκ hb 1 one_ne_zero hres C P M hx hm
    hsmall hSides hM).trans_lt ENNReal.ofReal_lt_top
  have hs : 0 < s := S.scale_pos
  have ht : t = s / 2 := infraredScale_succ D l
  have H (K : JetKernel chartCellFermi) (h : (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤) :
      K.FiniteAt κ b t := by
    rw [ht]
    exact ((wickNormAt_le_joinedNormAt _ _ _ _ hκ (half_pos hs).le).trans
      (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ hs)).trans_lt h
  intro i
  rcases i with i | i
  · exact H (U i) ((ENNReal.le_tsum (f := fun v => (wickJoinedReweight (U v) κ s).pretrimNorm κ b s) i).trans_lt hU)
  · exact H (V i) ((ENNReal.le_tsum (f := fun v => (wickJoinedReweight (V v) κ s).pretrimNorm κ b s) i).trans_lt hV)

/-- Group signed kernel fibres after taking an actual local readout.
Absolute kernel norms justify both ordinary series. The scalar mark
majorant is supplied for the chosen readout, so the scalar and raw
quartic can have different activity powers. -/
theorem PrintedFixedRatioSignedFibre.readout_sub_le_of_norms {I J : Type}
    {C P : I → JetKernel chartCellFermi} {M : J → JetKernel chartCellFermi}
    (F : PrintedFixedRatioSignedFibre C P M)
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ) (hb : 1 ≤ Q.ρ)
    (hC : (∑' i, (C i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (hP : (∑' i, (P i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (hM : ∀ m, (M m).FiniteAt Q.κ Q.ρ Q.s)
    (φ : JetFlowLocalVector →L[ℂ] ℂ) (B : ℝ) (hB : 0 ≤ B) :
    let read (K : JetKernel chartCellFermi) := φ (jetFlowLocalEncode (K.localReadout Q.s))
    (∑' m, ‖read (M m)‖ₑ) ≤ ENNReal.ofReal B →
    (∑' m, read (M m)) = read (JetKernel.tsum P) - read (JetKernel.tsum C) ∧
      ‖read (JetKernel.tsum P) - read (JetKernel.tsum C)‖ ≤ B := by
  intro read hBnd
  let X := JetKernelFiniteInputSpace chartCellFermi Q
  let C' (i : I) : X :=
    ⟨C i, (ENNReal.le_tsum (f := fun v => (C v).normAt Q.κ Q.ρ Q.s) i).trans_lt hC⟩
  let P' (i : I) : X :=
    ⟨P i, (ENNReal.le_tsum (f := fun v => (P v).normAt Q.κ Q.ρ Q.s) i).trans_lt hP⟩
  let M' (m : J) : X := ⟨M m, hM m⟩
  let val : X →+ JetKernel chartCellFermi := ⟨⟨fun K => K.val, rfl⟩, fun _ _ => rfl⟩
  let L : X →ₗ[ℂ] ℂ := φ.toLinearMap.comp (jetKernelReadoutLinear chartCellFermi Q hκ)
  letI fin (i : I) : Finite {m : J // F.forget m = i} := F.finite i
  letI ft (i : I) : Fintype {m : J // F.forget m = i} := Fintype.ofFinite _
  have hFib (i : I) : ∑ m : {m : J // F.forget m = i}, M' m.val = P' i - C' i := by
    apply Subtype.ext
    change val (∑ m : {m : J // F.forget m = i}, M' m.val) = P i - C i
    rw [map_sum]
    exact F.sum_eq i
  have hRead (i : I) : ∑ m : {m : J // F.forget m = i}, read (M m.val) = read (P i) - read (C i) := by
    change ∑ m : {m : J // F.forget m = i}, L (M' m.val) = L (P' i) - L (C' i)
    rw [← map_sum, hFib, map_sub]
  have hs (K : I → JetKernel chartCellFermi)
      (h : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤) :
      Summable (fun i => read (K i)) ∧ (∑' i, read (K i)) = read (JetKernel.tsum K) := by
    obtain ⟨hNorm, hSum⟩ := signedLocalReadout_tsum_of_normAt K Q.κ Q.ρ Q.s hκ hb Q.scale_pos h
    exact ⟨φ.summable hNorm.of_norm, (φ.map_tsum hNorm.of_norm).symm.trans (congrArg φ hSum)⟩
  obtain ⟨hSC, heC⟩ := hs C hC
  obtain ⟨hSP, heP⟩ := hs P hP
  have H := printedFixedRatio_readout_sub_le_of_signedFibres F.forget
    (read ∘ C) (read ∘ P) (read ∘ M) B hB hSC hSP hBnd hRead
  simpa only [Function.comp_apply, heC, heP] using H

end TiltedIsing.Impl.Reference.GMT17Printed
