-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputTestedShellError
import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellParity
import TiltedIsing.Impl.RG.ReferencePlanarActualArityBudget
import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore

/-! # Weighted variation of the common-input shell error -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The residual block sum controls weighted variation of the actual
signed shell error at a fixed exterior word. -/
theorem nativeUVC3PinnedInputShellIncrement_variationError_le (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ {r d : ℕ} [Nonempty (Fin r)] (a L : ℝ) [Fact (0 < L)] (ha : 0 < a) (hL : 0 < L), 1 ≤ L →
    ∀ (top : NativeUVC3TopDilation) (M h : ℕ), h < M → ∀ (δ' : ℝ), 0 ≤ δ' → δ' ≤ δ →
    ∀ (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin 0),
    let A := referenceUV_incomingFamilies (r := r) (q := 0)
    (∀ (S : A) (i : S.val) (β : Fin i.val.2.val → Bool × Bool),
      let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
      ∀ (hp : 0 < i.val.2.val + layout.sourceOrder i), Even i.val.2.val →
      (∫⁻ x, referencePlanar_steinerWeight (δ'+c/2) x ∂
        (nativeUVC3TopPlaneCoefficient (r := layout.couplingOrder i) top a (h+1) M
          (Fin.elim0 ∘ layout.sourceLabels i) β (finSumFinEquiv.symm ⟨0, hp⟩)).variation) < ⊤) →
    let P l := nativeUVC3TopPlaneCoefficient (r := r) top a l M Fin.elim0 α j
    let W := nativeUVC3PinnedWrappedPlaneInputs L a top (h+1) M
    let T := nativeUVC3PinnedInputShellIncrement (r := r) L hL M h W Fin.elim0 u α j
    (∫⁻ x, referenceUV_torusSteinerWeight L δ' x ∂
      (T - referenceUV_wrappedCoefficientReanchor L j (P h - P (h+1))).variation) ≤
      ∑ S ∈ A.attach, nativeUVC3PlanarResidualBlockBudget a top M h S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        u α (δ'+c/2) (10800 * (2 : ℝ)^(h+1))
        (ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))) (ENNReal.ofReal (B * Real.exp (-c*√(L/4)))) := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, H⟩ :=
    nativeUVC3PinnedInputShellBlock_testedError_le cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
  intro r d _ a L _ ha hL hside top M h hM δ' hδ' hsmall u α j A hmass P W T
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  rcases Nat.even_or_odd u.card with hu | hu
  swap
  · have ht := nativeUVC3PinnedInputShellIncrement_eq_zero_of_odd (r := r) L hL M h W Fin.elim0 u hu α j
    have hp (l : ℕ) (hl : l ≤ M) : P l = 0 :=
      nativeUVC3TopPlaneCoefficient_eq_zero_of_odd hu a ha top l M hl Fin.elim0 α j
    change (∫⁻ x, referenceUV_torusSteinerWeight L δ' x ∂(T - wrap (P h - P (h+1))).variation) ≤ _
    rw [show T = 0 from ht, hp h (by omega), hp (h+1) (by omega), sub_zero, map_zero, sub_zero,
      VectorMeasure.variation_zero, lintegral_zero_measure]
    exact zero_le
  haveI : Nonempty (Fin u.card ⊕ Fin 0) := ⟨j⟩
  haveI : IsFiniteMeasure (P h).variation := topPlaneCoefficient_finiteVariation a ha top h M hM.le _ _ _
  haveI : IsFiniteMeasure (P (h+1)).variation :=
    topPlaneCoefficient_finiteVariation a ha top (h+1) M (by omega) _ _ _
  haveI : IsFiniteMeasure (P h - P (h+1)).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  haveI : IsFiniteMeasure (wrap (P h - P (h+1))).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j _)
  haveI : IsFiniteMeasure T.variation := by
    have hT := nativeUVC3PinnedInputShellIncrement_eq_blockDifferences (r := r) L hL M h W Fin.elim0 u α j
    let I := referenceUV_incomingFamilies (r := r) (q := 0)
    let block (l : ℤ) (S : I) :=
      let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
      let ι := (Fintype.equivFin S.val).symm
      nativeUVC3PinnedInputShellBlock L hL (M+1) l (h+1 : ℕ) S.val layout u α
        (fun β i => W (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i))
    change T = ∑ S ∈ I.attach, ((L : ℂ)^2)⁻¹ • wrap (block h S - block (h+1 : ℕ) S) at hT
    unfold T at hT ⊢
    rw [hT]
    refine finiteVariation_sum _ _ (fun S _ => ?_)
    rw [VectorMeasure.variation_smul]
    have hf (l : ℤ) : IsFiniteMeasure (block l S).variation := nativeUVC3PinnedInputShellBlock_finiteVariation L hL
      (M+1) l (h+1 : ℕ) S.val _ u α _
      (fun β i => nativeUVC3PinnedWrappedPlaneInputs_finite L a ha top (h+1) M (by omega) _ _ _ _ _)
    haveI := hf h
    haveI := hf (h+1 : ℕ)
    haveI : IsFiniteMeasure (block h S - block (h+1 : ℕ) S).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    haveI : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor L j
        (block h S - block (h+1 : ℕ) S)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j _)
    exact Measure.smul_finite _ enorm_ne_top
  let Δ := T - wrap (P h - P (h+1))
  haveI : IsFiniteMeasure Δ.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  letI : Fact (0 < (1 : ℝ)*L) := ⟨by simpa only [one_mul] using hL⟩
  suffices HΔ : (∫⁻ x, referenceUV_torusSteinerWeight ((1 : ℝ)*L) δ' (fun i => (1 : ℝ) • x i)
      ∂Δ.variation) ≤ _ by
    simpa only [one_mul, one_smul] using HΔ
  apply referencePlanar_scaledTorusVariation_le_of_complexTests L 1 δ' Δ
  intro F hF hFw
  have hFw' (x) : ‖F x‖ₑ ≤ referenceUV_torusSteinerWeight L δ' x := by
    simpa only [one_mul, one_smul] using hFw x
  obtain ⟨K, hK, hKb⟩ := referencePlanar_torusSteinerWeight_bounded
    (I := Fin u.card ⊕ Fin 0) L δ'
  have hFb x : ‖F x‖ ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [ofReal_norm]
    exact (hFw' x).trans (hKb _)
  have hb := nativeUVC3PinnedInputShellIncrement_enorm_testedError_le_blockSum (r := r)
    a L ha hL top M h hM u hu α j F hF K hFb
  dsimp only at hb
  refine hb.trans (Finset.sum_le_sum fun S _ => ?_)
  exact H a L ha hL hside top M h hM δ' hδ' hsmall S.val
    (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
    (referencePlanar_p115_fullIncomingFamily_nonempty (referenceUV_incomingFamily_full S))
    u hu α j F hF K hFb hFw' (hmass S)

end TiltedIsing.Impl.Reference
