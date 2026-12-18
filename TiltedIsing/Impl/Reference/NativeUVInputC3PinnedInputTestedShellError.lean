-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlaneShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputTestedBlockSum
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor

/-! # Tested common-input shell error and its signed block contributions -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The tested unit-shell error on the actual wrapped plane children is
bounded by the sum of the tested common-input block errors. -/
theorem nativeUVC3PinnedInputShellIncrement_enorm_testedError_le_blockSum
    {r d : ℕ} [Nonempty (Fin r)] (a L : ℝ) [Fact (0 < L)] (ha : 0 < a) (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h < M)
    (u : Finset (Fin (2*d))) (hu : Even u.card) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin 0)
    (F : ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hFb : ∀ x, ‖F x‖ ≤ C) :
    let A := referenceUV_incomingFamilies (r := r) (q := 0)
    let P l := nativeUVC3TopPlaneCoefficient (r := r) top a l M Fin.elim0 α j
    let K := nativeUVC3PinnedWrappedPlaneInputs L a top (h+1) M
    let block (l : ℤ) (S : A) :=
      let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
      let ι := (Fintype.equivFin S.val).symm
      nativeUVC3PinnedInputShellBlock L hL (M+1) l (h+1 : ℕ) S.val layout u α
        (fun β i => K (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i))
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    let T := nativeUVC3PinnedInputShellIncrement (r := r) L hL M h K Fin.elim0 u α j
    ‖∫ᵛ x, F x ∂[mul; T - wrap (P h - P (h+1))]‖ₑ ≤
      ∑ S ∈ A.attach, ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[mul; wrap (block h S - block (h+1 : ℕ) S)]) -
        nativeUVC3PlanarShellBlockReadout a top M h S.val
          (by
            let i := Classical.choice (inferInstance : Nonempty (Fin r))
            have hc := referenceUV_incomingBlocks_filter_card_eq_one S.val
              (referenceUV_incomingFamily_full S) i
            have hf : (S.val.filter (fun B => i ∈ B.1.val)).Nonempty :=
              Finset.card_pos.mp (hc.symm ▸ Nat.zero_lt_one)
            exact hf.mono (Finset.filter_subset _ _))
          (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
          u α j L F hF C hFb‖ₑ := by
  classical
  intro A P K block wrap mul T
  have hK := nativeUVC3PinnedWrappedPlaneInputs_finite L a ha top (h+1) M (by omega)
  have hT := nativeUVC3PinnedInputShellIncrement_eq_blockDifferences (r := r) L hL M h K Fin.elim0 u α j
  dsimp only at hT
  let Δ (S : A) := block h S - block (h+1 : ℕ) S
  have hT' : T = ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • wrap (Δ S) := hT
  have hfixed : wrap T = T := by
    rw [hT']
    simp only [wrap, map_sum, referenceUV_wrappedCoefficientReanchor_smul,
      referenceUV_wrappedCoefficientReanchor_comp_of_even L hu]
  have hfin (S : A) (l : ℤ) : IsFiniteMeasure (block l S).variation :=
    nativeUVC3PinnedInputShellBlock_finiteVariation L hL (M+1) l (h+1 : ℕ)
      S.val _ u α _ (fun β i => hK _ _ _ _ _)
  have hΔ (S : A) : IsFiniteMeasure (Δ S).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hwrapΔ (S : A) : IsFiniteMeasure (wrap (Δ S)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j (Δ S))
  have : IsFiniteMeasure T.variation := by
    rw [hT']
    refine finiteVariation_sum _ _ fun S _ => ?_
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hP (l : ℕ) (hl : l ≤ M) : IsFiniteMeasure (P l).variation :=
    topPlaneCoefficient_finiteVariation a ha top l M hl Fin.elim0 α j
  have : IsFiniteMeasure (P h).variation := hP h (by omega)
  have : IsFiniteMeasure (P (h+1)).variation := hP (h+1) (by omega)
  have : IsFiniteMeasure (P h - P (h+1)).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (wrap (P h - P (h+1))).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j _)
  have hIt : T.Integrable F := Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hFb)
  have hIp : (wrap (P h - P (h+1))).Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hFb)
  have ht := nativeUVC3PinnedInputShellIncrement_wrappedPair_eq_sum (r := r) L hL M h K hK
    Fin.elim0 u α j L F hF C hFb
  have hp := nativeUVC3TopPlaneCoefficientDifference_wrappedPair_eq_blockSum (r := r) a ha top M h hM
    u α j L F hF C hFb
  dsimp only at ht hp
  have ht' : (∫ᵛ x, F x ∂[mul; T]) = ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ *
        (∫ᵛ x, F x ∂[mul; wrap (Δ S)]) := by
    simp only [referenceUV_wrappedCoefficientReanchor_comp_of_even L hu] at ht
    change (∫ᵛ x, F x ∂[mul; wrap T]) = _ at ht
    rw [hfixed] at ht
    exact ht
  rw [VectorMeasure.integral_sub_vectorMeasure hIt hIp, ht', hp, ← Finset.sum_sub_distrib]
  exact enorm_sum_le _ _

end TiltedIsing.Impl.Reference
