-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.LabelledContacts
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticTrim
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import all TiltedIsing.Impl.Reference.ContinuumPinnedPair
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Tactic

/-! # Exact zero-transfer readout of the trimmed source rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- In a neutral coordinate, the signed restoration of a pinned row has
one Haar area factor. This applies with a retained periodic source slot,
whose zero-transfer test is the constant one. -/
theorem nativeSuccessorPairedJetCoord_eq_area_mul_pinned
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (u : Finset (Fin (4 * irDim c L))) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
      (fun i => (dirs i).map ![(1,0),(0,1)])
    (∀ (y : Fin f → ℝ × ℝ) v, test (fun i => y i + v) = test y) →
    nativeSuccessorPairedJetCoord c L T a u β dirs U = (T : ℂ)^2 *
      ∫ᵛ y, test (y ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  intro test hShift
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let F (y : X) := test (y ∘ Sum.inl)
  obtain ⟨hm,K,hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
  have hF : Measurable F := hm.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m))
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = _
  rw [referenceUV_restoreCoefficient_complexPair T U F hF K (fun x => hK (x ∘ Sum.inl))]
  have hVal (y : X) (v : ReferenceUVSquareTorus T) :
      F (referenceUV_restoreLift T (v,y)) * referenceUV_liftSign
        (referenceUV_restoreLiftImages T (v,y)) = F y := by
    let img := referenceUV_restoreLiftImages T (v,y)
    let w := referenceUV_squareCellLift T v
    have hpos (l : Fin f) :
        referenceUV_restoreLift T (v,y) (.inl l) =
          y (.inl l) + w + referenceUV_imageDisplacement T (img (.inl l)) :=
      referenceUV_restoreLift_apply_eq_add_image T (v,y) (.inl l)
    have hWord : F (referenceUV_restoreLift T (v,y)) =
        referenceUV_liftSign img * test (fun l => y (.inl l) + w) := by
      unfold F
      change test (fun l => referenceUV_restoreLift T (v,y) (.inl l)) = _
      simp_rw [hpos]
      dsimp only [test, nativeOrdinaryLabelledRetainedRead]
      simp_rw [nativeOrdinaryOccurrenceJet_add_image c L T (Fact.out : 0 < T),
        AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
      rfl
    rw [hWord, hShift]
    change (referenceUV_liftSign img * F y) * referenceUV_liftSign img = F y
    rcases referenceUV_wrapSign_one_or_neg_one img with h | h <;> simp [h]
  simp_rw [hVal]
  have hI (y : X) : (∫ _ : ReferenceUVSquareTorus T, F y) = (T : ℂ)^2 * F y := by
    simp only [integral_const, measureReal_def, referenceUV_squareTorus_haarArea T Fact.out,
      ENNReal.toReal_ofReal (sq_nonneg T), Complex.real_smul, Complex.ofReal_pow]
  simp_rw [hI]
  let M := U.variation
  let d := ComplexMeasure.rnDeriv U M
  have hd : Integrable d M := ComplexMeasure.integrable_rnDeriv U M
  have hU : M.withDensityᵥ d = U := complex_withDensity_rnDeriv_variation U
  rw [← hU, referenceUV_pair_withDensityᵥ M d hd F hF K (fun x => hK (x ∘ Sum.inl)),
    referenceUV_pair_withDensityᵥ M d hd _ (hF.const_mul _) (‖(T : ℂ)^2‖ * K)
      (fun x => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hK (x ∘ Sum.inl)) (norm_nonneg _))),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

/-- Exact single-row first-order Taylor subtraction after Haar restoration.
The parent, contact and derivative branches use the same restored
normalization. The pin can be a fermion in a quartic row or the source
in a one-source bilinear. -/
theorem nativeSuccessorCoord_firstTrim
    {f m : ℕ} (c L T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (a : ℂ) (β : Fin f → Bool × Bool) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hMass : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂U.variation) < ⊤) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    let δ (i : Fin f × Fin 2) (l : Fin f) : List (Fin 2) := if l = i.1 then [i.2] else []
    ∃ h : ℂ, ∃ V : Fin f × Fin 2 → VectorMeasure X ℂ,
      (∀ i, (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y)
        ∂(V i).variation) ≤
        ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ)) *
          ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂U.variation) ∧
      ∀ u : Finset (Fin (4 * irDim c L)),
        (∀ d : Fin f → List (Fin 2),
          let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
            (fun l => (d l).map ![(1,0),(0,1)])
          ∀ (x : Fin f → ℝ × ℝ) v, test (fun l => x l + v) = test x) →
        nativeSuccessorPairedJetCoord c L T a u β (fun _ => []) U -
          nativeSuccessorPairedJetCoord c L T a u β (fun _ => []) (VectorMeasure.dirac (0 : X) h) =
            ∑ i, nativeSuccessorPairedJetCoord c L T a u β (δ i) (V i) := by
  classical
  intro X δ
  obtain ⟨h,V,hV,_,H⟩ := nativeRetainedRead_finiteTrim_atPin c L T κ hκ a β pin U hMass
  refine ⟨h,V,hV, ?_⟩
  letI contactFinite : IsFiniteMeasure (VectorMeasure.dirac (0 : X) h).variation := by
    constructor
    rw [VectorMeasure.variation_dirac]
    simp
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  letI rowFinite (i : Fin f × Fin 2) : IsFiniteMeasure (V i).variation := by
    constructor
    have h1 (y : X) : 1 ≤ referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) :=
      referenceUV_torusSteinerWeight_one_le (T/2) κ hκ.le _
    have h2 : (V i).variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂(V i).variation := by
      simpa only [lintegral_one] using lintegral_mono (μ := (V i).variation) h1
    exact (h2.trans (hV i)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)
  intro u hTranslate
  rw [nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β _ U (hTranslate _),
    nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β _ _ (hTranslate _)]
  simp_rw [nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β _ _ (hTranslate _)]
  rw [← mul_sub, ← Finset.mul_sum]
  congr 1
  have H' := H ((basis _).coord u)
  dsimp only at H'
  simp only [nativeOrdinaryLabelledRetainedRead, δ, apply_ite, List.map_cons, List.map_nil,
    VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  simp_rw [nativeOrdinaryOccurrenceJet_nil]
  have hshift (x : X) :
      nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (fun i => x (.inl i) - x pin) =
        nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (x ∘ Sum.inl) := by
    simpa only [nativeOrdinaryLabelledRetainedRead, List.map_nil, nativeOrdinaryOccurrenceJet_nil,
      nativeCenteredRetainedRead, sub_eq_add_neg, Function.comp_apply] using
        hTranslate (fun _ => []) (x ∘ Sum.inl) (-x pin)
  change ((∫ᵛ x, nativeCenteredRetainedRead c L T a ((basis _).coord u) f β
    (fun i => x (.inl i) - x pin) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) - _) = _ at H'
  simp_rw [hshift] at H'
  exact H'

end TiltedIsing.Impl.Reference.Packet7R1
