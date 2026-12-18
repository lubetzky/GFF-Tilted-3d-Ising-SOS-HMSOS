-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedNeutralWord
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import Mathlib.MeasureTheory.Integral.Prod
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing

/-! # Momentum support of the signed finite-window auxiliary seed -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem cell_integral_eq_zero_of_translation
    (B : ℝ) [Fact (0 < B)] (F : ℝ × ℝ → ℂ) (hF : Measurable F)
    (hK : ∃ K : ℝ, ∀ x, ‖F x‖ ≤ K)
    (hPeriodic : ∀ x k, F (x + referenceUV_imageDisplacement B k) = F x)
    (z : ℝ × ℝ) (χ : ℂ) (hχ : χ ≠ 1)
    (hShift : ∀ x, F (x + z) = χ * F x) :
    (∫ y in Ioc (-(B/2)) (B/2), ∫ t in Ioc (-(B/2)) (B/2), F (y,t)) = 0 := by
  let T := ReferenceUVSquareTorus B
  let G (t : T) := F (referenceUV_squareCellLift B t)
  let q := referenceUV_toSquareTorus B z
  have hAdd (x y : ℝ × ℝ) : referenceUV_toSquareTorus B (x+y) =
      referenceUV_toSquareTorus B x + referenceUV_toSquareTorus B y :=
    Prod.ext (AddCircle.coe_add B x.1 y.1) (AddCircle.coe_add B x.2 y.2)
  have hG (t : T) : G (t+q) = χ * G t := by
    have hq : referenceUV_toSquareTorus B (referenceUV_squareCellLift B t + z) =
        referenceUV_toSquareTorus B (referenceUV_squareCellLift B (t+q)) := by
      rw [hAdd, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient]
    have hImage := referenceUV_add_image_of_quotient_eq B
      (referenceUV_squareCellLift B t + z) (referenceUV_squareCellLift B (t+q)) hq.symm
    change F (referenceUV_squareCellLift B (t+q)) = _
    rw [hImage, hPeriodic, hShift]
  haveI : (volume : Measure T).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle B)).prod volume).IsAddRightInvariant
    infer_instance
  have hz := integral_add_right_eq_self (μ := (volume : Measure T)) G q
  rw [show (fun t => G (t+q)) = fun t => χ * G t from funext hG, integral_const_mul] at hz
  have hZero : (∫ t, G t) = 0 := by
    apply (mul_eq_zero.mp (show (χ-1) * (∫ t, G t) = 0 by rw [sub_mul, one_mul, hz, sub_self])).resolve_left
    exact sub_ne_zero.mpr hχ
  let I := Ioc (-(B/2)) (B/2)
  let μ := (volume : Measure ℝ).restrict I
  have hBall : Metric.closedBall (0 : ℝ × ℝ) (B/2) =
      Icc (-(B/2)) (B/2) ×ˢ Icc (-(B/2)) (B/2) := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← closedBall_prod_same,
      Real.closedBall_eq_Icc, zero_sub, zero_add]
  have hMeasure : (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (B/2)) = μ.prod μ := by
    rw [hBall]
    change ((volume : Measure ℝ).prod volume).restrict _ = _
    rw [← Measure.prod_restrict, ← restrict_Ioc_eq_restrict_Icc]
  haveI : IsFiniteMeasure μ := by dsimp only [μ,I]; infer_instance
  obtain ⟨K,hK⟩ := hK
  have hInt : Integrable F (μ.prod μ) := Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall hK)
  have hMap := integral_map (referenceUV_squareCellLift_measurable B).aemeasurable
    hF.aestronglyMeasurable (μ := (volume : Measure T))
  rw [(referenceUV_squareCellLift_preserving B).map_eq, hMeasure, integral_prod _ hInt] at hMap
  exact hMap.trans hZero

/-- A positive even coordinate with a nontrivial translation character has
zero signed coupling-order coefficient on the auxiliary torus. -/
theorem finiteWindow_seedCoeff_eq_zero_of_nonneutral
    (w : Window) (B s : ℝ) (hB : 0 < B) (hs : 0 < s) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty)
    (he : Even u.card)
    (hFinite : ∀ β : Fin u.card → Bool × Bool,
      IsFiniteMeasure (lift w r Fin.elim0 β (.inl ⟨0,Finset.card_pos.mpr hu⟩)).plane.variation)
    (z : ℝ × ℝ)
    (hz : (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius w.D) B (s*B) (s • z) l)
      ≠ 1) : seedCoeff w B r u = 0 := by
  classical
  let c := packet7InitialRadius w.D
  let T := s*B
  letI : Fact (0 < B) := ⟨hB⟩
  letI : Fact (0 < T) := ⟨mul_pos hs hB⟩
  let χ (z : ℝ × ℝ) := ∏ l ∈ u, nativeCenteredRetainedTranslation c B T (s • z) l
  have hχ : Continuous χ := by
    apply continuous_finsetProd
    intro i _
    unfold nativeCenteredRetainedTranslation
    split_ifs <;> first | exact (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℂ))) | (unfold referenceDensityTorusRawFourierPhase; fun_prop)
  rw [seedCoeff, dite_eq_left (Finset.card_pos.mpr hu)]
  apply Finset.sum_eq_zero
  intro β _
  let μ := (lift w r Fin.elim0 β (.inl ⟨0,Finset.card_pos.mpr hu⟩)).plane
  letI : IsFiniteMeasure μ.variation := hFinite β
  let price : ℂ := ∏ i : Fin u.card, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -(1 : ℂ)⁻¹ else 1⁻¹)
  have hp : price ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split_ifs <;> simp [Complex.ofReal_ne_zero.mpr hs.ne']
  let test (y : Fin u.card → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c B T 1 ((basis _).coord u) β (fun _ => []) y
  let V (y : ℝ × ℝ) (x : Pos u.card 0) :=
    test (fun i => s • x (.inl i) + s • y)
  obtain ⟨hm,K,hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c B T 1 ((basis _).coord u) β (fun _ => [])
  have hTranslate (x : Pos u.card 0) (y v : ℝ × ℝ) : V (y+v) x = χ v * V y x := by
    simp only [V, smul_add, ← add_assoc]
    exact nativeOrdinaryLabelledRetainedRead_coord_translate c B T 1 u u.card β
      (fun _ => []) (fun i => s • x (.inl i) + s • y) (s • v)
  have hVI (y : ℝ × ℝ) : μ.Integrable (V y) := by
    have hPos : Continuous (fun (x : Pos u.card 0) (i : Fin u.card) =>
        s • x (.inl i) + s • y) := by
      apply continuous_pi
      intro i
      let p : Pos u.card 0 → ℝ × ℝ := fun x => x (.inl i)
      have hp : Continuous p := continuous_apply (Sum.inl i : Fin u.card ⊕ Fin 0)
      change Continuous (fun x => s • p x + s • y)
      have hEq : (fun x => s • p x + s • y) = fun x =>
          (s * (p x).1 + s * y.1, s * (p x).2 + s * y.2) := rfl
      rw [hEq]
      fun_prop
    have hMeas : Measurable (V y) := hm.comp hPos.measurable
    exact Integrable.of_bound hMeas.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _)
  let F (y : ℝ × ℝ) := ∫ᵛ x, V y x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hShift (y v : ℝ × ℝ) : F (y+v) = χ v * F y := by
    simp only [F, hTranslate]
    exact referenceUV_pair_const_mul μ _ (hVI y) _
  have hF : Measurable F := by
    have hEq (y : ℝ × ℝ) : F y = χ y * F 0 := by simpa only [zero_add] using hShift 0 y
    rw [show F = fun y => χ y * F 0 from funext hEq]
    exact hχ.measurable.mul_const _
  have hBound : ∃ K' : ℝ, ∀ y, ‖F y‖ ≤ K' := by
    refine ⟨K * ‖ContinuousLinearMap.mul ℝ ℂ‖ * μ.variation.real univ, fun y => ?_⟩
    exact VectorMeasure.norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun x => hK _)
  have hPeriodic (y : ℝ × ℝ) (k : ℤ × ℤ) : F (y + referenceUV_imageDisplacement B k) = F y := by
    have hDisp : s • referenceUV_imageDisplacement B k = referenceUV_imageDisplacement T k := by
      ext <;> simp [referenceUV_imageDisplacement,T,smul_eq_mul,mul_assoc]
    have hV (x : Pos u.card 0) : V (y + referenceUV_imageDisplacement B k) x = V y x := by
      simp only [V, smul_add, hDisp, ← add_assoc, test, nativeOrdinaryLabelledRetainedRead,
        nativeOrdinaryOccurrenceJet_add_image c B T (Fact.out : 0 < T),
        AlternatingMap.map_smul_univ, map_smul, smul_eq_mul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hSign : referenceDensityTorusImageSign k ^ u.card = 1 := by
        obtain ⟨j,hj⟩ := he
        rw [hj, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
      rw [hSign, one_mul]
    simp only [F,hV]
  have hRead (y : ℝ × ℝ) (x : Pos u.card 0) :
      (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + y)).prod) u =
        price⁻¹ * V y x := by
    have h := congrArg ((basis (irDim c B)).coord u)
      (finiteWindow_seedFieldWord_eq_scaledOccurrenceJets c B s hB hs 1 β
        (fun i => x (.inl i) + y))
    simp only [smul_add, map_smul, smul_eq_mul] at h
    change V y x = price * _ at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    rfl
  change (∫ y in Ioc (-(B/2)) (B/2), ∫ v in Ioc (-(B/2)) (B/2),
    ∫ᵛ x, (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + (y,v))).prod) u
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = 0
  have hPair (v : ℝ × ℝ) :
      (∫ᵛ x, price⁻¹ * V v x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = price⁻¹ * F v :=
    referenceUV_pair_const_mul μ _ (hVI v) _
  simp_rw [hRead, hPair, integral_const_mul]
  rw [cell_integral_eq_zero_of_translation B F hF hBound hPeriodic z (χ z) hz
    (fun y => hShift y z), mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
