-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedFieldUnits
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import TiltedIsing.Impl.RG.FiniteWindowGeometricSummability
public import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing

/-! # Native pinned reads of the actual auxiliary seed -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- At every positive-degree neutral coordinate, the actual auxiliary
seed is the ordered native read of the dilated signed lift. The common
Haar area and the per-field signed conversion are inverted explicitly. -/
theorem finiteWindow_seedCoeff_eq_nativePairedWords_of_neutral
    (w : Window) (B s : ℝ) (hB : 0 < B) (hs : 0 < s) (a : ℂ) (ha : a ≠ 0) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := s*B
    letI : Fact (0 < T) := ⟨mul_pos hs hB⟩
    let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
    let μ (β : Fin u.card → Bool × Bool) := (lift w r Fin.elim0 β o).plane
    let price (β : Fin u.card → Bool × Bool) :=
      ∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)
    (∀ β, IsFiniteMeasure (μ β).variation) →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T z l) = 1) →
    seedCoeff w B r u =
      ((s : ℂ)^2)⁻¹ * ∑ β, (price β)⁻¹ *
        nativeSuccessorPairedJetCoord c B T a u β (fun _ => []) ((μ β).map (fun x => s • x)) := by
  classical
  intro c T o μ price hFinite hNeutral
  letI : Fact (0 < T) := ⟨mul_pos hs hB⟩
  let F (β : Fin u.card → Bool × Bool) (x : Pos u.card 0) :=
    nativeOrdinaryLabelledRetainedRead c B T a ((basis _).coord u) β (fun _ => []) (x ∘ Sum.inl)
  let S : Pos u.card 0 ≃ᵐ Pos u.card 0 := MeasurableEquiv.smul₀ s hs.ne'
  let test (β : Fin u.card → Bool × Bool) (z : ℝ × ℝ) (x : Pos u.card 0) :=
    (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + z)).prod) u
  have hPrice (β) : price β ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')))
    split_ifs
    · exact neg_ne_zero.mpr (inv_ne_zero ha)
    · exact inv_ne_zero ha
  have hTest (β) (z : ℝ × ℝ) (x : Pos u.card 0) :
      test β z x = (price β)⁻¹ * F β (S x) := by
    have h := congrArg ((basis (irDim c B)).coord u)
      (finiteWindow_seedFieldWord_eq_scaledOccurrenceJets c B s hB hs a β
        (fun i => x (.inl i) + z))
    simp only [smul_add, map_smul, smul_eq_mul] at h
    change nativeOrdinaryLabelledRetainedRead c B T a ((basis _).coord u) β
      (fun _ => []) (fun i => (S x) (.inl i) + s • z) = price β * test β z x at h
    rw [nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c B T a u
      hNeutral _ _ _] at h
    calc
      _ = (price β)⁻¹ * (price β * test β z x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hPrice β), one_mul]
      _ = _ := congrArg ((price β)⁻¹ * ·) h.symm
  have hArea : volume.real (Ioc (-(B/2)) (B/2)) = B := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hIntegrable (β) : (μ β).Integrable (fun x => F β (S x)) := by
    letI := hFinite β
    obtain ⟨hF,K,hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
      c B T a ((basis _).coord u) β (fun _ => [])
    have hMeas : Measurable (fun x => F β (S x)) :=
      hF.comp ((Measurable.of_eval fun _ => measurable_pi_apply (Sum.inl _)).comp S.measurable)
    exact Integrable.of_bound hMeas.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK (S x ∘ Sum.inl))
  have hPaired (β) :
      nativeSuccessorPairedJetCoord c B T a u β (fun _ => []) ((μ β).map (fun x => s • x)) =
        ((T : ℂ)^2) * (∫ᵛ x, F β (S x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ β]) := by
    letI := hFinite β
    letI : IsFiniteMeasure ((μ β).map S).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    rw [nativeSuccessorPairedJetCoord_eq_area_mul_pinned c B T a u β (fun _ => []) _
      (fun y z => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c B T a u
        hNeutral u.card β (fun _ => []) y z)]
    congr 1
    exact VectorMeasure.integral_map_equiv S (F β)
  rw [seedCoeff, dite_eq_left (Finset.card_pos.mpr hu), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  change (∫ y in Ioc (-(B/2)) (B/2), ∫ z in Ioc (-(B/2)) (B/2),
      ∫ᵛ x, test β (y,z) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ β]) = _
  simp_rw [hTest]
  rw [referenceUV_pair_const_mul (μ β) _ (hIntegrable β), hPaired]
  simp only [setIntegral_const, hArea, Complex.real_smul, T, Complex.ofReal_mul]
  rw [mul_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;> ring

/-- The actual even neutral auxiliary seed has a signed native word
series on one fixed-window coupling disc, common to every auxiliary
period and tested coordinate. -/
theorem finiteWindow_ordinaryZero_hasSum_nativePairedWords_of_neutral
    (w : Window) (hL : 1 ≤ w.L) :
    ∃ ρ > (0 : ℝ), ∀ (g B s : ℝ), |g| < ρ → ∀ (hB : 0 < B) (hs : 0 < s) (a : ℂ),
    a ≠ 0 → ∀ (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty),
    Even u.card →
    let c := packet7InitialRadius w.D
    let T := s*B
    letI : Fact (0 < T) := ⟨mul_pos hs hB⟩
    let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
    let μ (r : ℕ) (β : Fin u.card → Bool × Bool) := (lift w r Fin.elim0 β o).plane
    let price (β : Fin u.card → Bool × Bool) :=
      ∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T z l) = 1) →
    HasSum (fun r : ℕ => (g : ℂ)^r * (((s : ℂ)^2)⁻¹ * ∑ β, (price β)⁻¹ *
      nativeSuccessorPairedJetCoord c B T a u β (fun _ => []) ((μ r β).map (fun x => s • x))))
      ((basis _).coord u (ordinary w g 0 B)) := by
  classical
  obtain ⟨ρ,hρ,H⟩ := nativeWindowSeedCoeff_summable_small_of_ordered_majorant w
  refine ⟨ρ,hρ,?_⟩
  intro g B s hg hB hs a ha u hu he c T o μ price hNeutral
  letI : Fact (0 < T) := ⟨mul_pos hs hB⟩
  letI : Nonempty (Slots u.card 0) := ⟨o⟩
  have hWeight (x : Pos u.card 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
    simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight,
      referenceUV_steinerWeight, Finset.image_const Finset.univ_nonempty]
  have hFinite (r : ℕ) (β : Fin u.card → Bool × Bool) : IsFiniteMeasure (μ r β).variation := by
    have h := finiteWindowLift_planarSteinerMass_lt_top w r hL he 0 0 Fin.elim0 β o
    simp only [hWeight, lintegral_one] at h
    exact ⟨h⟩
  have hCoord : (basis _).coord u (ordinary w g 0 B) =
      ∑' r, (g : ℂ)^r * seedCoeff w B r u := by
    simp [ordinary, seed, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [hCoord]
  refine (H B u g hg).hasSum.congr_fun fun r => ?_
  rw [finiteWindow_seedCoeff_eq_nativePairedWords_of_neutral w B s hB hs a ha r u hu
    (hFinite r) hNeutral]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
