-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # The torus Taylor trim of a contact atom vanishes

The torus analogue of `nativePositionTrim_measure_dirac_eq_zero`. A
contact atom is a Dirac mass at the coincident configuration. On the
torus the quadratic branches re-pin through the wrapped square
representatives, which send the coincident configuration to itself with
image character one. The first-order branches use the chosen scaled
coherent lift; once the scaled period exceeds one, the Steiner tolerance
of that lift forces the lift of the coincident configuration to be zero.
In both cases the displacement factor vanishes on the atom. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem torusDirac_lintegral_enorm_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x₀ : X) (c : ℂ) (m : X → ℝ) (hm₀ : m x₀ = 0) :
    ∫⁻ x, ‖m x‖ₑ ∂(VectorMeasure.dirac x₀ c).variation = 0 := by
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, hm₀]
  simp

private theorem torusMap_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : X → Y) (hr : Measurable r) (x : X) (c : ℂ) :
    (VectorMeasure.dirac x c).map r = VectorMeasure.dirac (r x) c := by
  ext s hs
  rw [VectorMeasure.map_apply _ hr hs]
  by_cases h : r x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (hr hs) h, VectorMeasure.dirac_apply_of_mem hs h]
  · rw [VectorMeasure.dirac_apply_of_notMem h,
      VectorMeasure.dirac_apply_of_notMem (show x ∉ r ⁻¹' s from h)]

private theorem torusDirac_zero {X : Type*} [MeasurableSpace X] (x : X) :
    VectorMeasure.dirac x (0 : ℂ) = 0 := by
  ext s hs
  by_cases h : x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs h]; rfl
  · rw [VectorMeasure.dirac_apply_of_notMem h]; rfl

private instance torusDirac_variation_finite {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x₀ : X) (c : ℂ) :
    IsFiniteMeasure (VectorMeasure.dirac x₀ c).variation := by
  rw [VectorMeasure.variation_dirac]
  exact ⟨by simp⟩

/-- A signed splitting by a set containing the atom's position keeps the atom. -/
theorem vectorMeasure_signedSplit_dirac {X : Type*} [MeasurableSpace X] (S : Set X)
    (x : X) (hx : x ∈ S) (c : ℂ) :
    ∃ c', (VectorMeasure.restrictGm S - VectorMeasure.restrictGm Sᶜ :
      VectorMeasure X ℂ →+ VectorMeasure X ℂ) (VectorMeasure.dirac x c) =
        VectorMeasure.dirac x c' := by
  have hc : (VectorMeasure.dirac x c).restrict Sᶜ = 0 :=
    VectorMeasure.restrict_dirac_of_notMem (fun h => h hx)
  by_cases hS : MeasurableSet S
  · refine ⟨c, ?_⟩
    change (VectorMeasure.dirac x c).restrict S - (VectorMeasure.dirac x c).restrict Sᶜ = _
    rw [hc, VectorMeasure.restrict_dirac_of_mem hS hx, sub_zero]
  · refine ⟨0, ?_⟩
    change (VectorMeasure.dirac x c).restrict S - (VectorMeasure.dirac x c).restrict Sᶜ = _
    rw [hc, VectorMeasure.restrict_not_measurable _ hS, sub_zero, torusDirac_zero]

private theorem toSquareTorus_zero (T : ℝ) : referenceUV_toSquareTorus T 0 = 0 := by
  simp [referenceUV_toSquareTorus]

private theorem liftSign_const_zero {f q : ℕ} :
    referenceUV_liftSign (fun _ : Fin f ⊕ Fin q => ((0 : ℤ), (0 : ℤ))) = 1 := by
  unfold referenceUV_liftSign referenceDensityTorusImageSign
  simp

private theorem liftImageIndex_zero (T : ℝ) : referenceUV_liftImageIndex T 0 0 = (0, 0) := by
  simp [referenceUV_liftImageIndex]

/-- A real number whose class on the circle of period `T` vanishes and
whose modulus is below `T` is zero. -/
private theorem eq_zero_of_coe_eq_zero_of_abs_lt {T x : ℝ} (hT : 0 < T)
    (h : (x : AddCircle T) = 0) (hx : |x| < T) : x = 0 := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff T).mp h
  rw [zsmul_eq_mul] at hm
  subst hm
  have h2 : |(m : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos hT] at hx
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have h3 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.mp this
  simp [h3]

/-- **The coherent lift of the coincident configuration is zero** once the
scaled period exceeds one: every lifted slot is an image of the pin, and
the Steiner tolerance of the lift forbids a non-trivial image. -/
theorem nativeJet_scaledCoherentLift_zero {I : Type*} [Fintype I] (T r : ℝ)
    [hT : Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T) (pin : I) :
    (exists_nativeJet_scaledCoherentLift T r hr pin).choose 0 = 0 := by
  classical
  obtain ⟨_, hpin, hq, hlen⟩ := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
  set u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  have hImage : (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin
      (r • (0 : I → ℝ × ℝ)))) = {0} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      simp [referenceUV_relativeTorusPositions, toSquareTorus_zero]
    · rintro rfl
      exact ⟨pin, by simp [referenceUV_relativeTorusPositions, toSquareTorus_zero]⟩
  have hL := hlen 0
  rw [hImage, referenceUV_steinerLength_singleton, zero_add] at hL
  funext i
  have hd := (referenceUV_sqrt_dist_le_steinerLength
    (X := Finset.univ.image (r • u 0)) (a := (r • u 0) i) (b := (r • u 0) pin)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans hL
  have hdist : dist ((r • u 0) i) ((r • u 0) pin) ≤ 1 := by
    have h0 := dist_nonneg (x := (r • u 0) i) (y := (r • u 0) pin)
    have := Real.sqrt_le_one.mp hd
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (dist ((r • u 0) i) ((r • u 0) pin))]
  simp only [Pi.smul_apply, hpin, smul_zero, dist_zero_right] at hdist
  have hnorm : ‖u 0 i‖ < T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hdist
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hquot := hq 0 i
  simp only [referenceUV_relativeTorusPositions, Pi.zero_apply, sub_self,
    toSquareTorus_zero] at hquot
  have h1 : ((u 0 i).1 : AddCircle T) = 0 := by
    simpa [referenceUV_toSquareTorus] using congrArg Prod.fst hquot
  have h2 : ((u 0 i).2 : AddCircle T) = 0 := by
    simpa [referenceUV_toSquareTorus] using congrArg Prod.snd hquot
  have hn1 : |(u 0 i).1| < T := lt_of_le_of_lt (by
    rw [← Real.norm_eq_abs]; exact norm_fst_le _) hnorm
  have hn2 : |(u 0 i).2| < T := lt_of_le_of_lt (by
    rw [← Real.norm_eq_abs]; exact norm_snd_le _) hnorm
  exact Prod.ext (eq_zero_of_coe_eq_zero_of_abs_lt hT.out h1 hn1)
    (eq_zero_of_coe_eq_zero_of_abs_lt hT.out h2 hn2)

/-- The wrapped re-pinning fixes the coincident configuration. -/
theorem referenceUV_wrapReanchor_zero {I : Type*} (T : ℝ) [Fact (0 < T)] (k : I) :
    referenceUV_wrapReanchor T k (0 : I → ℝ × ℝ) = 0 := by
  funext i
  simp [referenceUV_wrapReanchor, referenceUV_relativeTorusPositions, toSquareTorus_zero,
    referenceUV_squareCellLift_zero]

/-- The wrapped signed re-pinning keeps a contact atom. -/
theorem referenceUV_wrappedCoefficientReanchor_dirac {f q : ℕ} (T : ℝ) [Fact (0 < T)]
    (k : Fin f ⊕ Fin q) (c : ℂ) :
    ∃ c', referenceUV_wrappedCoefficientReanchor T k (VectorMeasure.dirac 0 c) =
      VectorMeasure.dirac 0 c' := by
  have hmem : (0 : (Fin f ⊕ Fin q) → ℝ × ℝ) ∈ referenceUV_positiveWrap T k := by
    change referenceUV_liftSign (referenceUV_wrapImages T k 0) = 1
    have h : referenceUV_wrapImages T k 0 = fun _ => ((0 : ℤ), (0 : ℤ)) := by
      funext i
      simp only [referenceUV_wrapImages, referenceUV_wrapReanchor_zero, Pi.zero_apply,
        sub_self]
      exact liftImageIndex_zero T
    rw [h, liftSign_const_zero]
  obtain ⟨c', hc'⟩ := vectorMeasure_signedSplit_dirac _ _ hmem c
  refine ⟨c', ?_⟩
  change VectorMeasure.mapGm (referenceUV_wrapReanchor T k)
    ((VectorMeasure.restrictGm (referenceUV_positiveWrap T k) -
      VectorMeasure.restrictGm (referenceUV_positiveWrap T k)ᶜ :
        VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ →+ VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      (VectorMeasure.dirac 0 c)) = _
  rw [hc', VectorMeasure.mapGm_apply,
    torusMap_dirac _ (referenceUV_wrapReanchor_measurable T k), referenceUV_wrapReanchor_zero]

/-- A quadratic Taylor row vanishes on a contact atom whenever the
re-pinning keeps the atom and the moment of the displacement vanishes
at the coincident configuration. -/
theorem nativePositionQuadraticTaylorRow_dirac_eq_zero
    (reanchor : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (displacement : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ × ℝ) (hdisp : Measurable displacement)
    (power : ℕ) (moment : ℝ × ℝ → ℝ) (hmeas : Measurable moment)
    (h0 : moment (displacement 0) = 0) (c : ℂ)
    (hre : ∃ c', reanchor (VectorMeasure.dirac 0 c) = VectorMeasure.dirac 0 c') :
    nativePositionQuadraticTaylorRow reanchor displacement power moment
      (VectorMeasure.dirac 0 c) = 0 := by
  obtain ⟨c', hc'⟩ := hre
  unfold nativePositionQuadraticTaylorRow
  rw [hc']
  rw [referencePlanar_p115_taylorJetMeasure_eq_zero_of_lintegral power
    (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) c') displacement hdisp
    (fun x => moment (displacement x)) (hmeas.comp hdisp)
    (torusDirac_lintegral_enorm_eq_zero _ c' _ h0)]
  exact VectorMeasure.map_zero _

/-- The first-order torus Taylor row of a contact atom vanishes once the
scaled period exceeds one. -/
theorem nativePositionFirstTaylorRowT_dirac_eq_zero {f m : ℕ} (T r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T)
    (pin : Fin f ⊕ Fin m) (c : ℂ) (i : Fin f × Fin 2) :
    let geometry := nativePositionTrimGeometryT T r hr
    nativePositionFirstTaylorRow (geometry.firstLift pin)
      (geometry.firstSigned pin (VectorMeasure.dirac 0 c)) i = 0 := by
  intro geometry
  have hu0 := nativeJet_scaledCoherentLift_zero T r hr hrT pin
  obtain ⟨hmeas, -⟩ := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
  set u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  have hlift : geometry.firstLift pin = u := rfl
  have hmem : (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) ∈ {x | referenceUV_liftSign
      (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1} := by
    change referenceUV_liftSign _ = 1
    have h : (fun i => referenceUV_liftImageIndex T ((0 : (Fin f ⊕ Fin m) → ℝ × ℝ) i -
        (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) pin) (u 0 i)) = fun _ => ((0 : ℤ), (0 : ℤ)) := by
      funext i
      rw [hu0]
      simp only [Pi.zero_apply, sub_self]
      exact liftImageIndex_zero T
    rw [h, liftSign_const_zero]
  obtain ⟨c', hc'⟩ := vectorMeasure_signedSplit_dirac _ _ hmem c
  have hsigned : geometry.firstSigned pin (VectorMeasure.dirac 0 c) =
      VectorMeasure.dirac 0 c' := hc'
  rw [hsigned, hlift]
  unfold nativePositionFirstTaylorRow
  apply referencePlanar_p115_taylorJetMeasure_eq_zero_of_lintegral _ _ _ hmeas
  · obtain ⟨i, k⟩ := i
    fin_cases k <;> simp <;> fun_prop
  · apply torusDirac_lintegral_enorm_eq_zero
    obtain ⟨_, k⟩ := i
    fin_cases k <;> simp [hu0]

/-- **The torus Taylor trim of a contact atom vanishes.** Every branch of
a non-trivial torus trim (quadratic, slope, quartic, marked bilinear) of a
Dirac mass at the coincident configuration is zero once the scaled
period `r*T` exceeds one. -/
theorem nativePositionTorusTrim_measure_dirac_eq_zero {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hRel : ¬ 3 ≤ f/2 + (ordinaryJetOrder dirs + m))
    (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T)
    (c : ℂ) (b : trim.Branch) :
    trim.measure (nativePositionTrimGeometryT T r hr) (VectorMeasure.dirac 0 c) b = 0 := by
  have hdisp : Measurable (nativeSquareQuadraticDisplacement T) :=
    (measurable_pi_apply _).comp (referenceUV_wrapReanchor_measurable T _)
  have hdisp0 : nativeSquareQuadraticDisplacement T 0 = 0 := by
    simp [nativeSquareQuadraticDisplacement, referenceUV_wrapReanchor_zero]
  cases trim with
  | keep h => exact (hRel h).elim
  | quadratic hf hm _ =>
    subst f m
    obtain ⟨k₁, k₂⟩ := b
    exact nativePositionQuadraticTaylorRow_dirac_eq_zero _ _ hdisp 1
      (fun v => nativePositionQuadraticComponent v k₁ * nativePositionQuadraticComponent v k₂)
      (by fin_cases k₁ <;> fin_cases k₂ <;> simp [nativePositionQuadraticComponent] <;> fun_prop)
      (by rw [hdisp0]; fin_cases k₁ <;> simp [nativePositionQuadraticComponent]) c
      (referenceUV_wrappedCoefficientReanchor_dirac T _ c)
  | slope hf hm _ =>
    subst f m
    exact nativePositionQuadraticTaylorRow_dirac_eq_zero _ _ hdisp 0
      (fun v => nativePositionQuadraticComponent v b)
      (by fin_cases b <;> simp [nativePositionQuadraticComponent] <;> fun_prop)
      (by rw [hdisp0]; fin_cases b <;> simp [nativePositionQuadraticComponent]) c
      (referenceUV_wrappedCoefficientReanchor_dirac T _ c)
  | quartic hf hm _ =>
    exact nativePositionFirstTaylorRowT_dirac_eq_zero T r hr hrT _ c b
  | marked hf hm _ =>
    exact nativePositionFirstTaylorRowT_dirac_eq_zero T r hr hrT _ c b

/-! ### The contacts removed from an atom agree on the torus and the plane -/

private theorem dirac_univ {X : Type*} [MeasurableSpace X] (x : X) (c : ℂ) :
    VectorMeasure.dirac x c Set.univ = c :=
  VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ x)

/-- The wrapped signed re-pinning keeps a contact atom with its amplitude. -/
theorem referenceUV_wrappedCoefficientReanchor_dirac_eq {f q : ℕ} (T : ℝ) [Fact (0 < T)]
    (k : Fin f ⊕ Fin q) (c : ℂ) :
    referenceUV_wrappedCoefficientReanchor T k (VectorMeasure.dirac 0 c) =
      VectorMeasure.dirac 0 c := by
  have hmem : (0 : (Fin f ⊕ Fin q) → ℝ × ℝ) ∈ referenceUV_positiveWrap T k := by
    change referenceUV_liftSign (referenceUV_wrapImages T k 0) = 1
    have h : referenceUV_wrapImages T k 0 = fun _ => ((0 : ℤ), (0 : ℤ)) := by
      funext i
      simp only [referenceUV_wrapImages, referenceUV_wrapReanchor_zero, Pi.zero_apply,
        sub_self]
      exact liftImageIndex_zero T
    rw [h, liftSign_const_zero]
  have hS := referenceUV_positiveWrap_measurable (f := f) (q := q) T k
  change ((VectorMeasure.dirac 0 c).restrict (referenceUV_positiveWrap T k) -
    (VectorMeasure.dirac 0 c).restrict (referenceUV_positiveWrap T k)ᶜ).map
      (referenceUV_wrapReanchor T k) = _
  have hn : (0 : (Fin f ⊕ Fin q) → ℝ × ℝ) ∉ (referenceUV_positiveWrap T k)ᶜ := fun h => h hmem
  rw [VectorMeasure.restrict_dirac_of_mem hS hmem,
    VectorMeasure.restrict_dirac_of_notMem hn, sub_zero,
    torusMap_dirac _ (referenceUV_wrapReanchor_measurable T k), referenceUV_wrapReanchor_zero]

/-- The first-order torus signing keeps a contact atom with its amplitude
once the scaled period exceeds one. -/
theorem nativePositionTrimGeometryT_firstSigned_dirac {f m : ℕ} (T r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T)
    (pin : Fin f ⊕ Fin m) (c : ℂ) :
    (nativePositionTrimGeometryT T r hr).firstSigned pin (VectorMeasure.dirac 0 c) =
      VectorMeasure.dirac 0 c := by
  have hu0 := nativeJet_scaledCoherentLift_zero T r hr hrT pin
  obtain ⟨hmeas, -⟩ := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
  set u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  let S : Set ((Fin f ⊕ Fin m) → ℝ × ℝ) := {x | referenceUV_liftSign
      (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1}
  have hmem : (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) ∈ S := by
    change referenceUV_liftSign _ = 1
    have h : (fun i => referenceUV_liftImageIndex T ((0 : (Fin f ⊕ Fin m) → ℝ × ℝ) i -
        (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) pin) (u 0 i)) = fun _ => ((0 : ℤ), (0 : ℤ)) := by
      funext i
      rw [hu0]
      simp only [Pi.zero_apply, sub_self]
      exact liftImageIndex_zero T
    rw [h, liftSign_const_zero]
  have hS : MeasurableSet S := by
    let Φ : ((Fin f ⊕ Fin m) → ℝ × ℝ) → (Fin f ⊕ Fin m) → ℤ × ℤ :=
      fun x i => referenceUV_liftImageIndex T (x i - x pin) (u x i)
    have hΦ : Measurable Φ := by
      apply Measurable.of_eval
      intro i
      exact (referenceUV_liftImageIndex_measurable T).comp
        (((measurable_pi_apply i).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply i).comp hmeas))
    let F := fun a : (Fin f ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a
    have hF : Measurable F := measurable_of_countable F
    exact (hF.comp hΦ) (measurableSet_singleton 1)
  change (VectorMeasure.dirac 0 c).restrict S - (VectorMeasure.dirac 0 c).restrict Sᶜ = _
  have hn : (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) ∉ Sᶜ := fun h => h hmem
  rw [VectorMeasure.restrict_dirac_of_mem hS hmem,
    VectorMeasure.restrict_dirac_of_notMem hn, sub_zero]

private theorem planeReanchor_dirac (c : ℂ) :
    nativePositionTrimGeometryP.quadraticReanchor
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) c) = VectorMeasure.dirac 0 c := by
  change (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) c).map
    (referenceUV_reanchor (.inl 0)) = _
  rw [torusMap_dirac _ (referenceUV_reanchor_measurable _)]
  congr 1
  funext i
  simp [referenceUV_reanchor]

/-- **The contacts removed from an atom are geometry independent.** Once the
scaled period exceeds one, the torus trim removes from a contact atom
exactly the contacts that the plane trim removes. -/
theorem nativePositionTorusTrim_contactAmplitudes_dirac {f m : ℕ}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T) (c : ℂ) :
    trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) (VectorMeasure.dirac 0 c) =
      trim.contactAmplitudes nativePositionTrimGeometryP (VectorMeasure.dirac 0 c) := by
  have hT : (nativePositionTrimGeometryT T r hr).quadraticReanchor
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) c) = VectorMeasure.dirac 0 c :=
    referenceUV_wrappedCoefficientReanchor_dirac_eq T _ c
  have hcontact : nativePositionQuadraticContact (nativePositionTrimGeometryT T r hr)
      (VectorMeasure.dirac 0 c) =
      nativePositionQuadraticContact nativePositionTrimGeometryP (VectorMeasure.dirac 0 c) := by
    unfold nativePositionQuadraticContact
    rw [hT, planeReanchor_dirac]
  have hslope (axis : Fin 2) : nativePositionQuadraticSlopeContact
      (nativePositionTrimGeometryT T r hr) (VectorMeasure.dirac 0 c) axis =
      nativePositionQuadraticSlopeContact nativePositionTrimGeometryP
        (VectorMeasure.dirac 0 c) axis := by
    unfold nativePositionQuadraticSlopeContact
    rw [hT, planeReanchor_dirac, VectorMeasure.integral_dirac, VectorMeasure.integral_dirac]
    have h0 : (nativePositionTrimGeometryT T r hr).quadraticDisplacement 0 = 0 := by
      change nativeSquareQuadraticDisplacement T 0 = 0
      simp [nativeSquareQuadraticDisplacement, referenceUV_wrapReanchor_zero]
    have h0' : nativePositionTrimGeometryP.quadraticDisplacement 0 = 0 := rfl
    rw [h0, h0']
  cases trim with
  | keep => rfl
  | quadratic hf hm _ =>
    subst f m
    simp only [NativePositionTrim.contactAmplitudes, hcontact, hslope]
  | slope hf hm _ =>
    subst f m
    simp only [NativePositionTrim.contactAmplitudes, hcontact]
  | quartic hf _ _ =>
    simp only [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact,
      nativePositionTrimGeometryT_firstSigned_dirac T r hr hrT]
    rfl
  | marked _ hm _ =>
    simp only [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact,
      nativePositionTrimGeometryT_firstSigned_dirac T r hr hrT]
    rfl

/-- The local contact amplitude collected from a carried atom is the same
on the torus and on the plane, once the scaled period exceeds one. -/
theorem nativePositionContactAmplitude_torus_dirac {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
    (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hrT : 1 < r*T)
    (β : Fin f → Bool × Bool) (ζ c : ℂ) (l : NativePositionLocalLabel m) :
    nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ
        (VectorMeasure.dirac 0 c) l =
      nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ
        (VectorMeasure.dirac 0 c) l := by
  unfold nativePositionContactAmplitude
  rw [nativePositionTorusTrim_contactAmplitudes_dirac trim T r hr hrT c]

section Shell

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
variable (contacts : NativePositionWordLabels C)

/-- **The torus carry of a contact atom vanishes.** In the native torus
shell, a relevant incoming label whose word is a contact atom contributes
no carried row once the scaled period exceeds one. -/
theorem nativePositionShellRowsT_carry_dirac_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (hRT : 1 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))
    (U : NativePositionWords labels) (finiteContacts : ∀ m, C m → ℂ) (m : Fin 2) (i : I m)
    (hRel : ¬ NativePositionIrrelevantLabel labels m i) (c : ℂ)
    (hU : U m i = VectorMeasure.dirac 0 c) (b : (nativePositionCarryTrim labels i).Branch) :
    nativePositionShellRowsT labels contacts D g j L U finiteContacts m (.carry i b) = 0 := by
  let d : ℂ := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ : ℂ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  change ζ⁻¹ ^ (labels.degree m i / 2) •
    (nativePositionCarryTrim labels i).measure
      (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
        (inv_pos.mpr (pow_pos zero_lt_two _)))
      (d ^ (labels.degree m i / 2) • U m i) b = 0
  rw [hU, vectorMeasure_smul_dirac,
    nativePositionTorusTrim_measure_dirac_eq_zero _ hRel _ _ _ hRT, smul_zero]

end Shell

end TiltedIsing.Impl.Reference.Packet7R1

