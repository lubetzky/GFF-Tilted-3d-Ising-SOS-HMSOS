-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeRows
public import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair

/-! # The signed native lowest-mode probe on pinned derivative words -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The native diagonal reads a neutral coordinate even with derivatives
on the retained legs. Common translations preserve this exact test. -/
theorem routeB_nativeOutgoingProbe_labelledRead_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L T : ℝ) (j : ℕ)
    (a : ℂ) {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ))
    (y : Fin f → ℝ × ℝ) (z : ℝ × ℝ) :
    let test := nativeOrdinaryLabelledRetainedRead (packet7InitialRadius D) L T a
      (nativeOutgoingProbe D g w L j) β dirs
    test (fun l => y l + z) = test y := by
  classical
  intro test
  let c := packet7InitialRadius D
  by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
  · obtain ⟨_, hNeutral, hProbe⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L T (0,0) w hn
    let p := irEquiv c L (⟨(0,0),hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    let k : ℂ := (nativeDivisor D g j)⁻¹ *
      ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1))
    have hRead : nativeOutgoingProbe D g w L j = k • (basis _).coord u := by
      change (nativeDivisor D g j)⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [hProbe, smul_smul]
    simpa only [test, nativeOrdinaryLabelledRetainedRead, hRead, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (k * ·)
        (nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral f β dirs y z)
  · have hRead : nativeOutgoingProbe D g w L j = 0 := by
      change (nativeDivisor D g j)⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [nativeSourceProbe, dite_eq_right hn, smul_zero]
    simp only [test, nativeOrdinaryLabelledRetainedRead, hRead, LinearMap.zero_apply]

/-- Restoring a pinned marked word gives exactly one Haar area in the
native diagonal probe. The ordered derivative lists retain their signs. -/
theorem routeB_nativeOutgoingProbe_pairedWord_eq_pinned
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L T : ℝ) [Fact (0 < T)] (j : ℕ)
    (a : ℂ) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius D
    let read := nativeOutgoingProbe D g w L j
    let test := nativeOrdinaryLabelledRetainedRead c L T a read β
      (fun l => (dirs l).map ![(1,0),(0,1)])
    read (nativeSuccessorPairedJetWord c L T a β dirs U) = (T : ℂ)^2 *
      ∫ᵛ y, test (y ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  intro c read test
  by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
  · obtain ⟨_, hNeutral, hProbe⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L T (0,0) w hn
    let p := irEquiv c L (⟨(0,0),hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    let k : ℂ := (nativeDivisor D g j)⁻¹ *
      ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1))
    have hRead : read = k • (basis _).coord u := by
      change (nativeDivisor D g j)⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [hProbe, smul_smul]
    let label := fun l => (dirs l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let G := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β label
    let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) := G (y ∘ Sum.inl)
    obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
      c L T a ((basis _).coord u) β label
    have hCoord := nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs U
      (fun y z => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
        c L T a u hNeutral f β label y z)
    have hF : U.Integrable F :=
      Integrable.of_bound
        (hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))).aestronglyMeasurable
        K (Filter.Eventually.of_forall fun y => hK (y ∘ Sum.inl))
    have hTest (y : (Fin f ⊕ Fin m) → ℝ × ℝ) : test (y ∘ Sum.inl) = k * F y := by
      simp only [test, nativeOrdinaryLabelledRetainedRead, hRead, LinearMap.smul_apply, smul_eq_mul]
      rfl
    simp only [hRead, LinearMap.smul_apply, smul_eq_mul, coord_nativeSuccessorPairedJetWord,
      hCoord, hTest, referenceUV_pair_const_mul U F hF, F, G, label]
    ring
  · have hRead : read = 0 := by
      change (nativeDivisor D g j)⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [nativeSourceProbe, dite_eq_right hn, smul_zero]
    simp only [test, nativeOrdinaryLabelledRetainedRead, hRead, LinearMap.zero_apply,
      VectorMeasure.integral_zero, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
