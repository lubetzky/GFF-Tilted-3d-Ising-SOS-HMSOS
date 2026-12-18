-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryBareIteratedPeriod
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWord
import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe

/-! # Signed wrapping in the native kinetic word read -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Haar restoration of an even word reads the same finite exterior
coordinates after signed wrapping at any of its slots. -/
theorem nativeSuccessorPairedJetWord_nil_eq_signedWrap
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (o : Slots f 0)
    (U : VM f 0) [IsFiniteMeasure U.variation] :
    nativeSuccessorPairedJetWord c L T a β (fun _ => []) U =
      nativeSuccessorPairedJetWord c L T a β (fun _ => [])
        (referenceUV_wrappedCoefficientReanchor T o U) := by
  classical
  let V := referenceUV_wrappedCoefficientReanchor T o U
  letI : IsFiniteMeasure V.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T o U)
  change nativeOrdinaryPairedJetWord c L T a β (fun _ => []) U =
    nativeOrdinaryPairedJetWord c L T a β (fun _ => []) V
  rw [nativeOrdinaryPairedJetWord_nil, nativeOrdinaryPairedJetWord_nil]
  apply (basis (irDim c L)).ext_elem
  intro u
  change (basis _).coord u (nativeCenteredPairedWord c L T a β U) =
    (basis _).coord u (nativeCenteredPairedWord c L T a β V)
  rw [nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u hf β U,
    nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u hf β V]
  split_ifs with h <;> try rfl
  let G (x : Pos f 0) :=
    nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (x ∘ Sum.inl)
  change (T : ℂ)^2 * (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) =
    (T : ℂ)^2 * ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; V]
  obtain ⟨hm,K,hK⟩ := nativeCenteredRetainedRead_measurable_bounded
    c L T a ((basis _).coord u) f β
  have hG : Measurable G := hm.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Slots f 0))
  rw [show V = referenceUV_wrappedCoefficientReanchor T o U from rfl,
    referenceUV_wrappedCoefficientReanchor_complexPair T o U G hG K
      (fun x => hK (x ∘ Sum.inl))]
  congr 1
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  have hh := nativeCenteredRetainedRead_eq_wrap_of_translate c L T a ((basis _).coord u)
    β (nativeCenteredRetainedRead_coord_translate_of_neutral c L T a u h f β) x o
  change G x = referenceUV_liftSign (referenceUV_wrapImages T o x) *
    G (referenceUV_wrapReanchor T o x) at hh
  rw [hh]
  rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T o x) with hs | hs
  · have hp : x ∈ referenceUV_positiveWrap T o := hs
    simp only [Set.piecewise_eq_of_mem _ _ _ hp, Function.comp_apply, hs, one_mul]
  · have hp : x ∉ referenceUV_positiveWrap T o := by
      intro hp
      change referenceUV_liftSign (referenceUV_wrapImages T o x) = 1 at hp
      rw [hp] at hs
      norm_num at hs
    simp only [Set.piecewise_eq_of_notMem _ _ _ hp, Pi.neg_apply, Function.comp_apply,
      hs, neg_one_mul]

/-- On the native incoming ratio the auxiliary tuple reads the native
centered position integral with its connected-order factorial. -/
theorem selectedAuxiliaryBareWordKineticRead_eq_nativeOrdinaryKineticWord
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    {r : ℕ} {f : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
    (U : ∀ k, VM (f k) 0) [∀ k, IsFiniteMeasure (U k).variation] :
    letI : Fact (0 < (packet7InitialRadius D/2)*L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ (nativeStepRatio D g 0) β U =
      ((r+1).factorial : ℂ)⁻¹ * nativeOrdinaryKineticWord D g L 0 β U := by
  let c := packet7InitialRadius D
  let T := c/2*L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  let C := Matrix.diagonal (nativeReceivingCovariance D g L 0)
  have h := nativeCenteredPairedWords_cumulant_eq_integral c L T a β U C
    (nativeKineticTestTwo c L)
  have hWord (k : Fin (r+1)) : nativeSuccessorPairedJetWord c L T a (β k) (fun _ => []) (U k) =
      nativeCenteredPairedWord c L T a (β k) (U k) :=
    nativeOrdinaryPairedJetWord_nil c L T a (β k) (U k)
  unfold selectedAuxiliaryBareWordKineticRead
  change ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c L (phiEmbed
    (gaussianCovarianceJointCumulant C (fun k =>
      splitAlg (substitute (nativeSuccessorPairedJetWord c L T a (β k) (fun _ => []) (U k)))))) = _
  simp_rw [hWord]
  exact congrArg (((r+1).factorial : ℂ)⁻¹ * ·) h

/-- The native kinetic read can consume the signed wrapped inputs on the
same period, with the connected-order factorial applied once. -/
theorem selectedAuxiliaryBareWordKineticRead_eq_nativeOrdinaryKineticWord_of_signedWrap
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    (β : ∀ k, Fin (f k) → Bool × Bool) (o : ∀ k, Slots (f k) 0)
    (U : ∀ k, VM (f k) 0) [∀ k, IsFiniteMeasure (U k).variation] :
    let T := packet7InitialRadius D/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let V k := referenceUV_wrappedCoefficientReanchor T (o k) (U k)
    letI : ∀ k, IsFiniteMeasure (V k).variation := fun k =>
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (o k) (U k))
    selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ (nativeStepRatio D g 0) β U =
      ((r+1).factorial : ℂ)⁻¹ * nativeOrdinaryKineticWord D g L 0 β V := by
  intro T V
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (V k).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (o k) (U k))
  let a : ℂ := (Real.sqrt ((packet7InitialRadius D/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  have hWords : (fun k => nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a
      (β k) (fun _ => []) (U k)) =
      fun k => nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a
        (β k) (fun _ => []) (V k) :=
    funext fun k => nativeSuccessorPairedJetWord_nil_eq_signedWrap _ L T a (hf k) (β k) (o k) (U k)
  have hEq : selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ (nativeStepRatio D g 0) β U =
      selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ (nativeStepRatio D g 0) β V := by
    let c := packet7InitialRadius D
    let C := (packet7C3Parameters D).shellCovariance c L 0 (nativeStepRatio D g 0)
    let read (X : Fin (r+1) → Alg (irDim c L)) :=
      ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c L
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun k => splitAlg (substitute (X k)))))
    exact congrArg read hWords
  exact hEq.trans (selectedAuxiliaryBareWordKineticRead_eq_nativeOrdinaryKineticWord D g L hL β V)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
