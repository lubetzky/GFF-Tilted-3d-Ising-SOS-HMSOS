-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceInitialKineticAtoms
import TiltedIsing.Impl.Reference.PositionMaskedReads
import TiltedIsing.Impl.Reference.PositionWordSupport
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing

/-! # The masked ordinary UV read with derivative Diracs -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem initialKineticAtoms_sum_coord
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hMask : ∀ Y, (basis _).coord u
      (nativeReceivingLowModeProjection (packet7InitialRadius D) L 0 Y) = (basis _).coord u Y) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let t := c/2
    let T := t*L
    let z := nativeStepRatio D g 0
    let a : ℂ := (Real.sqrt (t^3 * P.sqrtDisc) : ℂ)⁻¹
    let K := nativeCenteredC3KineticCoefficient P t T 0 z a
    let read := (basis (irDim c L)).coord u
    let atoms (l : NativePositionLocalLabel 0) :=
      nativeSuccessorPairedJetWord (m := 0) c L T a
        (nativePositionLocalWordLabels.colors 0 l) (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    (∑ l, read (atoms l)) = ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T a
      (fun i : Fin 2 => (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • K w)) := by
  classical
  intro c P t T z a K read atoms
  by_cases hNeutral : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T x l) = 1
  · exact packet9RouteB_initialKineticAtoms_replace_centeredWords D g hL u hNeutral hMask
  · obtain ⟨x, hx⟩ := not_forall.mp hNeutral
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro w _
      letI : IsFiniteMeasure (K w).variation := pinnedKineticCoefficient_finite ..
      haveI : IsFiniteMeasure (((-(1+z)⁻¹ : ℂ) • K w).variation) := by
        rw [VectorMeasure.variation_smul]
        infer_instance
      change read (nativeCenteredPairedWord c L T a (fun i : Fin 2 =>
        (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • K w)) = 0
      rw [nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u even_two,
        ite_eq_right hNeutral]
    · intro l _
      dsimp only [atoms, read]
      rw [coord_nativeSuccessorPairedJetWord]
      exact nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c L T a u
        (nativePositionLocalWordLabels.even 0 l) _ _ _ x hx

private theorem hasSum_replace_finite_tail {I J K : Type*} [Fintype J] [Fintype K]
    (f : I → ℂ) (b : J → ℂ) (c : K → ℂ) (x : ℂ)
    (hb : HasSum (Sum.elim f b) x) (hc : (∑ j, b j) = ∑ k, c k) :
    HasSum (Sum.elim f c) x := by
  have hf : Summable f := hb.summable.comp_injective Sum.inl_injective
  have hx := hb.unique (HasSum.sum (f := Sum.elim f b) hf.hasSum (hasSum_fintype b))
  rw [hx, hc]
  exact HasSum.sum (f := Sum.elim f c) hf.hasSum (hasSum_fintype c)

/-- Keep the cutoff-first bare rows in the ordinary UV read and replace
the two interpolated kinetic rows by the signed derivative Diracs.
Every linear test fixed by the depth-zero receiving mask has the same read. -/
theorem packet9RouteB_derivativeSeed_maskedRead
    {I : Type*} (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (bare : I → Alg (irDim (packet7InitialRadius D) L))
    (X : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let t := c/2
    let T := t*L
    let z := nativeStepRatio D g 0
    let a : ℂ := (Real.sqrt (t^3 * P.sqrtDisc) : ℂ)⁻¹
    let K := nativeCenteredC3KineticCoefficient P t T 0 z a
    let interp (w : ℤˣ) := nativeCenteredPairedWord c L T a
      (fun i : Fin 2 => (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • K w)
    let atoms (l : NativePositionLocalLabel 0) :=
      nativeSuccessorPairedJetWord (m := 0) c L T a
        (nativePositionLocalWordLabels.colors 0 l) (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
      HasSum (fun l => read (Sum.elim bare interp l)) (read X)) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
      HasSum (fun l => read (Sum.elim bare atoms l))
        (read (nativeReceivingLowModeProjection c L 0 X)) := by
  classical
  intro c P t T z a K interp atoms hBefore
  refine hasSum_maskedRead_of_maskedCoordinates c L 0 (Sum.elim bare atoms) X (fun u hMask => ?_)
  let read := (basis (irDim c L)).coord u
  let f := read ∘ bare
  let b := read ∘ interp
  let k := read ∘ atoms
  have hb : HasSum (Sum.elim f b) (read X) := by
    refine (hBefore read hMask).congr_fun ?_
    intro l
    cases l <;> rfl
  have hk : (∑ l, k l) = ∑ w, b w :=
    initialKineticAtoms_sum_coord D g hL u hMask
  refine (hasSum_replace_finite_tail f b k (read X) hb hk.symm).congr_fun ?_
  intro l
  cases l <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
