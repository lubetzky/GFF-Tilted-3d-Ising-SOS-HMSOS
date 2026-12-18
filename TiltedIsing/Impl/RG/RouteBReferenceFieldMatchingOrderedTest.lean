-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldPlacement
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingIntegral
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation

/-! # The retained-field Fourier test on the ordered matching placement -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- At a fixed retained permutation, the same ordered test multiplies the
matching in the original Fourier tuples and in occurrence coordinates. -/
theorem routeB_fieldMatchingOrderedTest_eq
    {p₀ : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p₀) (U : SourceWord → Raw)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q)) (hf : 2 ≤ f)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (π : Equiv.Perm (Fin f)) (δ : Fin f → JetMultiIndex)
    (x : RGAnchoredPositionTuple (f+m-1)) (z : Fin (q+q) → JetLeg × Pt) :
    let y := x.val ∘ (nativeUVC3LatticeSlots f m hf).symm
    let e := List.ofFn (fun l => (selectedPatchFourierCoord (y (.inr l)),col l))
    let a (i : Fin f) := (α i,δ i)
    let test := (jetSymbolPhase α u (y ∘ Sum.inl) * jetWordMultiplier α δ u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (y (.inr l)))
    let W := routeBOrderedFieldOccurrenceEquiv (q := q) hf α col π ((δ,x),z)
    routeBFieldMatchingTestedRow G U A mask owner σ (α ∘ π) (u ∘ π) η W.val.1 W.val.2 =
      (jetKernelOneStepInputProduct A
        (sourceRGRawMaskedInput A mask (fun j => U (subword e (owner ∘ Fin.cast List.length_ofFn) j)))
        (jetKernelOneStepOccurrences z (a ∘ π) (y ∘ Sum.inl ∘ π)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ) * test := by
  intro y e a test W
  have hAbs : W.val.1 = jetKernelOneStepOccurrences z (a ∘ π) (y ∘ Sum.inl ∘ π) := rfl
  have hSrc (l : Fin m) : W.val.2 l = item5SourceAt (y (.inr l)) (col l) := rfl
  have hFast : W.val.1 ∘ Fin.castAdd f = z := by
    funext i
    simp only [hAbs, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_left]
  have hOut (i : Fin f) : W.val.1 (Fin.natAdd (q+q) i) = (a (π i), y (.inl (π i))) := by
    simp only [hAbs, jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply]
  have hPos : Prod.snd ∘ W.val.1 ∘ Fin.natAdd (q+q) = (y ∘ Sum.inl) ∘ π := by
    funext i
    simp only [Function.comp_apply, hOut]
  have hJet : (fun i => (W.val.1 (Fin.natAdd (q+q) i)).1.2) = δ ∘ π := by
    funext i
    simp only [Function.comp_apply, hOut, a]
  have hMult : jetWordMultiplier (α ∘ π) (δ ∘ π) (u ∘ π) = jetWordMultiplier α δ u :=
    Equiv.prod_comp π (fun i => jetLegMultiplier (α i) (δ i) (u i))
  change (jetKernelOneStepInputProduct A
      (sourceRGRawMaskedInput A mask (fun j => U (subword e (owner ∘ Fin.cast List.length_ofFn) j)))
      W.val.1 * gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (W.val.1 ∘ Fin.castAdd f)) σ) *
        ((jetSymbolPhase (α ∘ π) (u ∘ π) (Prod.snd ∘ W.val.1 ∘ Fin.natAdd (q+q)) *
          jetWordMultiplier (α ∘ π) (fun i => (W.val.1 (Fin.natAdd (q+q) i)).1.2) (u ∘ π)) *
          ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (anchor (W.val.2 i)))) = _
  rw [hFast,hPos,hJet,hMult,jetSymbolPhase_permute,hAbs]
  simp only [hSrc, item5SourceAt_anchor, test]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
