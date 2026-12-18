-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSourceCenter
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickFiniteSpectra

/-! # Fourier expansion of a fixed sourced lattice matching -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- On the ordered offset carrier, the signed Fourier test of a matching
uses the exact dressed lines at each pair of jet labels. Moving each
source with its owner contributes an offset phase and adds its momentum
to the owner's center charge. The absolute offset bound allows the
finite reciprocal sum to be taken outside the offset series. -/
theorem routeB_sourcedMatching_tsum_jets_eq_branchIntegral
    {I : Type*} [Countable I]
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (black white : I → Fin q → JetMultiIndex) (b c : I → Fin q → Fin 2 → ℤ)
    (a : Fin r → ReferenceSamplingPlane) (owner : Fin m → Fin r)
    (η : Fin m → ReferenceSamplingPlane) (offset : I → Fin m → Fin 2 → ℤ)
    (W : I → ℂ) (hW : Summable (fun i => ‖W i‖)) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a' (v : Fin r) := a v + ∑ l, if owner l = v then η l else 0
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line (i : I) e := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1))
      none j (referenceLatticeOrientedFlavor D (w e)) (black i (σ e)) (white i e) hz
    let f (i : I) e := (line i e).propagator.spectrum (D'.cutoffConvention hdet)
    let δ i e := b i (σ e) - c i e
    let W' (i : I) := (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset i l))) * W i
    (∑' i, ∑' x : {x : Fin r → (Fin 2 → ℤ) // x root = 0},
      let ξ : Fin (q + q) → JetLeg × (ℤ × ℤ) :=
        Fin.append
          (fun e => ((jetBlackLabel (w (σ.symm e)), black i e),
            (x.val (A.blackVertex e) 0 + b i e 0, x.val (A.blackVertex e) 1 + b i e 1)))
          (fun e => ((jetWhiteLabel (w e), white i e),
            (x.val (A.whiteVertex e) 0 + c i e 0, x.val (A.whiteVertex e) 1 + c i e 1)))
      (Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (x.val (owner l) + offset i l))) *
        (W i * gaussianMomentCoefficient (jetKernelOneStepCovariance
          (sourceRGShellPairing D (criticalComplexShells D z true j)).value ξ) σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∫ k, ∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
          ∑' i, W' i * ∏ e, Complex.exp
            (referenceLatticeFourierPairing (G.imageRoute a' k h e) (δ i e)) *
              f i e (G.imageRoute a' k h e) := by
  intro G a' D' hdet line f δ W'
  have hW' : Summable (fun i => ‖W' i‖) := by
    simpa only [W', norm_mul, norm_prod, referenceLatticeFourierPairing_exp_norm,
      Finset.prod_const_one, one_mul] using hW
  have hmain := coefficientRgComplexReferenceMatching_tsum_jets_eq_integral D z j hz A root σ w
    black white b c a' W' hW' hc
  refine Eq.trans ?_ (hmain.trans ?_)
  · apply tsum_congr
    intro i
    apply tsum_congr
    intro x
    dsimp only
    rw [routeB_allocatedSource_phase referenceLatticeFourierPairing a owner η (offset i) x.val]
    dsimp only [a', W']
    ac_rfl
  · apply congrArg (((Equiv.Perm.sign σ : ℤ) : ℂ) * ·)
    apply integral_congr_ae
    filter_upwards with k
    let J := (Fin q → JetMultiIndex) × (Fin q → JetMultiIndex)
    let g (i : I) : J := (black i, white i)
    let F (l : J) (e : Fin q) (p : ReferenceSamplingPlane) :=
      ((coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
        (referenceLatticeOrientedFlavor D (w e)) (l.1 (σ e)) (l.2 e) hz).propagator.spectrum
        (D'.cutoffConvention hdet)) p
    convert G.tsum_routedLoopProduct_eq_imageSum a' δ F g W' hW' k using 1 <;> congr!

end TiltedIsing.Impl.RG
