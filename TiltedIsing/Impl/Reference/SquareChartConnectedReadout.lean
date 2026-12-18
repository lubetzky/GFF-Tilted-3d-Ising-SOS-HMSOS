-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Tactic

/-! # Masked readout of a reconstructed native connected tuple -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- For each ordered tuple of native input labels, restore the signed
subset measures and use the outgoing-mask reconstruction. Their sum is
the normalized, field-divided native Gaussian cumulant at the retained
coordinate. This works with no source or with a distinguished source
among the incident vertices. -/
theorem nativeSquareConnectedTuple_maskedCoord_of_subsetRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K := ∀ i, Finset (Fin (f i))
    ∀ (n : K → ℕ) (γ : ∀ k, Fin (n k) → Bool × Bool)
      (d : ∀ k, Fin (n k) → List (Fin 2))
      (A₀ A : ∀ k, VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (A₀ k).variation] (ζ : ℂ)
      (u : Finset (Fin (4*irDim c L))),
      let read := (basis _).coord u
      let Q := nativeReceivingLowModeProjection c L (j+1)
      let W (k : K) := nativeSuccessorPairedJetWord c L T a (γ k) (d k)
      let test (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2)) :=
        nativeOrdinaryLabelledRetainedRead c L T a read α (fun l => (ds l).map ![(1,0),(0,1)])
      read 1 = 0 →
      (∀ Y, read (Q Y) = read Y) →
      (∀ q α ds (x : Fin q → ℝ × ℝ) z, test q α ds (fun i => x i+z) = test q α ds x) →
      (∀ k, Q (W k (A k)) = Q (rescaleEven ζ (W k (A₀ k)))) →
      (∀ k, (∫ᵛ y, test (n k) (γ k) (d k) (y ∘ Sum.inl)
          ∂[ContinuousLinearMap.mul ℝ ℂ; A₀ k]) =
        (r.factorial : ℂ)⁻¹ * nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U k
          (fun q α ds y => test q α ds (y ∘ Sum.inl))) →
      let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
      let input i := nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)
      (∑ k, read (Q (W k (A k)))) =
        (r.factorial : ℂ)⁻¹ * read (Q (rescaleEven ζ
          (phiEmbed (gaussianCovarianceJointCumulant cov (fun i => splitAlg (substitute (input i))))))) := by
  classical
  intro c T a K n γ d A₀ A _ ζ u read Q W test h0 hQ hShift hLift hPair cov input
  have hRow (k : K) : read (W k (A₀ k)) =
      (T : ℂ)^2 * ((r.factorial : ℂ)⁻¹ * nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U k
        (fun q α ds y => test q α ds (y ∘ Sum.inl))) := by
    rw [← hPair k]
    exact (coord_nativeSuccessorPairedJetWord c L T a (γ k) (d k) (A₀ k) u).trans
      (nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u (γ k) (d k) (A₀ k)
        (hShift (n k) (γ k) (d k)))
  have hRaw : read (phiEmbed (gaussianCovarianceJointCumulant cov
      (fun i => splitAlg (substitute (input i))))) =
      (T : ℂ)^2 * ∑ k, nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U k
        (fun q α ds y => test q α ds (y ∘ Sum.inl)) :=
    (nativeMixedPairedJetWords_cumulant_eq_integral c L T a β dirs U cov read).trans
      (nativeMixedLabelledRestoredCumulant_pair_eq_torusSubsetSum_of_translate
        D g j hL hf 0 β dirs keep U read h0 hShift)
  have hScale (Y : Alg (irDim c L)) : read (rescaleEven ζ Y) = ζ^(u.card/2) * read Y :=
    coord_rescaleEven ζ Y u
  simp_rw [hLift, hQ, hScale, hRow, hRaw, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
