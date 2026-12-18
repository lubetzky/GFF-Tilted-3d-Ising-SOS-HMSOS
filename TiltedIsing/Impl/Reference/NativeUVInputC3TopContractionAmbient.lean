-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.Reference.NativeUVInputC3AmbientBand
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness

/-! # The fixed transported contraction and its unrestricted Fourier tests -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

private theorem topShellBlockContraction_eq_of_ambient
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (hh : h ≤ (M+1 : ℕ)) (hk : k ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopShellBlockContraction L hL top M (M+1) h k v S layout χ u α =
      nativeUVC3TopShellBlockContraction L hL top M ambient h k v S layout χ u α := by
  classical
  unfold nativeUVC3TopShellBlockContraction
  dsimp only
  split
  · apply congrArg (fun W : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => (_ : ℝ) • W)
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
    by_cases hκ : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hκ]
      split
      · congr 2
        funext x
        exact congrArg ((monomialBasis d).coord u)
          (nativeUVC3PlacedCumulant_eq_of_ambient_le L hL (M+1) ambient h k
            hh hk hambient β κ _ x)
      · rfl
    · simp only [dite_eq_right hκ]
  · rfl

/-- The restored upper coefficients are fixed signed measures. Only
the auxiliary contraction covariance uses the probe carrier, whose
additional modes have zero integrated covariance. -/
theorem nativeUVC3TopConnectedShellContraction_eq_of_ambient
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (hh : h ≤ (M+1 : ℕ)) (hk : k ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α =
      nativeUVC3TopConnectedShellContraction (r := r) L hL top M ambient h k v χ u α := by
  classical
  unfold nativeUVC3TopConnectedShellContraction
  exact Finset.sum_congr rfl fun S _ =>
    topShellBlockContraction_eq_of_ambient L hL top M ambient h k hh hk hambient v
      S.val _ χ u α

/-- Equality of the transported full-cell signed shell measures,
including their coefficients supported on coincidence sets. -/
theorem nativeUVC3TopFullCoefficient_eq_shellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h k : ℤ)
    (hh : h ≤ (M+1 : ℕ)) (hk : k ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j =
      nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α := by
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j
  let ν := nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α
  have : IsFiniteMeasure W.variation := topFullCoefficient_finiteVariation L hL v hv top h M χ α j
  have hW := nativeUVC3TopFullCoefficient_ae_central L hL v hv χ α top h M j (r := r)
  obtain ⟨hfin, hν⟩ := nativeUVC3TopConnectedShellContraction_finite_central
    (r := r) L hL top M (M+1) h k v hv χ u α
  have : IsFiniteMeasure ν.variation := hfin
  change W = ν
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α hW hν
  intro ambient hambient p l g
  rw [nativeUVC3TopConnectedShellContraction_eq_of_ambient L hL top M ambient h k
    hh hk hambient v χ u α]
  exact nativeUVC3TopFullCoefficient_pair_fourier_eq_shellContraction
    (r := r) L hL top M ambient h k hh hk hambient v hv χ u j α p l

end TiltedIsing.Impl.Reference
