-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityReferenceVolume

/-! # Calibrated first-label columns of the mixed reference scalar -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset Metric TiltedIsing.Impl.RG GMT20Parameters TwoBlock
open scoped Topology

/-- The finite mixed scalar splits into the actual joint initial
remainder and unit births weighted by the calibrated finite density.
The outgoing probe and the inserted unit use the same field units. -/
theorem nativeReceivingMixed_scalar_eq_calibratedColumns
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (H₀ : Alg (irDim (packet7InitialRadius D) L)) (j : ℕ) :
    let X₀ := nativeCalibratedInsertion D g w L 0
    let X := nativeReceivingPairHistory D g L Y X₀ H₀
    let T := fun t => nativeReceivingPairStep D g L t (Y t)
    let read := fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _)
    let unit := fun t => (nativeSourceUnit D g w L t, 0)
    let R := trimSourceTransfer T read unit
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    emit (X j) =
      emit (sourceRemainderEvolution R 0 j ((X₀, H₀) - nativeFiniteDensity D g w L 0 • unit 0)) +
        ∑ t ∈ range (j + 1), nativeFiniteDensity D g w L t *
          emit (if t = j then unit j else
            sourceRemainderEvolution R (t + 1) j (R t (unit t))) := by
  have h := nativeReceivingMixed_scalar_eq_signed_columns D g L Y
    (nativeCalibratedInsertion D g w L 0) H₀
    (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) j
  dsimp only at h ⊢
  simpa only [nativeReceivingPairHistory_probe_eq_nativeFiniteDensity] using h

/-- Take the thermodynamic limit of the signed columns on the momentum
ball. The finite scalar and both sets of columns are observations of
the same mixed history with the same second label and joint endpoint. -/
theorem scalarColumns_of_calibratedMixedVolumeLimits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {R B : ℝ} (hB : 0 ≤ B)
    (Y : (L : ℝ) → (ℝ × ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (H₀ : (L : ℝ) → (ℝ × ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (S initial : ℕ → (ℝ × ℝ) → ℂ) (column : ℕ → ℕ → (ℝ × ℝ) → ℂ)
    (hDensity : ∀ t, Tendsto (fun L => nativeFiniteDensity D g w L t) atTop
      (𝓝 (packet7C3ComplexDensity D g t w))) :
    let seed (L : ℝ) := nativeCalibratedInsertion D g w L 0
    let unit (L : ℝ) (t : ℕ) :=
      (nativeSourceUnit D g w L t, (0 : Alg (irDim (packet7InitialRadius D) L)))
    let transfer L p t := nativeReceivingPairStep D g L t (Y L p t)
    let trim L p := trimSourceTransfer (transfer L p)
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _)) (unit L)
    let emit L p j := scalarPart.comp (nativeReceivingMixed D g L j (Y L p j))
    let observed L j p := emit L p j (nativeReceivingPairHistory D g L (Y L p) (seed L) (H₀ L p) j)
    let initialL L j p := emit L p j (sourceRemainderEvolution (trim L p) 0 j
      ((seed L, H₀ L p) - nativeFiniteDensity D g w L 0 • unit L 0))
    let columnL L j t p := emit L p j (if t = j then unit L j else
      sourceRemainderEvolution (trim L p) (t + 1) j (trim L p t (unit L t)))
    (∀ j p, p ∈ ball 0 R → Tendsto (fun L => observed L j p) atTop (𝓝 (S j p))) →
    (∀ j p, p ∈ ball 0 R → Tendsto (fun L => initialL L j p) atTop (𝓝 (initial j p))) →
    (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R →
      Tendsto (fun L => columnL L j t p) atTop (𝓝 (column j t p))) →
    (∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop, ‖initialL L j p‖ ≤ B * decay (1 / 4) ^ j) →
    (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R → ∀ᶠ L in atTop,
      ‖columnL L j t p‖ ≤ B * decay (1 / 4) ^ (j-t)) →
    Nonempty (Packet7R1ScalarColumns (fun t => packet7C3ComplexDensity D g t w) S R) := by
  intro seed unit transfer trim emit observed initialL columnL hShell hInitial hColumn
    hInitialBound hColumnBound
  refine scalarColumns_of_signedVolumeLimits hB (fun L => nativeFiniteDensity D g w L)
    observed initialL columnL hDensity hShell hInitial hColumn (fun j p _ => ?_)
    hInitialBound hColumnBound
  exact Eventually.of_forall fun L => nativeReceivingMixed_scalar_eq_calibratedColumns
    D g w L (Y L p) (H₀ L p) j

end TiltedIsing.Impl.Reference.Packet7R1
