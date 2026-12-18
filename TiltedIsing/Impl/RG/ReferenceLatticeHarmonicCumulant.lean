-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedZero
import Mathlib.Tactic

/-! # Finite harmonic zero-transfer cumulant -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The two zero-transfer source insertions are the corresponding density modes. -/
theorem referenceLatticeZeroTransferSources_insertion
    (C : ReferenceLatticeCarrierDatum) (ω : Bool) (i : Fin 2) :
    referenceLatticeCarrierSourceInsertion C (referenceLatticeZeroTransferSources ω i) =
      referenceLatticeCarrierDensityFourier C (if i = 0 then !ω else ω) 0 := by
  by_cases h : i = 0 <;>
    simp [referenceLatticeZeroTransferSources, referenceLatticeCarrierSourceInsertion, h]

/-- The harmonic coefficient is the finite cumulant of two zero modes and
repeated copies of the zero-mode interaction. -/
theorem referenceLatticePolarizedZeroTransfer_harmonic_cumulant
    (C : ReferenceLatticeCarrierDatum) (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet C)
    (ω : Bool) (r : ℕ) :
    referenceLatticePolarizedZeroTransfer C referenceLatticeHarmonicSample ω r =
      C.volume * ((r.factorial : ℂ)⁻¹ *
        (firstSourceCumulantMultilinear
          (gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel C)
            (referenceLatticeCarrierFullKernelDet_ne_zero C)))
          (show Fin 2 ⊕ₗ Fin r → _ from Sum.elim
            (fun i : Fin 2 => referenceLatticeCarrierDensityFourier C
              (if i = 0 then !ω else ω) 0)
            (fun _ : Fin r => C.volume •
              (referenceLatticeCarrierDensityFourier C true 0 *
                referenceLatticeCarrierDensityFourier C false 0)))) := by
  let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel C)
    (referenceLatticeCarrierFullKernelDet_ne_zero C)
  let X : Fin 2 ⊕ₗ Fin r → _ := Sum.elim
    (fun i => referenceLatticeCarrierSourceInsertion C (referenceLatticeZeroTransferSources ω i))
    (fun _ => referenceLatticeCarrierInteraction C 1 referenceLatticeHarmonicSample)
  have hE : E 1 = 1 := by
    simp [E, gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hlog := referenceDensityLog_apply E hE X
  change C.volume * ((r.factorial : ℂ)⁻¹ *
    (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin 2 ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ₗ Fin r)))) = _
  rw [hlog]
  congr 2
  apply congrArg (firstSourceCumulantMultilinear E)
  funext i
  change Fin 2 ⊕ Fin r at i
  cases i with
  | inl i => exact referenceLatticeZeroTransferSources_insertion C ω i
  | inr i => simpa [X] using referenceLatticeCarrierInteraction_harmonic C 1 h0

end TiltedIsing.Impl.RG
