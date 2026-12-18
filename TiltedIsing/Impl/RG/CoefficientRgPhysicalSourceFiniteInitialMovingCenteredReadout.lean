-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialCenteredMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDerivative

/-! # Exact raw readout of the single-edge source coefficient -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- In the centered raw coordinates the actual first derivative is the
multiplicity-one signed support coefficient, including the original
field order and the physical Fermi phase. The source-marked norm
justifies differentiation before taking the raw readout
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepCenteredSourceField_deriv_zero_eq_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (n : ℕ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    deriv (fun t => coefficientRgFirstStepCenteredSourceField w p e t n α x) 0 =
      coefficientRgZeroJetRaw
        (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => w S (Finsupp.single e 1)) p)
        n α (fun j => x j + (-(firstTreePlanarOccurrence (blackVertex e.1)).2)) := by
  have h := congrFun (congrFun (congrFun
    (coefficientRgFirstStepSourceField_oneSource_of_markedNorm w a c ρ hρ hw p e) n) α)
    (fun j => x j + (-(firstTreePlanarOccurrence (blackVertex e.1)).2))
  have hdir (t : ℂ) : t • (show CoefficientRgFiniteSource {e} from fun _ => 1) = fun _ => t := by
    funext i
    simp
  simpa only [coefficientRgFirstStepCenteredSourceField, sourceRGRawOneSource, hdir] using h

end TiltedIsing.Impl.RG
