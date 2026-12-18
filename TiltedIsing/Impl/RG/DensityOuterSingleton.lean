-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDerivative

/-! # The first-step singleton input to the corrected density -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal NNReal

/-- The outer singleton input to the covariance correction is the
ordered zero-jet lift of the multiplicity-one signed bulk kernel. -/
theorem firstStepOrderedSourceEndpoint_singleton_eq_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) :
    firstStepOrderedSourceEndpoint w p (e, []) =
      coefficientRgZeroJetRaw
        (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => w S (Finsupp.single e 1)) p) := by
  classical
  rw [← coefficientRgFirstStepSourceField_oneSource_of_markedNorm w a c ρ hρ hw p e]
  funext n α x
  let G := fun t : CoefficientRgFiniteSource {e} =>
    coefficientRgFirstStepSourceField w p t n α x
  have ha : ∀ u ∈ (e, ([] : SourceWord)).1 :: (e, ([] : SourceWord)).2,
      u ∈ ({e} : Finset CoefficientRgEdge) := by
    simp
  rw [firstStepOrderedSourceEndpoint_eq_readout_of_markedNorm w p a c ρ hρ hw
    (e, []) {e} ha n α x]
  let v : CoefficientRgFiniteSource {e} := fun _ => 1
  have hBasis (i : Fin 1) :
      Pi.single (⟨[e].get i, ha _ (List.get_mem _ _)⟩ : ({e} : Finset CoefficientRgEdge)) 1 = v := by
    funext u
    have hEq : u = ⟨[e].get i, ha _ (List.get_mem _ _)⟩ :=
      Subtype.ext ((Finset.mem_singleton.mp u.property).trans
        (Finset.mem_singleton.mp (ha _ (List.get_mem _ _))).symm)
    rw [hEq, Pi.single_eq_same]
  obtain ⟨P, R, hG⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ hw p {e} n α x
  have hLinear : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℂ))).smul_const v
  have hChain : HasDerivAt (fun t : ℂ => G (t • v)) (fderiv ℂ G 0 v) 0 :=
    hG.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLinear (zero_smul _ _).symm
  simp only [sourceRGRawOneSource, coefficientRgSourceTaylorReadout, hBasis]
  change ((Nat.factorial 1 : ℂ)⁻¹) * iteratedFDeriv ℂ 1 G 0 (fun _ => v) =
    deriv (fun t : ℂ => G (t • v)) 0
  simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_one_apply]
    using hChain.deriv.symm

end TiltedIsing.Impl.RG.Packet3
