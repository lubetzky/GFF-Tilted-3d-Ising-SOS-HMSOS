-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityGasCarrier
public import TiltedIsing.Impl.Sos.OverlapGasLocalTV

/-! # Exact full-fiber and restricted SOS component laws
Proposition 6.18 [`prop:sos-conditional-locality`]. Full types are actual complete
connected histories; the full law is proved to have the physical
Boltzmann mass at every full two-step history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance localityLawsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- Full complete histories, sampled with their actual physical weight. -/
def sosCompleteHistoryPMF (hβ : sosKernelTemperatureThreshold ≤ β) :
    PMF (twoStepHistory n Θ₁ Θ₂ φ hφ) :=
  (Overlap.TypeGas.lawPMF (sosOverlapFullLaw B φ hφ hβ)).map
    (sosHistory_overlapFullEquiv B φ hφ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The full overlap-gas law is exactly the physical SOS fiber law at
each complete history, with the complete fiber normalizer. -/
theorem sosCompleteHistoryPMF_apply (hβ : sosKernelTemperatureThreshold ≤ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosCompleteHistoryPMF B φ hφ hβ h =
      ENNReal.ofReal (Real.exp (-β * h.excess)) *
        (∑' k : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-β * k.excess)))⁻¹ := by
  let e := sosHistory_overlapFullEquiv B φ hφ
  unfold sosCompleteHistoryPMF
  rw [PMF.map_apply,tsum_eq_single (e h)]
  · simp only [e,Equiv.symm_apply_apply,if_true]
    rw [Overlap.TypeGas.lawPMF_apply,sosOverlapGas_partition_eq]
    exact congrArg (fun t : ENNReal => t *
      (∑' k : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β*k.excess)))⁻¹)
        (sosHistory_overlapGasEquiv_weight B φ hφ h).symm
  · intro F hF
    apply if_neg
    intro hh
    apply hF
    have he : e h = F := by simpa only [e,Equiv.apply_symm_apply] using congrArg e hh
    exact he.symm

/-- Complete component types whose enlarged patterns meet the observation set. -/
def sosObservedComponentTypes
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Set (SosOverlapComponent B φ hφ) :=
  {d | ¬ Disjoint (periodicPatternSupport n Θ₁ Θ₂ d.1) A}

/-- Complete components whose entire enlarged pattern is allowed by Ω. -/
def sosAllowedComponentTypes (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Set (SosOverlapComponent B φ hφ) := {d | d.1 ⊆ Ω}

/-- Conditional law of the full complete local component list R_A. -/
def sosCompleteLocalComponentLaw (hβ : sosKernelTemperatureThreshold ≤ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    PMF (Finset (SosOverlapComponent B φ hφ)) :=
  (Overlap.TypeGas.lawPMF (sosOverlapFullLaw B φ hφ hβ)).map
    (fun F => Overlap.TypeGas.localTypeList (sosObservedComponentTypes B φ hφ A) F.1.1)

/-- K_{A,r} on complete component marks, with Ω the radius-r pattern
window. Each allowed component keeps precisely its original physical activity. -/
def sosCompleteRestrictedComponentLaw (hβ : sosKernelTemperatureThreshold ≤ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) : PMF (Finset (SosOverlapComponent B φ hφ)) :=
  (Overlap.TypeGas.lawPMF (sosOverlapRestrictedLaw B φ hφ hβ
    (sosAllowedComponentTypes B φ hφ Ω))).map
      (fun F => Overlap.TypeGas.localTypeList (sosObservedComponentTypes B φ hφ A) F.1.1)

end
end TiltedIsing.Impl.Sos
end
