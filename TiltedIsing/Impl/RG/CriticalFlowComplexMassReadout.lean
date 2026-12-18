-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # The signed complex mass and the regression -/

public section
namespace TiltedIsing.Impl.RG

/-- An incoming mass `ν / 2` in the outer chart gives `ν / ζ` in
the outgoing outer chart after the field rescaling. -/
private theorem criticalComplexOuterMass_of_incoming_readout
    {p : Fin 2 → ℝ × ℝ} (X : JetKernel p) (s : ℝ) (ζ ν : ℂ) (w : Fin 2)
    (hmass : (X.localReadout s).nu w = ν / 2) :
    ((X.normalize ζ).localReadout (s / 2)).nu w = ζ⁻¹ * ν := by
  calc
    _ = ζ⁻¹ * (X.localReadout (s / 2)).nu w := by
      change (X.normalize ζ).symbol 1 (jetQuadraticLabels w) 0 / (((s / 2 : ℝ)) : ℂ) = _
      rw [X.symbol_normalize]
      simp only [JetKernel.localReadout, show (1 + 1) / 2 = (1 : ℕ) by decide,
        pow_one, mul_div_assoc]
    _ = _ := by
      rw [criticalComplexLocalReadout_halfScale_mass, hmass]
      ring

/-- The signed mass increment of the canonical complex recursion
 (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). The uncontracted endpoint
has carry `ν / ζ` in outer units. The contracting terms are read
from `betaKernel` in those same units before conversion to the
outgoing half chart. The finiteness conditions justify adding
the symbol readouts. -/
theorem sourceCriticalComplexNonreferenceBeta_mass_eq_of_finiteAt
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (j : ℕ) (w : Fin 2)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    letI _sampling : JetSamplingKernel := jetF54SamplingKernel D
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let G := sourceRGIntegration D (criticalComplexShells D z false)
    let P : JetKernelPrescribedHistory :=
      ⟨fun k => ⟨fun f => (H.q k).1 f / 2, (H.q k).2, H.lambda k⟩,
        fun k => if k < j then 1 + z (k + 1) else 1⟩
    let X := G.flowInput D.shell P V j
    let B := G.betaKernel j ζ X
    let s := infraredScale D.shell (j + 1)
    (G.irrelevantFlow D.shell P V j).FiniteAt κ ρ (infraredScale D.shell j) →
    (X.normalize ζ).FiniteAt κ ρ s →
    B.FiniteAt κ ρ s →
    (sourceCriticalComplexNonreferenceBeta D V H j).1 w =
      2 * (B.localReadout s).nu w + (2 / ζ - 2) * (H.q j).1 w := by
  intro z ζ G P X B s hI hX hB
  let sampling : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hmass : (X.localReadout (infraredScale D.shell j)).nu w = (H.q j).1 w / 2 := by
    rw [G.flowInput_localReadout_of_finiteAt D.shell P V j κ ρ hκ hρ hI]
  have hcarry : ((X.normalize ζ).localReadout s).nu w = ζ⁻¹ * (H.q j).1 w := by
    change ((X.normalize ζ).localReadout (infraredScale D.shell (j + 1))).nu w = _
    rw [infraredScale_succ]
    exact criticalComplexOuterMass_of_incoming_readout _ _ _ _ _ hmass
  have hsplit : (G.integration j X).normalize ζ = (X.normalize ζ).add B := by
    apply JetKernel.ext_value
    funext n labels sites
    simp only [B, JetKernelIntegration.integration, JetKernelIntegration.betaKernel,
      JetKernel.normalize, JetKernel.add, mul_add, add_assoc]
  change (((G.integration j X).normalize ζ).localReadout (s / 2)).nu w -
    2 * (H.q j).1 w = _
  rw [criticalComplexLocalReadout_halfScale_mass, hsplit,
    hX.localReadout_add hB hκ hρ hs]
  change 2 * (((X.normalize ζ).localReadout s).nu w + (B.localReadout s).nu w) -
    2 * (H.q j).1 w = _
  rw [hcarry, div_eq_mul_inv]
  ring

/-- Regression for the uncontracted term at `z = 0`. An isolated
incoming mass `ν / 2` read in outgoing outer units and then subjected
to the old engineering subtraction leaves `-ν` (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem criticalComplexMass_outerScaleMass_old_eq_neg
    (D : AdaptedInfraredCutoffData) (j : ℕ) (ν : Fin 2 → ℂ) (w : Fin 2) :
    let L := JetKernel.localize D.shell.p (infraredScale D.shell j)
      ⟨fun f => ν f / 2, 0, 0⟩
    let criticalComplex_outerScaleMass_old (U : JetKernel D.shell.p) :=
      (U.localReadout (infraredScale D.shell (j + 1))).nu w - 2 * ν w
    criticalComplex_outerScaleMass_old (L.normalize (1 + (0 : ℂ))) = -ν w := by
  intro L criticalComplex_outerScaleMass_old
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hmass : (L.localReadout (infraredScale D.shell j)).nu w = ν w / 2 := by
    change ((JetKernel.localize D.shell.p (infraredScale D.shell j)
      ⟨fun f => ν f / 2, 0, 0⟩).localReadout (infraredScale D.shell j)).nu w = _
    rw [JetKernel.localReadout_localize _ _ hs.ne']
  change ((L.normalize (1 + (0 : ℂ))).localReadout (infraredScale D.shell (j + 1))).nu w -
    2 * ν w = _
  rw [infraredScale_succ, criticalComplexOuterMass_of_incoming_readout _ _ _ _ _ hmass]
  simp
  ring

end TiltedIsing.Impl.RG
