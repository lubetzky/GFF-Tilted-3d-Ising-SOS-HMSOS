-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceRootedActivity
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletHistorySum
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootedMass
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Uniform reserved roots for the mixed regular ultraviolet activity -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Filter
open scoped Classical ENNReal Topology

/-- On a fixed admissible family, the canonical regular interaction activity
and the saturated free-edge activity have reserved tree mass at most one.
The radius is fixed using the common row norm and free-edge slot cost. The
bound holds at each quotient vertex, uniformly in the twist, torus, support,
and the first-step data with that row bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_regularReservedRoots_of_rowMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure a rowMass Rfree : ℝ) (hp : 0 < pressure) (ha : a ≤ F.cstar)
    (hrowMass : 0 < rowMass) (hfree : 0 < Rfree) :
    let η := pressure / 64
    ∃ r : ℝ, 0 < r ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
      (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (T : RGTorusShape) (hT : T ∈ F.tori),
      ∀ (S : Finset (RGTorusEdgeOrbit T)) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
        (∀ j, ‖y j‖ = 1) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
        Cf.rowMass ≤ rowMass →
      let mode := lastModeUVModeSupportEquiv T
      let edge x z := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T)
        (mode x) (mode z)
      let base := lastModeUV_regularInteractionActivity Q hT K pressure a ha
      let activity := torusFirstTreesCombinedActivity (F := S) w y (fun _ => (ρ : ℂ))
        (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
        (ENNReal.ofReal (Rfree ^ 2))
      let support := torusFirstTreesInputSupport (T := T) (F := S)
      ∀ x, firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) edge x ≤ 1 := by
  intro η
  let u := pressure / 32
  let G := 8 * rowMass
  have hη : 0 < η := by dsimp only [η]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hres : u + 2 * η = pressure / 16 := by dsimp only [η, u]; ring
  obtain ⟨δ, r, hδ, hr, hbudget⟩ :=
    hmsosSampledUVReservedRoots_of_interactionMass G (Rfree ^ 2) u η hG (by positivity) hu hη
  obtain ⟨C, c, _, hc, hbase⟩ := lastModeUV_regularInteractionActivity_rootMass F K pressure hp a ha
  have hsmall : ∀ᶠ β : ℝ in atTop, C * Real.exp (-c * Real.rpow β (2 / 5)) ≤ δ :=
    (firstBulkRate_tendsto_zero C c hc).eventually (eventually_le_nhds hδ)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hbase, hsmall] with β hbase hsmall
  intro hβ ξ hξ Q T hT S w y hy ρ hρ hρr ι Cf D hD mode edge base activity support
  have hedge (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' z, edge x z) ≤ ENNReal.ofReal G := by
    let Γ := torusFirstStepModePeriodLattice T
    change (∑' z, 2 * lastMode_movingVacuumSupportEdge D Γ (mode x) (mode z)) ≤ _
    rw [mode.tsum_eq (fun v => (2 : ℝ≥0∞) * lastMode_movingVacuumSupportEdge D Γ (mode x) v),
      ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left ((lastMode_movingVacuumSupportEdge_bounds D Γ).2 (mode x)) bot_le).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [G]
    linarith only [hD]
  refine hbudget T S w y hy (fun _ => (ρ : ℂ)) (fun _ => ?_) edge hedge base (fun x => ?_)
  · simpa only [Complex.norm_real, Real.norm_of_nonneg hρ] using hρr
  · rw [hres]
    exact (hbase hβ ξ hξ Q T hT x).trans (ENNReal.ofReal_le_ofReal hsmall)

end TiltedIsing.Impl.Transfer

end
