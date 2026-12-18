-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialKernel
import Mathlib.Tactic

/-! # Independence of the matched fast integration from the chart witnesses -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving setup depends only on the bare chart, outer scale
and parameter value. The quantitative witnesses used to certify the
chart domain do not enter the setup (§5.4.3 [`sec:physical-matching`]). -/
theorem witnessMoving_sourceFastSetup_eq_of_chart
    (F G : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (u : DressedSourceParameter G.toSmall.s₀.1 G.toSmall.bStar)
    (hchart : F.source.chart = G.source.chart)
    (hs : F.s₀ = G.s₀) (hz : z.val = u.val) :
    sourceFastSetup F z = sourceFastSetup G u := by
  change dressedSourceSetupAt F.source F.s₀ z.val _ =
    dressedSourceSetupAt G.source G.s₀ u.val _
  unfold dressedSourceSetupAt
  congr 1
  all_goals first
    | exact hs
    | exact hz
    | exact congrArg DressedDispersionFamilyChartData.D hchart
    | exact congrArg (fun B => B.p 0) hchart
    | exact congrArg DressedDispersionFamilyChartData.chi hchart
    | exact congrArg (fun B => fun k => B.D.μ (physicalPlaneToComplex k)) hchart

/-- The physical site covariance uses the same diagonal and phases for
every admissible witness of the same matched setup. -/
theorem witnessMovingPhysicalSiteCovariance_eq_of_setup
    (T : RGTorusShape) (F G : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (u : DressedSourceParameter G.toSmall.s₀.1 G.toSmall.bStar)
    (y : Fin 3 → ℂ) (h : sourceFastSetup F z = sourceFastSetup G u) :
    witnessMovingPhysicalSiteCovariance T F z y =
      witnessMovingPhysicalSiteCovariance T G u y := by
  simp only [witnessMovingPhysicalSiteCovariance, witnessMovingFastQuotient, h]

set_option backward.isDefEq.respectTransparency false in
/-- The unit-weight marked quotient is invariant under changing the
witness of the matched setup at a common exterior cutoff. -/
theorem witnessMovingUnitSpatialKernel_eq_of_setup
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : Lozenge.QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F G : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (u : DressedSourceParameter G.toSmall.s₀.1 G.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → Lozenge.QuotientHexVertex (rgPeriodLattice T.basis))
    (h : sourceFastSetup F z = sourceFastSetup G u) :
    witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out =
      witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs G u cut y c out := by
  simp only [witnessMovingUnitSpatialKernel, witnessMovingSpatialKernel,
    witnessMovingPhysicalSiteCovariance_eq_of_setup T F G z u y h]

/-- The cutoff profile, bare weights, and exterior radius determine the
cutoff package. In particular, choosing another proof of the analytic
cutoff clauses leaves the torus inputs unchanged. -/
theorem witnessMoving_torusFirstStepCutoff_eq_of_profile
    (C D : TorusFirstStepCutoff)
    (hw : C.cutoff.weights = D.cutoff.weights)
    (hd : C.cutoff.d.val = D.cutoff.d.val)
    (hp : C.profile = D.profile) : C = D := by
  have hc : C.cutoff.chi = D.cutoff.chi := by
    funext k
    apply Complex.ofReal_injective
    rw [C.usesProfile k, D.usesProfile k, hw, hd, hp]
  have hd' : C.cutoff.d = D.cutoff.d := Subtype.ext hd
  rcases C with ⟨⟨cw, cd, cc, _, _, _, _, _⟩, cp, _, _, _, _⟩
  rcases D with ⟨⟨dw, dd, dc, _, _, _, _, _⟩, dp, _, _, _, _⟩
  dsimp only at hw hd' hp hc
  subst dw dd dp dc
  rfl

end TiltedIsing.Impl.Transfer
