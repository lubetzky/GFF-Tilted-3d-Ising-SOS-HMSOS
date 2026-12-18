-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import Mathlib.LinearAlgebra.Determinant

/-! # The physical base point for moving reference cancellation -/

public section

namespace TiltedIsing.Impl.RG

/-- Statement (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The Kasteleyn source tie and the six equalities in `hphysical` are those of the
physical outer-cutoff construction. The parameter ball `|y| ≤ b⋆ s₀` contains
zero, so its chart supplies the base point for S2 at the same outer scale and
profile. The radius `ε * Δmin` and constant `C / Δmin` serve every member and
every shell. This step discharges the base-chart premise of
`criticalMovingReferenceBeta_uniform_of_S2`. The determinant scaling and lower
bound remain explicit in this helper. -/
theorem criticalMovingReferenceBeta_uniform_of_S2_and_physicalCharts
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hphysical : ∀ y,
      let P := sourceFastSetup F y
      (D y).shell.dStar = F.s₀ ∧
      movingFirstStepFermiPoints F y = (D y).shell.p ∧
      (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
      (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
      (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
      (∀ q, (D y).shell.chi q = P.chi q))
    (B₀ : ℝ → ℕ → ℝ) (Δmin : ℝ) (hmin : 0 < Δmin)
    (hΔ : ∀ y, Δmin ≤ |LinearMap.det (D y).A.toLinearEquiv.toLinearMap|)
    (hscale : ∀ y t j,
      let Δ := |LinearMap.det (D y).A.toLinearEquiv.toLinearMap|
      normalizedPureReferenceBeta (D y) (fun _ => t) j = Δ * B₀ (t / Δ) j) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      (∀ t, |t| ≤ ε → ∀ j, |B₀ t j| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) ∧
      ∀ y t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  have hchart (y) : S2PhysicalChart F y (D y) := by
    obtain ⟨hs, hp, hd, hl, hA, hχ⟩ := hphysical y
    exact ⟨hs, hp.symm, hd, hl, hA, hχ⟩
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  obtain ⟨ε, C, hε, hC, hbase, hbound⟩ := criticalMovingReferenceBeta_uniform_of_S2
    S2 w F hsource D ⟨y₀, hchart y₀⟩ B₀ Δmin hmin
    (fun y _ => hΔ y) (fun y _ => hscale y)
  exact ⟨ε, C, hε, hC, hbase, fun y => hbound y (hchart y)⟩

end TiltedIsing.Impl.RG
