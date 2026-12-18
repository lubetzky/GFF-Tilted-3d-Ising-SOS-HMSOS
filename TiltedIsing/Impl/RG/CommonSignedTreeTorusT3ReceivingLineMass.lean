-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingCovariance
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellLineBound
import Mathlib.Tactic

/-! # Quotient spatial mass of a regrouped inherited line -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The spatially weighted line mass after summing both receiving
fibres. One original endpoint is pinned, and the sum over the other
uses the native quotient line estimate. -/
theorem physicalT3_preparedBoth_pairing_weightedMass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (v : Fin 2) (m m' : JetMultiIndex) (anchor : Q[T]) (κ c₁ cΓ : ℝ)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false k)) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let s := infraredScale (physicalNativeShellChart A).shell k
    let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    (∑ d : Q[T], ‖∑ x : Q[T], ∑ y : Q[T],
      physicalT3PreparedSiteSlot G A k z ((b, m), d + anchor) x *
      physicalT3PreparedSiteSlot G A k z ((w, m'), anchor) y *
      g ((b, JetMultiIndex.zero), x) ((w, JetMultiIndex.zero), y)‖ *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ[T] d))) ≤
      ‖U‖ ^ 2 * (c₁ * s ^ (m.order + m'.order) / s) := by
  intro b w g s U
  let τ := G.flavorTwist A v
  let D := physicalNativeShellChart A
  let f := criticalComplexShells D (physicalShellRatio h) false k
  have hτ : ∀ x, ‖τ x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one A.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) v
  have hp (d : Q[T]) :
      ‖g ((b, m), d + anchor) ((w, m'), anchor)‖ =
        ‖jetFiniteVolumeShellJet Γ[T] τ (f v) v m m' d‖ := by
    have hv : g ((b, m), d + anchor) ((w, m'), anchor) =
        physicalTorusGaugeShell Γ[T] τ A k h v m m' d := by
      fin_cases v <;>
        simp [g, b, w, τ, physicalTorusPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    rw [hv]
    unfold physicalTorusGaugeShell
    rw [norm_mul, hτ, one_mul, physicalTorusRegularShell_eq_grid]
  have hreg (d : Q[T]) :
      (∑ x : Q[T], ∑ y : Q[T],
        physicalT3PreparedSiteSlot G A k z ((b, m), d + anchor) x *
        physicalT3PreparedSiteSlot G A k z ((w, m'), anchor) y *
        g ((b, JetMultiIndex.zero), x) ((w, JetMultiIndex.zero), y)) =
        U ^ 2 * g ((b,m), d + anchor) ((w,m'), anchor) :=
    physicalT3_preparedBoth_sum_pairing G A k h z v m m' (d + anchor) anchor
  simp_rw [hreg, norm_mul, norm_pow, hp, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sourceRGShellBounds_grid_line_le Γ[T] τ hτ D k κ c₁ cΓ f v m m' hm hg) (by positivity)

end TiltedIsing.Impl.RG.Packet3
