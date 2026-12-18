-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingMixedLineMass
import Mathlib.Tactic

/-! # Native spatial line budget including flavour-incompatible slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The complete mixed receiving line bound for arbitrary native slot
labels. A forbidden colour or flavour pairing is zero. The pin is
arbitrary, so the eventual spatial sum can use the original tree
orientation even when the white endpoint is a nonroot child. -/
theorem physicalT3_mixedReceiving_lineMass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (κ c₁ cΓ : ℝ) (hc₁ : 0 ≤ c₁)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false k))
    (black white : JetLeg) (receiveB receiveW : Bool) (anchor : Q[T]) :
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let σ := infraredScale (physicalNativeShellChart A).shell k
    let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    let unit (receive : Bool) := if receive then U else 1
    (∑ d : Q[T], ‖(unit receiveB * unit receiveW) * g (black, d + anchor) (white, anchor)‖ *
        Real.exp (κ * Real.sqrt (σ * finiteVolumeJetDistance Γ[T] d))) ≤
      ‖unit receiveB * unit receiveW‖ * (c₁ * σ ^ (black.2.order + white.2.order) / σ) := by
  intro g σ U unit
  obtain ⟨b, m⟩ := black
  obtain ⟨w, m'⟩ := white
  by_cases hc : b.val % 2 = 0 ∧ w.val % 2 = 1 ∧ infraredLabelFlavor b = infraredLabelFlavor w
  · let v := infraredLabelFlavor b
    have hb : b = jetBlackLabel v := by
      apply Fin.ext
      change b.val = 2 * (b.val / 2)
      omega
    have hw : w = jetWhiteLabel v := by
      have hp := hc.2.1
      have hv := congrArg Fin.val hc.2.2
      change b.val / 2 = w.val / 2 at hv
      apply Fin.ext
      change w.val = 2 * (b.val / 2) + 1
      omega
    rw [hb, hw]
    have hp (d : Q[T]) := physicalT3_pairing_sum_mixed_receiving G A k h z
      ((jetBlackLabel v, m), d + anchor) ((jetWhiteLabel v, m'), anchor) receiveB receiveW
    have hmass := physicalT3_pairing_sum_mixed_receiving_weightedMass_le_of_shellBounds
      G A k h z v m m' anchor receiveB receiveW κ c₁ cΓ hm hg
    dsimp only at hp hmass
    simp_rw [hp] at hmass
    exact hmass
  · have hz (d : Q[T]) : g ((b,m),d + anchor) ((w,m'),anchor) = 0 := by
      simp only [g, physicalTorusPairing, hc, ite_false]
    have hs : 0 ≤ σ :=
      div_nonneg (physicalNativeShellChart A).shell.dStar.property.le (by positivity)
    simp only [hz, mul_zero, norm_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg hc₁ (pow_nonneg hs _)) hs)

end TiltedIsing.Impl.RG.Packet3
