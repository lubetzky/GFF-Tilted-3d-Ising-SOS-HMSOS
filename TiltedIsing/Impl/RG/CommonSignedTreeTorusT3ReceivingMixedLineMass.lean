-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingPhysicalHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingLineMass
import Mathlib.Tactic

/-! # Spatial mass of a regular line with either endpoint inherited -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The physical shell line bound applies after the complete receiving sum.
Each inherited occurrence contributes one field unit and the original
derivative order. The anchored sum is over one relative quotient position. -/
theorem physicalT3_pairing_sum_mixed_receiving_weightedMass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (v : Fin 2) (m m' : JetMultiIndex) (anchor : Q[T]) (receiveB receiveW : Bool)
    (κ c₁ cΓ : ℝ)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false k)) :
    let f (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      if receive then physicalT3PreparedSiteSlot G A k z p x else if x = p.2 then 1 else 0
    let slot (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      ((p.1.1, if receive then JetMultiIndex.zero else p.1.2), x)
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let s := infraredScale (physicalNativeShellChart A).shell k
    let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    let b (d : Q[T]) : JetLeg × Q[T] := ((jetBlackLabel v, m), d + anchor)
    let w : JetLeg × Q[T] := ((jetWhiteLabel v, m'), anchor)
    (∑ d : Q[T], ‖∑ x, ∑ y, f receiveB (b d) x * f receiveW w y *
      g (slot receiveB (b d) x) (slot receiveW w y)‖ *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ[T] d))) ≤
      ‖(if receiveB then U else 1) * (if receiveW then U else 1)‖ *
        (c₁ * s ^ (m.order + m'.order) / s) := by
  intro f slot g s U b w
  have hbase (d : Q[T]) := physicalT3_preparedBoth_sum_pairing G A k h 0 v m m' (d + anchor) anchor
  simp only [add_zero, Complex.one_cpow, ite_self, one_pow, one_mul] at hbase
  have hmass := physicalT3_preparedBoth_pairing_weightedMass_le_of_shellBounds
    G A k h 0 v m m' anchor κ c₁ cΓ hm hg
  simp only [add_zero, Complex.one_cpow, ite_self, norm_one, one_pow, one_mul, hbase] at hmass
  have hp (d : Q[T]) :
      (∑ x, ∑ y, f receiveB (b d) x * f receiveW w y *
        g (slot receiveB (b d) x) (slot receiveW w y)) =
        (if receiveB then U else 1) * (if receiveW then U else 1) * g (b d) w :=
    physicalT3_pairing_sum_mixed_receiving G A k h z (b d) w receiveB receiveW
  simp_rw [hp, norm_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (norm_nonneg _))
    (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
