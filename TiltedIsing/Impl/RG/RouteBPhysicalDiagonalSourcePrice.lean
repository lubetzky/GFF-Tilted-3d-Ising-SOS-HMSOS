-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalContactTranslation
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.RouteBSourceScale
import Mathlib.Tactic

/-! # Positive-shell diagonal source price on the matched Route B runs -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The actual scaled source tables on a common chart inherit the selected
density transfer estimate at each positive shell and every ordered edge. -/
theorem packet8RouteBPhysical_source_diag_succ_difference_of_density
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d C ρ σ : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {A : Packet8NativeSelectedMemberAt ν T} {J : Packet8StoppedReferenceAt T.native ρ σ}
    (hρ : 0 < ρ) (S : Packet8NativeSelectedDensityAt A
      (packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < ρ) (b : ℝ) (V : RouteBReferenceOrders) (hfin)
    {ell : ℝ} (hEll : 0 ≤ ell) (j : ℕ) (e : CoefficientRgEdge) (v : Fin 2) :
    let Aₓ := movingNativeChart T.outer
    let g := J.inverse T.quarticLimit
    let X := routeBRestoreInitialOrdinaryQuartic Aₓ g (routeBOrientedTaylorRun Aₓ b g S.c V hfin)
    let Y := packet8NativeRunYPhysical T
    ‖(Y.routeBScale ell).source (j+1) e v v - (X.routeBScale ell).source (j+1) e v v‖ ≤
      (ell * (C * d)) * decay (1/32) ^ (j+1) := by
  intro Aₓ g X Y
  rcases e with ⟨z, r⟩
  change ‖(ell : ℂ) * Y.source (j+1) (z,r) v v -
    (ell : ℂ) * (if v = v then S.c r v * packet7C3Density T.native g (j+1)
      (packet7C3Chirality (referenceLatticeOrientedFlavor T.native v)) else 0)‖ ≤ _
  rw [if_pos rfl, packet8NativeRunYPhysical_source_diag_succ_eq_density T j z r v,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEll]
  rw [← packet7C3ReferenceDensityHistory_density T.native J.inverse hρ J.field_pos hg
    (J.field_real g hg) (j+1) v]
  have hRate : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 32) = decay (1/32) ^ (j+1) := by
    rw [decay_pow]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (S.transfer (j+1) r v) hEll
  rw [hRate, ← mul_assoc] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
