-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalDiagonalSourcePrice
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection

/-! # Source differences in the small-momentum comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3 Filter
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.Packet7R1

/-- At the common source scale, the positive-shell table is priced by the
density transfer. The initial prescribed table uses its own price. -/
theorem packet8RouteBProjected_source_difference_of_density
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d C ρ σ : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {N : Packet8NativeSelectedMemberAt ν T} {J : Packet8StoppedReferenceAt T.native ρ σ}
    (hρ : 0 < ρ) (S : Packet8NativeSelectedDensityAt N
      (packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < ρ) (b : ℝ) (V : RouteBReferenceOrders) (hfin)
    {ell A₀ : ℝ} (hEll : 0 ≤ ell) (hA₀ : 0 ≤ A₀) :
    let A := movingNativeChart T.outer
    let g := J.inverse T.quarticLimit
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g S.c V hfin)
    let Y := (packet8NativeRunYPhysical T).withoutLocalMass
    (∀ e v, ‖(X.routeBScale ell).source 0 e v v‖ ≤ A₀) →
    ∀ j e v u, ‖(X.routeBScale ell).source j e v u - (Y.routeBScale ell).source j e v u‖ ≤
      max A₀ (ell * (C * d)) * decay (1/32)^j := by
  intro A g X Y hZero j e v u
  by_cases h : v = u
  · subst u
    have hY : (Y.routeBScale ell).source j e v v =
        ((packet8NativeRunYPhysical T).routeBScale ell).source j e v v := by
      change (ell : ℂ) * ((packet8NativeRunYPhysical T).withoutLocalMass.source j e v v) = _
      rw [Item5PrescribedExpansion.withoutLocalMass_source_diag]
      rfl
    rw [hY]
    cases j with
    | zero =>
      have hy : ((packet8NativeRunYPhysical T).routeBScale ell).source 0 e v v = 0 := by
        change (ell : ℂ) * (if (0 : ℕ) = 0 then 0 else packet8NativeRunYContact T 0 e v v) = 0
        rw [if_pos rfl, mul_zero]
      rw [hy, sub_zero, pow_zero, mul_one]
      exact (hZero e v).trans (le_max_left _ _)
    | succ j =>
      rw [norm_sub_rev]
      exact (packet8RouteBPhysical_source_diag_succ_difference_of_density
        hρ S hg b V hfin hEll j e v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (decay_pos _).le _))
  · have hX : (X.routeBScale ell).source j e v u = 0 := by
      change (ell : ℂ) * (if v = u then _ else 0) = 0
      rw [if_neg h, mul_zero]
    have hY : (Y.routeBScale ell).source j e v u = 0 := by
      change (ell : ℂ) * ((packet8NativeRunYPhysical T).withoutLocalMass.source j e v u) = 0
      rw [Item5PrescribedExpansion.withoutLocalMass_source_of_ne _ _ _ h, mul_zero]
    rw [hX, hY, sub_self, norm_zero]
    exact mul_nonneg (hA₀.trans (le_max_left _ _)) (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
