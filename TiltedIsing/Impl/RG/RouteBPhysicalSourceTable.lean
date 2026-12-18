-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalDiagonalSourcePrice
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds

/-! # The diagonal part of the physical source table at the selected prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3 TiltedIsing.Impl.Transfer

/-- The selected density transfer prices the projected physical source
table uniformly in the shell and edge. -/
theorem packet8RouteBProjected_sourceTable_of_density
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d C : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {A : Packet8NativeSelectedMemberAt ν T} {R : Packet8ReferenceDensityHistory T.native}
    (S : Packet8NativeSelectedDensityAt A R C) {P : ℝ} (hP₀ : 0 ≤ P) (hP : C * d ≤ P) :
    ∀ j e v u, ‖(packet8NativeRunYPhysical T).withoutLocalMass.source j e v u‖ ≤
      P + (1 + P) * (1 + 2 * P) := by
  let B := P + (1 + P) * (1 + 2 * P)
  have hcd : 0 ≤ C * d := (norm_nonneg _).trans (S.b_close 0)
  have hDecay (j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
      (2 : ℝ) ^ (-(j : ℝ) / a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg j)) ha)
  have hPrice (j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
      C * d * (2 : ℝ) ^ (-(j : ℝ) / a) ≤ P :=
    (mul_le_of_le_one_right hcd (hDecay j a ha)).trans hP
  have hDensity (j : ℕ) (v : Fin 2) : ‖R.density (R.coupling T.quarticLimit) j v‖ ≤ 1 + 2 * P := by
    have hbnd : ‖S.b v‖ ≤ P + 1 :=
      (norm_le_norm_sub_add _ (1 : ℂ)).trans (by rw [norm_one]; exact add_le_add ((S.b_close v).trans hP) le_rfl)
    calc
      _ ≤ ‖R.density (R.coupling T.quarticLimit) j v - S.b v‖ + ‖S.b v‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ P + (P + 1) := add_le_add ((S.q_close j v).trans (hPrice j 2 (by norm_num))) hbnd
      _ = _ := by ring
  have hAmp (r : Fin 3) (v : Fin 2) : ‖S.c r v‖ ≤ 1 + P := by
    obtain ⟨ha, hb, hc⟩ := liquidWeights_le_one w
    have hw₀ : 0 ≤ coefficientRgLiquidEdgeWeight w r := by
      fin_cases r <;> simp [coefficientRgLiquidEdgeWeight, w.a_pos.le, w.b_pos.le, w.c_pos.le]
    have hw : coefficientRgLiquidEdgeWeight w r ≤ 1 := by
      fin_cases r <;> simp [coefficientRgLiquidEdgeWeight, ha, hb, hc]
    have h := S.c_close r v
    dsimp only at h
    let phase := Complex.exp (Complex.I * (TiltedIsing.Impl.Height.heightTestAngle
      (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p v).1, (T.native.shell.p v).2]))
      (honeycombNeighborCoord (0, 0) r) : ℂ))
    let a := (coefficientRgLiquidEdgeWeight w r : ℂ) * phase
    have hClose : ‖S.c r v - a‖ ≤ P := h.trans hP
    have hAbs : ‖a‖ ≤ 1 := by
      dsimp only [a, phase]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw₀]
      exact hw
    exact (norm_le_norm_sub_add _ a).trans (by linarith only [hClose, hAbs])
  intro j e v u
  by_cases huv : v = u
  · subst u
    rw [Item5PrescribedExpansion.withoutLocalMass_source_diag]
    rcases e with ⟨x, r⟩
    cases j with
    | zero =>
      change ‖(0 : ℂ)‖ ≤ B
      rw [norm_zero]
      dsimp only [B]
      positivity
    | succ j =>
      rw [packet8NativeRunYPhysical_source_diag_succ_eq_density]
      refine (norm_le_norm_sub_add (T.density (j+1) r v)
        (S.c r v * R.density (R.coupling T.quarticLimit) (j+1) v)).trans ?_
      rw [norm_mul]
      exact add_le_add ((S.transfer (j+1) r v).trans (hPrice (j+1) 32 (by norm_num)))
        (mul_le_mul (hAmp r v) (hDensity (j+1) v) (norm_nonneg _) (by positivity))
  · rw [Item5PrescribedExpansion.withoutLocalMass_source_of_ne _ _ _ huv, norm_zero]
    positivity

/-- The selected density transfer gives one unscaled price for both
diagonal contacts at every shell and every edge. For the complete
table it suffices to bound the mixed contact at the origin. -/
theorem packet8RouteBPhysical_sourceTable_of_density_and_mixedOrigin
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d C : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {A : Packet8NativeSelectedMemberAt ν T} {R : Packet8ReferenceDensityHistory T.native}
    (S : Packet8NativeSelectedDensityAt A R C) {P M : ℝ} (hP₀ : 0 ≤ P) (hP : C * d ≤ P)
    (hMixed : ∀ j r v u, v ≠ u → ‖packet8NativeRunYContact T (j+1) (0,r) v u‖ ≤ M) :
    ∀ j e v u, ‖(packet8NativeRunYPhysical T).source j e v u‖ ≤
      max (P + (1 + P) * (1 + 2 * P)) M := by
  intro j e v u
  by_cases huv : v = u
  · subst u
    have h := packet8RouteBProjected_sourceTable_of_density S hP₀ hP j e v v
    rw [Item5PrescribedExpansion.withoutLocalMass_source_diag] at h
    exact h.trans (le_max_left _ _)
  · rcases e with ⟨x, r⟩
    cases j with
    | zero =>
      change ‖(0 : ℂ)‖ ≤ max (P + (1 + P) * (1 + 2 * P)) M
      exact norm_zero.trans_le ((by positivity :
        0 ≤ P + (1 + P) * (1 + 2 * P)).trans (le_max_left _ _))
    | succ j =>
      change ‖(packet8NativeRunY T).source (j+1) (x,r) v u‖ ≤ _
      rw [packet8NativeRunY_source_succ, packet8NativeRunYContact_eq_origin_mul_character,
        norm_mul, renormalizedLatticeCharacter_norm, mul_one]
      exact (hMixed j r v u huv).trans (le_max_right _ _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
