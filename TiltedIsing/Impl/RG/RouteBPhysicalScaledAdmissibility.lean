-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalEndpointReserve
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAdmissible
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
import TiltedIsing.Impl.RG.RouteBJoinedReserves

/-! # Physical admissibility at the common source unit -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

private theorem scaledAdmissible_of_sourceTable
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (source : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {a c K : P188.Pos} {r : ℝ≥0} (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    (hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource)
    {κ b ρ Cend Cz Cs c₁ cΓ δ M : ℝ}
    (hκ : 0 ≤ κ) (hb₀ : 0 < b) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCs : 0 < Cs) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let Y := { packet8NativeRunYPhysical T with source := source }
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    wickJoinedNormAt Y.ordinary κ b s ≤ ENNReal.ofReal δ →
    (∀ j, ‖(Y.history j).1‖ ≤ δ ∧ ‖(Y.history j).2‖ ≤ Cz * δ ^ 2 ∧
      ‖Y.outgoing j‖ ≤ Cz * δ ^ 2 ∧
      (∀ e v u, ‖Y.source j e v u‖ ≤ M) ∧ D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ 1) →
    ∃ scale > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ scale →
      ∀ j, (Y.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j := by
  intro D Y s hs ha hc hOrd hTable
  obtain ⟨E, hE, hReserve⟩ := packet8RouteBPhysical_scaledEndpointMass_of_corrected
    T hP188 hr hκ hb₀ hρ hEnd hs ha hc
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min E (Cs / B), lt_min hE (div_pos hCs hB), ?_⟩
  intro ell hell hle j
  obtain ⟨_, hLaw, hSym, hTrans⟩ := packet8NativeRunY_initialAdmissibilityLaws_of_P188_and_covariant
    T a.property c.property K.property hP188 hCov
  obtain ⟨hL, hS, hT⟩ := routeBSourceEndpoint_laws (D := D) (ell : ℂ) hLaw hSym hTrans
  refine ⟨packet8NativeRunYPhysical_initialRatio T, hOrd, hL, hS, hT,
    hReserve ell hell (hle.trans (min_le_left _ _)), ?_⟩
  intro t _
  obtain ⟨hq, hz, ho, hSrc, hPair⟩ := hTable t
  simp only [zero_mul, Real.rpow_zero, mul_one]
  refine ⟨hq, hz, ho, fun e v u => ?_, hPair⟩
  change ‖(ell : ℂ) * Y.source t e v u‖ ≤ Cs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell]
  calc
    ell * ‖Y.source t e v u‖ ≤ ell * B := mul_le_mul_of_nonneg_left
      ((hSrc e v u).trans (le_max_right _ _)) hell.le
    _ ≤ Cs := (le_div_iff₀ hB).mp (hle.trans (min_le_right _ _))

/-- The corrected physical endpoint and a bounded running source table
allow every sufficiently small common source scale. The ordinary bound
and all shell controls are taken at the receiving Item 5 prices. -/
theorem packet8RouteBPhysical_scaledAdmissible_of_ordinary_and_table
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0} (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    (hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource)
    {κ b ρ Cend Cz Cs c₁ cΓ δ M : ℝ}
    (hκ : 0 ≤ κ) (hb₀ : 0 < b) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCs : 0 < Cs) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let Y := packet8NativeRunYPhysical T
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    wickJoinedNormAt Y.ordinary κ b s ≤ ENNReal.ofReal δ →
    (∀ j, ‖(Y.history j).1‖ ≤ δ ∧ ‖(Y.history j).2‖ ≤ Cz * δ ^ 2 ∧
      ‖Y.outgoing j‖ ≤ Cz * δ ^ 2 ∧
      (∀ e v u, ‖Y.source j e v u‖ ≤ M) ∧ D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ 1) →
    ∃ scale > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ scale →
      ∀ j, (Y.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j := by
  exact scaledAdmissible_of_sourceTable T (packet8NativeRunYPhysical T).source hP188 hr hCov hκ hb₀ hρ hEnd hCs

/-- The projected physical run is admissible at the receiving prices once
the ordinary endpoint, shell controls and projected table have those prices. -/
theorem packet8RouteBProjected_scaledAdmissible_of_ordinary_and_table
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0} (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    (hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource)
    {κ b ρ Cend Cz Cs c₁ cΓ δ M : ℝ}
    (hκ : 0 ≤ κ) (hb₀ : 0 < b) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hCs : 0 < Cs) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let Y := (packet8NativeRunYPhysical T).withoutLocalMass
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    wickJoinedNormAt Y.ordinary κ b s ≤ ENNReal.ofReal δ →
    (∀ j, ‖(Y.history j).1‖ ≤ δ ∧ ‖(Y.history j).2‖ ≤ Cz * δ ^ 2 ∧
      ‖Y.outgoing j‖ ≤ Cz * δ ^ 2 ∧
      (∀ e v u, ‖Y.source j e v u‖ ≤ M) ∧ D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ 1) →
    ∃ scale > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ scale →
      ∀ j, (Y.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j := by
  exact scaledAdmissible_of_sourceTable T 
    (fun j e v u => if v = u then (packet8NativeRunYPhysical T).source j e v u else 0) hP188 hr hCov hκ hb₀ hρ hEnd hCs

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
