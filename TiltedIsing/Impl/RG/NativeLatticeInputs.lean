-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductDecay
public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries
import Mathlib.Tactic

/-!
# The lattice inputs L1--L3 of `lem:low-momentum-density-comparison`, at the native member

Statements (Prop-valued definitions, inputs and not results) and one proved consequence.

Source: `lem:source-shell-summability` (Lemma 5.33 [`lem:source-shell-summability`]: `eq:two-source-shell-pointwise`, "the
initial kernels in `S_UV` obey the same estimates with `j = 0`") and
`lem:low-momentum-density-comparison` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]: "the shell expansion gives the actual
covariance on these profiles by summing `eq:two-source-shell-pointwise` against their absolute values").

For the native trajectory `T: Packet8NativeTrajectoryAt hb hx w d` the quadratic source
derivatives are `T.shellPair j e` (`CommonSignedTreeTorusT3SuccessorHeightNativeMember.lean`, the shell term) and `T.uvPair e` below
(the ultraviolet term `T.uvSource`, which includes the connected correction of the outer-to-native
covariance); `T.responsePair e = 2 * readout (T.sourceLimit)` is the full response
(`CommonSignedTreeTorusT3SuccessorHeightNativeMember.lean`), tied to the edge cumulant of the selected law by
`Packet8NativeSelectedMemberAt.second_cumulant`.

* L1 `T.ShellSeries`: `responsePair = uvPair + ∑' j, shellPair j` on every ordered pair
 of edges (the interchange of the second derivative and the shell series);
* L2 `T.ShellPointwise`: the pointwise two-source shell bound
 (`eq:two-source-shell-pointwise`);
* L3 `T.UVPointwise`: the same estimate at `j = 0` for the ultraviolet pair.

From L2 and L3 we PROVE the summability of the anchored lattice kernels (`ℓ¹`) and the finite first
moment of the ultraviolet kernel (the lattice first moment used in the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]).

For the native trajectory, L2, L3 and L1 are proved in `NativeSourceShell.lean`
(`SourceShellSummability.shellPointwise`, `SourceShellSummability.uvPointwise`,
`SourceShellSummability.shellSeries`) from the statement `T.SourceShellSummability`. For the
selected trajectories, the connected correction summand of `T.uvSource` has the tuple bound
`s8Stopped_uvCorrection_of_receiverGuards_and_markedBudget`
(`CommonSignedTreeTorusT3PartitionExportSelectedUVCorrection.lean`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Transfer

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The quadratic ultraviolet scalar of the native trajectory in two ordered edge directions, the
analogue of `Packet8NativeTrajectoryAt.shellPair` for the term `T.uvSource`. -/
noncomputable def uvPair (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : Fin 2 → CoefficientRgEdge) : ℂ :=
  2 * coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e

/-- **(L1)** The response is the ultraviolet pair plus the series of shell pairs. -/
def ShellSeries (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∀ e : Fin 2 → CoefficientRgEdge, T.responsePair e = T.uvPair e + ∑' j, T.shellPair j e

/-- **(L2)** eq. (5.35) [`eq:two-source-shell-pointwise`], for the actual shell pairs of the native
trajectory, with `ϑ = 3/4`, the scale `s_j = infraredScale T.native.shell j`, and the diameter of
the edge pair. -/
def ShellPointwise (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge),
    ‖T.shellPair j e‖ ≤ B * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e))

/-- **(L3)** The same estimate at `j = 0` for the ultraviolet pair (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
def UVPointwise (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ e : Fin 2 → CoefficientRgEdge,
    ‖T.uvPair e‖ ≤ B *
      (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e))

end Packet8NativeTrajectoryAt

/-! ### Summability of anchored lattice kernels from a stretched-exponential pair bound -/

private theorem momentumNorm_le_diameter (x : ℤ × ℤ) (r t : Fin 3) :
    momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ coefficientRgEdgeTupleDiameter ![(x, r), (0, t)] := by
  rw [coefficientRgEdgeTupleDiameter, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  exact (Finset.le_sup'_of_le _ (Finset.mem_univ (0, 1)) (by simp [momentumNorm]))

private theorem exp_majorant {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    Real.exp (-a * Real.sqrt u) ≤ (40320 / a ^ 8) * u⁻¹ ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (a * Real.sqrt u) (by positivity) 8
  norm_num at h
  rw [neg_mul, Real.exp_neg]
  have hpow : (a * Real.sqrt u) ^ 8 = a ^ 8 * u ^ 4 := by
    rw [mul_pow, show (Real.sqrt u) ^ 8 = ((Real.sqrt u) ^ 2) ^ 4 by ring,
      Real.sq_sqrt hu.le]
  calc
    _ ≤ ((a * Real.sqrt u) ^ 8 / 40320)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by rw [hpow]; field_simp

/-- A stretched-exponential bound on a pair kernel gives an absolutely summable anchored lattice
kernel and a finite first moment (adapted 
`packet8AnchoredLatticePair_integrable_of_tupleBound`, a module not included in this release, stated there
for the counting measure). -/
theorem summable_anchoredPair_of_tupleBound
    (Kp : (Fin 2 → CoefficientRgEdge) → ℂ) {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (hPair : ∀ e, ‖Kp e‖ ≤ B * Real.exp (-a * Real.sqrt (coefficientRgEdgeTupleDiameter e)))
    (r t : Fin 3) :
    Summable (fun x : ℤ × ℤ => ‖Kp ![(x, r), (0, t)]‖) ∧
    Summable (fun x : ℤ × ℤ => momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) * ‖Kp ![(x, r), (0, t)]‖) := by
  let K := B * (40320 / a ^ 8)
  have hdecay (x : ℤ × ℤ) (hx : x ≠ 0) :
      ‖Kp ![(x, r), (0, t)]‖ ≤ K * (momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))⁻¹ ^ 4 := by
    let u := momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
    have hu : 0 < u := by
      apply Real.sqrt_pos.2
      by_contra! h
      have h₁ : (x.1 : ℝ) = 0 := by nlinarith [sq_nonneg (x.2 : ℝ)]
      have h₂ : (x.2 : ℝ) = 0 := by nlinarith [sq_nonneg (x.1 : ℝ)]
      exact hx (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂))
    have harg := Real.sqrt_le_sqrt (momentumNorm_le_diameter x r t)
    have hphase := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left harg (neg_nonpos.mpr ha.le))
    calc
      _ ≤ B * Real.exp (-a * Real.sqrt (coefficientRgEdgeTupleDiameter ![(x, r), (0, t)])) :=
        hPair _
      _ ≤ B * Real.exp (-a * Real.sqrt u) := mul_le_mul_of_nonneg_left hphase hB
      _ ≤ K * u⁻¹ ^ 4 := by
        rw [show K = B * (40320 / a ^ 8) from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_majorant ha hu) hB
  have hsum (k : ℕ) (hk : 2 < k) :
      Summable (fun x : ℤ × ℤ => K * (momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))⁻¹ ^ k) :=
    (referenceLattice_momentumNorm_int_inv_pow_summable hk).mul_left K
  constructor
  · apply (hsum 4 (by decide)).of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with x hx
    have hu : 0 ≤ (momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))⁻¹ ^ 4 := by positivity
    have hK : 0 ≤ K := by positivity
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hdecay x hx
  · apply (hsum 3 (by decide)).of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with x hx
    let u := momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hnorm : 0 ≤ u * ‖Kp ![(x, r), (0, t)]‖ := mul_nonneg hu (norm_nonneg _)
    rw [Real.norm_of_nonneg hnorm]
    calc
      u * ‖Kp ![(x, r), (0, t)]‖ ≤ u * (K * u⁻¹ ^ 4) :=
        mul_le_mul_of_nonneg_left (hdecay x hx) hu
      _ = K * u⁻¹ ^ 3 := by
        by_cases hz : u = 0
        · simp [hz]
        · field_simp

/-! ### Consequences of L2 and L3 (the `ℓ¹` input of the tested lattice expansion) -/

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private theorem infraredScale_pos' (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    0 < infraredScale T.native.shell j := by
  unfold infraredScale
  have := T.native.shell.dStar.property
  positivity

private theorem pair_bound_of_pointwise (T : Packet8NativeTrajectoryAt hb hx w d) {B c : ℝ}
    (hc : 0 < c) (j : ℕ) (e : Fin 2 → CoefficientRgEdge) {X : ℝ}
    (hX : X ≤ B * (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^
        (-(3 / 4 : ℝ)) * Real.exp (-c * Real.sqrt
          (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)))
    (hB : 0 ≤ B) :
    X ≤ B * Real.exp (-(c * Real.sqrt (infraredScale T.native.shell j)) *
      Real.sqrt (coefficientRgEdgeTupleDiameter e)) := by
  have hs₀ : 0 < infraredScale T.native.shell 0 := T.infraredScale_pos' 0
  have hs : 0 < infraredScale T.native.shell j := T.infraredScale_pos' j
  have hdiam : 0 ≤ coefficientRgEdgeTupleDiameter e := by
    rw [coefficientRgEdgeTupleDiameter, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (Real.sqrt_nonneg _)
  have hbase : 1 ≤ 1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e :=
    le_add_of_nonneg_right (mul_nonneg hs₀.le hdiam)
  have hpow : (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^
      (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  refine hX.trans ?_
  have hexp : Real.exp (-c * Real.sqrt (infraredScale T.native.shell j *
      coefficientRgEdgeTupleDiameter e)) =
      Real.exp (-(c * Real.sqrt (infraredScale T.native.shell j)) *
        Real.sqrt (coefficientRgEdgeTupleDiameter e)) := by
    rw [Real.sqrt_mul hs.le]; congr 1; ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hpow) (Real.exp_pos _).le

/-- (L3) gives the `ℓ¹` summability and the finite first moment of the ultraviolet pair kernel
anchored at `(0, t)` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]: "the initial lattice scalar has a finite first
moment"). -/
theorem UVPointwise.summable {T : Packet8NativeTrajectoryAt hb hx w d} (h : T.UVPointwise)
    (r t : Fin 3) :
    Summable (fun x : ℤ × ℤ => ‖T.uvPair ![(x, r), (0, t)]‖) ∧
    Summable (fun x : ℤ × ℤ =>
      momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) * ‖T.uvPair ![(x, r), (0, t)]‖) := by
  obtain ⟨B, c, hB, hc, hb'⟩ := h
  have hs : 0 < infraredScale T.native.shell 0 := T.infraredScale_pos' 0
  exact summable_anchoredPair_of_tupleBound T.uvPair hB.le (mul_pos hc (Real.sqrt_pos.2 hs))
    (fun e => T.pair_bound_of_pointwise hc 0 e (hb' e) hB.le) r t

/-- (L2) gives the `ℓ¹` summability of every fixed shell pair kernel anchored at `(0, t)`. -/
theorem ShellPointwise.summable {T : Packet8NativeTrajectoryAt hb hx w d} (h : T.ShellPointwise)
    (j : ℕ) (r t : Fin 3) :
    Summable (fun x : ℤ × ℤ => ‖T.shellPair j ![(x, r), (0, t)]‖) := by
  obtain ⟨B, c, hB, hc, hb'⟩ := h
  have hs : 0 < infraredScale T.native.shell j := T.infraredScale_pos' j
  have hA : 0 ≤ B * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by positivity
  refine (summable_anchoredPair_of_tupleBound (T.shellPair j) hA
    (a := c * Real.sqrt (infraredScale T.native.shell j)) (mul_pos hc (Real.sqrt_pos.2 hs))
    (fun e => T.pair_bound_of_pointwise (B := B * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)) hc j e
      (hb' j e) hA) r t).1

/-- (L2) gives the uniform geometric bound `‖shellPair j e‖ ≤ B q^j`, `q = 2^{-3/4} < 1`
(`coefficientRgSourceRatio`). -/
theorem ShellPointwise.uniform {T : Packet8NativeTrajectoryAt hb hx w d} (h : T.ShellPointwise) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge),
      ‖T.shellPair j e‖ ≤ B * coefficientRgSourceRatio ^ j := by
  obtain ⟨B, c, hB, hc, hb'⟩ := h
  refine ⟨B, hB.le, fun j e => ?_⟩
  have hA : 0 ≤ B * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by positivity
  have h1 := T.pair_bound_of_pointwise (B := B * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)) hc j e
    (hb' j e) hA
  have hs : 0 < infraredScale T.native.shell j := T.infraredScale_pos' j
  have hdiam : 0 ≤ Real.sqrt (coefficientRgEdgeTupleDiameter e) := Real.sqrt_nonneg _
  have hexp : Real.exp (-(c * Real.sqrt (infraredScale T.native.shell j)) *
      Real.sqrt (coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have : 0 ≤ c * Real.sqrt (infraredScale T.native.shell j) := by positivity
    nlinarith
  rw [← two_rpow_neg_three_mul_div_four]
  refine h1.trans ?_
  exact mul_le_of_le_one_right hA hexp

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

