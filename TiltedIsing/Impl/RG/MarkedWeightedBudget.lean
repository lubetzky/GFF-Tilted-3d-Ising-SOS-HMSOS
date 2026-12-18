-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ScalarMarkedCard
public import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # The weighted marked budget of the two-source shell, stated exactly (39)

Source: §5.7.1 [`sec:sharp-source-flow`] (`eq:smooth-source-kernel-comparison` and the paragraph after it) of
the pinned, with
`lem:marked-source-comparison` and `eq:marked-source-convolution` (Lemma 5.32 [`lem:marked-source-comparison`]). The line numbers of this file
are those; the root file the paper is not equivalent here (its
`eq:smooth-source-kernel-comparison` covers `fn >= 2` only).

The budget concerns the two families of marked rows `L j` (lattice) and `V j` (plane) of the
shell `j` carrying the pure-term subtraction. It is a statement about the rows themselves, not
about the shell pair kernel: the unmarked kernel has weighted mass of order one or worse, and the
decay in `j` comes only from the marks. Each row carries at least one mark, namely a change of a
retained density coefficient, of an ordinary history, or of the propagator, on a scale `l`, or an
irrelevant initial endpoint. A mark on scale `l` has dimensionless norm `a_l = O(2^{-l/32})`
(`eq:sharp-source-initial-match`, `eq:source-reference-history`, `lem:running-curvature`,
`thm:matched-bulk-flow`), an initial irrelevant endpoint has `a_in = O(1)`, and
`eq:marked-source-convolution` with `gamma = 1/4` turns these into
`C [2^{-j/4} + sum_{l <= j} 2^{-(j-l)/4} 2^{-l/32}] <= C 2^{-j/32}` (§5.7.1 [`sec:sharp-source-flow`]). The
manuscript then relaxes the exponent to `b = 1/128` to leave room for the spatial connecting
weight (§5.7.1 [`sec:sharp-source-flow`]). The weighted statement of the source is the `2^{-b j}` form of
§5.7.1 [`sec:sharp-source-flow`], at `fn = 0`, `m = 2`, where the dimensional factor `s_j^{fn/2 + m - 2}`
equals one. This file states both forms, shows that the convolution form implies the
`2^{-j/128}` form, and shows that the `2^{-j/128}` form is clause four of the scalar statement at
order zero. The convolution form is stronger than the source's statement, so only the
`2^{-j/128}` form is a faithful reading. Neither form is proved here (the budget for the actual
rows is the conditional `p180MarkedBudget_of_pureTrees` in `MarkedBudget`). -/

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped NNReal ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "P" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The weighted marked budget (§5.7.1 [`sec:sharp-source-flow`], `b = 1/128`): the spatially weighted masses of
the lattice and plane marked rows at infrared scale `s_j` together cost at most `B 2^{-j/128}`.
This is the statement of `eq:smooth-source-kernel-comparison` at `fn = 0`, `m = 2`, for which the
dimensional factor `s_j^{fn/2 + m - 2}` equals one.  The constant `B` may depend on the data
`(beta, x, y)` of the trajectory, whereas the source's `C_m` is uniform in `beta`; this is a
weakening of the quantifier relative to the source. -/
def Packet8MarkedWeightedBudget (D : InfraredShellData) (a : ℝ) (B : ℝ≥0)
    (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 P) : Prop :=
  ∀ j, (L j).mass a (infraredScale D j) + (V j).mass a (infraredScale D j) ≤
    ENNReal.ofReal ((B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128))

/-- It is stronger than `Packet8MarkedWeightedBudget` and
is not the weighted statement of the source (§5.7.1 [`sec:sharp-source-flow`]), which has the exponent `b`. -/
def Packet8MarkedConvolutionBudget (D : InfraredShellData) (a : ℝ) (K : ℝ≥0)
    (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 P) : Prop :=
  ∀ j, (L j).mass a (infraredScale D j) + (V j).mass a (infraredScale D j) ≤
    ENNReal.ofReal ((K : ℝ) * (decay (1/4)^j +
      ∑ l ∈ Finset.range (j+1), decay (1/4)^(j-l) * decay (1/32)^l))

/-- The convolution form implies the `2^{-j/128}` form, with `B = K (1 + 1/D)`,
`D = 1 - 2^{-1/4 + 1/32}`. -/
theorem Packet8MarkedConvolutionBudget.weighted {D : InfraredShellData} {a : ℝ} {K : ℝ≥0}
    {L : ℕ → Packet9ScalarGroups 1 Z} {V : ℕ → Packet9ScalarGroups 1 P}
    (h : Packet8MarkedConvolutionBudget D a K L V) :
    ∃ B : ℝ≥0, Packet8MarkedWeightedBudget D a B L V := by
  have hq := decay_pos (1 / 32)
  have ht := decay_pos (1 / 4)
  have hlt : decay (1 / 4) < decay (1 / 32) := by
    rw [← div_lt_one hq, decay_div]
    exact decay_lt_one (by norm_num)
  let Dd := 1 - decay (1 / 4) / decay (1 / 32)
  have hD : 0 < Dd := sub_pos.mpr ((div_lt_one hq).mpr hlt)
  have hcoef : 0 ≤ 1 + 1 / Dd := by positivity
  refine ⟨⟨K * (1 + 1 / Dd), mul_nonneg K.property hcoef⟩, fun j => ?_⟩
  refine (h j).trans (ENNReal.ofReal_le_ofReal ?_)
  have hweak : decay (1/32)^j ≤ (2 : ℝ) ^ (-(j : ℝ) / 128) := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ (K : ℝ) * (decay (1/32)^j + decay (1/32)^j / Dd) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht.le hlt.le j)
        (geometric_convolution_le hq ht.le hlt j)) K.property
    _ = (K : ℝ) * (1 + 1 / Dd) * decay (1/32)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweak (mul_nonneg K.property hcoef)

/-- The row clause of `Packet9ScalarMarkedAt` at order `q = 0` and shell `j`, with the constant
`C` already chosen: positions, count bases, the weighted measure budget with `s^0`, and the
tested identity pinned to the plane shell. The body is the clause of
`ScalarMarkedCard.lean` (the line `let s := infraredScale T.native.shell j` onwards)
at `q = 0`, with nothing dropped. -/
def Packet8ScalarCardRowAtZero
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d C₇ : ℝ} {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d) (M : Packet8NativeSelectedMemberAt ν T)
    {ι : Type*} {N : ι → AdaptedInfraredCutoffData} (H : Packet7C3NativeCouplingSelection N)
    (i : ι) (hf : ∀ u : ℝ, |u| < H.choose → ∀ j, 0 < (packet7C3Field T.native u j).re)
    (Md : Packet8NativeSelectedDensityAt M (packet7C3ReferenceDensityHistory T.native
      (packet9ScalarInverse H i) H.choose H.choose_spec.choose_spec.choose_spec.1 hf) C₇)
    (r : ℝ) (κ : ℝ) (C : ℝ≥0) (j : ℕ)
    (l : Packet9ScalarGroups (0 + 1) Z) (v : Packet9ScalarGroups (0 + 1) P) : Prop :=
  let g := packet9ScalarInverse H i T.quarticLimit
  let c := packet9ChiralityTransport T.native Md.c
  let s := infraredScale T.native.shell j
  l.position = packet9ScalarLatticePosition ∧ v.position = id ∧
  (∀ t col, (l.row t col).base = Measure.count) ∧
  ENNReal.ofReal (s ^ (0 : ℕ)) * (l.mass κ s + v.mass κ s)
    ≤ ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)) ∧
  ∀ a : Fin (0 + 2) → Fin 3 → 𝓢(P, ℂ),
    let aN := fun h f =>
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv
        (a h f)
    (∀ h, Packet9SourceBandTest r (aN h)) →
    let A := fun h => smoothSource_latticeProfile 1 (a h)
    let J := fun h ω => ∑ f, c f ω • aN h f
    let S := fun E => T.shellSource (E := E) j
    Packet9TaylorPairingSummable S A ∧ Packet9ScalarUVGerm T.native g J ∧
    Packet9ShellAnalytic T.native g J ∧ Packet9PlaneShellLimits T.native g J ∧
    packet9TaylorPairing S A - l.test Measure.count a =
      packet9PlaneShell T.native g J j - v.test volume aN

/-- The weighted budget is clause four of the scalar statement at order zero, and the whole clause
survives: for the rows `L 0`, `V 0` of the statement, the full clause `Packet8ScalarCardRowAtZero`
(positions, count bases, the budget with the same `B`, and the tested identity) holds for every
shell, together with `Packet8MarkedWeightedBudget` with that `B`. Conditional on the statement, which
is statement-only (`ScalarMarkedCard.lean`, header). -/
theorem packet8MarkedWeightedBudget_of_scalarCard
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d C₇ : ℝ}
    {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d) (M : Packet8NativeSelectedMemberAt ν T)
    {ι : Type*} {N : ι → AdaptedInfraredCutoffData}
    (H : Packet7C3NativeCouplingSelection N) (i₀ : ι) (hi : N i₀ = T.native)
    (hf : ∀ u : ℝ, |u| < H.choose → ∀ j,
      0 < (packet7C3Field T.native u j).re)
    (Md : Packet8NativeSelectedDensityAt M (packet7C3ReferenceDensityHistory T.native
      (packet9ScalarInverse H i₀) H.choose H.choose_spec.choose_spec.choose_spec.1 hf) C₇)
    (hcard : Packet9ScalarMarkedAt T M H i₀ hi hf Md) :
    ∃ κ r : ℝ, 0 < κ ∧ Packet9BandRadius T.native r ∧
      ∃ (L : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) Z)
        (V : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) P) (B : ℝ≥0),
        (∀ j, Packet8ScalarCardRowAtZero T M H i₀ hf Md r κ B j (L 0 j) (V 0 j)) ∧
        Packet8MarkedWeightedBudget T.native.shell κ B (L 0) (V 0) := by
  rcases hcard with ⟨_, _, κ, r, hκ, hband, L, V, hrows⟩
  obtain ⟨B, hB⟩ := hrows 0
  refine ⟨κ, r, hκ, hband, L, V, B, hB, fun j => ?_⟩
  obtain ⟨_, _, _, hbudget, _⟩ := hB j
  simpa using hbudget

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
