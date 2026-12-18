-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsReferenceObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import Mathlib.Tactic

/-! # Ordinary analytic exhaustion on the physical prescribed-history ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Restrict a physical prefix to the input coordinates of a specified
shell. The zero extension is used only when the requested shell is absent. -/
@[expose] def ordinaryLimitPrefix {j : ℕ} (H : Hist j) (k : ℕ) : Hist k :=
  fun i => if h : i.val < j + 1 then H ⟨i.val, h⟩ else 0

/-- Primitive controls for the actual moving shell multiplier. The
positive-shell sine case includes the displaced lines and their Gram
realization in old field units. -/
@[expose] def KernelChart.ordinaryLimitShellBudget (D : KernelChart) {j : ℕ}
    (H : Hist j) (θ c₁ cΓ M : ℝ) : Prop :=
  Nonempty (JetKernelTreeShellControl (D.pair (ordinaryLimitPrefix H 0))
    θ (infraredScale D.shell 0) c₁ cΓ) ∧
  ∀ k < j, let P := ordinaryLimitPrefix H (k + 1)
    let s := infraredScale D.shell (k + 1)
    match D.loc with
    | .taylor => Nonempty (JetKernelTreeShellControl (D.oldUnitPair P) θ s c₁ cΓ)
    | .sine => Nonempty (SineBranchShellControl (D.oldUnitPair P) θ s c₁ cΓ M)

/-- Item 6 at source order zero. Choose all weights and relative radii
before the endpoint and depth. The inner ball is in the actual history
and full finite-input norm coordinates of the contract. Its
observed scalar and local coordinates use that same prescribed history.
The sampler assumptions are outgoing validity and coverage of the
slow support at the instance. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] def KernelChart.OrdinaryItem6 (D : KernelChart)
    (referenceScalar : ReferenceScalar) (c₁ cΓ M κ₀ ℓ : ℝ) : Prop :=
  (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) →
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  ∃ (κ θ κIn b bIn ε₀ rWide r : ℝ) (hκ : 0 < κ) (hθ : κ < θ)
      (hκIn : θ < κIn) (hb : 1 ≤ b) (hbIn : 2 * b ≤ bIn),
    θ ≤ κ₀ ∧ 0 < ε₀ ∧ 0 < r ∧ r < rWide ∧ rWide < 1 ∧
    (1 + rWide) * ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    let s := infraredScale D.shell
    let Qin : JetKernelTreeNormParameters :=
      ⟨κIn, bIn, s 0, lt_of_lt_of_le (by linarith only [hb]) hbIn,
        div_pos D.shell.dStar.property (by positivity)⟩
    ∀ (ε δ : ℝ), 0 < ε → ε ≤ ε₀ → 0 ≤ δ → δ ≤ ε →
      ∀ (V : JetKernelFiniteInputSpace D.p Qin) (j : ℕ) (H : Hist j),
      (hJointEndpoint : wickJoinedNormAt V.val κIn bIn (s 0) ≤ ENNReal.ofReal δ) →
      ‖H‖ ≤ ε → (H 0).2 = 0 →
      let Qout : JetKernelTreeNormParameters :=
        ⟨κ, b, s (j + 1), zero_lt_one.trans_le hb,
          div_pos D.shell.dStar.property (by positivity)⟩
      letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      let U : Set (Hist j × JetKernelFiniteInputSpace D.p Qin) := ball (H, V) (ε * r)
      (hPrimitiveShell : ∀ H' ∈ ball H (ε * rWide),
        D.ordinaryLimitShellBudget H' θ c₁ cΓ M) →
      (hMultiplierAnalytic : ∀ k ≤ j, ∀ l m,
        AnalyticOnNhd ℂ (fun H' => (D.pair (ordinaryLimitPrefix H' k)).value l m)
          (ball H (ε * rWide))) →
      (hReferenceAnalytic : AnalyticOnNhd ℂ
        (fun H' => referenceScalar j (quarticPrefix H') (ratioPrefix H'))
        (ball H (ε * rWide))) →
      (hReferenceDivisor : ∀ H' ∈ ball H (ε * rWide),
        (1 / 2 : ℝ) ≤ ‖1 + referenceScalar j (quarticPrefix H') (ratioPrefix H')‖) →
      D.actionLimitAtReference referenceScalar j Qin Qout U ∧
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : D.p = W.fermiPoint)
        (slow : Set (ℝ × ℝ))
        (_hSlowSupport : ∀ q ∈ slow, momentumNorm q ≤ W.radius)
        (_hSamplerCoverage : W.radius ≤ D.sampler.plateau D.shell (j + 1))
        (_hChartCoverage : W.radius < Real.pi),
        ∀ x ∈ U, let history (k : ℕ) := if h : k < j + 1 then x.1 ⟨k, h⟩ else 0
          let B := D.step x.1 (D.prescribed x.2.val history j)
          let L := D.embed (j + 1) (B.localReadout (s (j + 1)))
          (hp ▸ D.rem (j + 1) B).LowEquivalent W.radius (hp ▸ B.add (L.smul (-1)))

end TiltedIsing.Impl.RG.Packet3
