-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureHistory
public import TiltedIsing.Impl.RG.RunningCurvatureGram
public import TiltedIsing.Impl.RG.RunningCurvatureWeighted
import Mathlib.Tactic

/-! # Running-curvature estimates for the source propagators

Lemma 5.20 [`lem:running-curvature`]. The Gram conclusion is expressed as a vector norm
`C sqrt(d_k s_k)`, equivalently a squared norm of order `d_k s_k`, as in the lemma's bound
`C s_k d_k` on the squared Gram vector norms of the difference.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The geometric gain without its uniform multiplicative constant,
`s₀ 2^{-(1-η)k}` in Lemma 5.20 [`lem:running-curvature`]. -/
@[expose] noncomputable def runningCurvatureGain
    (D : InfraredShellData) (base : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  infraredScale D base * (2 : ℝ) ^ (-((1 - runningCurvatureEta ε) * (k : ℝ)))

/-- Spatial and weighted shell estimates for the actual full/reference
source multiplier difference, with a single pair of constants for every
multi-index of total order `m` (Lemma 5.20 [`lem:running-curvature`]).
-/
@[expose] def RunningCurvatureSpatialEstimates (D : InfraredShellData)
    (base : ℕ) (ε : ℝ) (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ)
    (m : ℕ) (C c : ℝ) : Prop :=
  ∀ k flavor u v, u + v = m →
    let s := infraredScale D (base + k)
    let gain := runningCurvatureGain D base ε k
    let g := shellInverseFourierInterpolation
      (runningCurvatureDifferenceMultiplier D (base + k) flavor (a k flavor) (Z k))
    (∀ x : ℝ × ℝ, ‖shellMultiPartial g (u, v) x‖ ≤
      C * gain * s ^ (1 + m) * Real.exp (-c * Real.sqrt (s * momentumNorm x))) ∧
    (let f := fun x : ℤ × ℤ => shellMultiPartial g (u, v) (x.1, x.2)
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
       (s * momentumNorm (x.1, x.2))) * ‖f x‖) ∧
     infraredWeightedL1 s c f ≤ C * gain * s ^ m / s)

/-- The running-curvature shell and squared-Gram estimates for the actual
source quotients. The starting radius and every estimate constant are
selected before the normalization history and the common multipliers.

The Gram clause uses the squared-norm interpretation described in the
module docstring. The two multipliers are the full and reference shell
multipliers in normalized fields displayed before Lemma 5.20 [`lem:running-curvature`], with a
common factor `a k flavor` in place of `1 + z_k χ_k`, constrained only by
`RunningCurvatureHistory`.
-/
theorem runningCurvature_uniform_source_estimates
    (D : InfraredShellData) (δ A R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hR : 0 < R) :
    ∃ τ : ℝ, 0 < τ ∧
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ base : ℕ, infraredScale D base ≤ τ →
      ∀ (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ),
        RunningCurvatureHistory δ A R ε Z a →
        RunningCurvatureSpatialEstimates D base ε Z a m C c) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ base : ℕ, infraredScale D base ≤ τ →
      ∀ (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ),
        RunningCurvatureHistory δ A R ε Z a → ∀ k flavor,
        HasInfraredGramRepresentation D (base + k)
          (shellInverseFourier
            (runningCurvatureDifferenceMultiplier D (base + k) flavor (a k flavor) (Z k)))
          (C * Real.sqrt (runningCurvatureGain D base ε k * infraredScale D (base + k)))) := by
  obtain ⟨d, P, B, K, T, τ, hd, hP, hB, hK, hT, hτ, hh⟩ :=
    runningCurvatureHistories_uniform_bounds D δ A R hδ hA hR
  refine ⟨τ, hτ, ?_, ?_⟩
  · intro m
    obtain ⟨C, c, hC, hc, hb⟩ := runningCurvatureDifference_uniform_order_estimates
      d P B K T D.dStar.1 hd hP hB hK hT D.dStar.property m
    refine ⟨C, c, hC, hc, ?_⟩
    intro ε hε base hbase Z a hist k flavor u v huv
    let s := infraredScale D (base + k)
    let S := runningCurvatureSourceShell D (base + k) flavor (a k flavor) (s / Z k)
    obtain ⟨hS, hgain⟩ := hh ε hε base hbase Z a hist k flavor
    have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
    obtain ⟨hsp, hw⟩ := hb u v huv S hS s hs (infraredScale_le_dStar D (base + k))
    dsimp only at hw
    change (∀ x, ‖shellMultiPartial (shellInverseFourierInterpolation
      (runningCurvatureDifferenceMultiplier D (base + k) flavor (a k flavor) (Z k))) (u, v) x‖ ≤ _) ∧ _
    rw [runningCurvatureDifferenceMultiplier_eq_rescaled]
    refine ⟨fun x => (hsp x).trans ?_, hw.1, hw.2.trans ?_⟩
    · change C * (s / Z k) * s ^ (1 + m) * _ ≤ _
      gcongr
      exact hgain
    · change C * (s / Z k) * s ^ m / s ≤ _
      gcongr
      exact hgain
  · obtain ⟨C, hC, hg⟩ := runningCurvatureDifference_uniform_gram d P B K T hd hP hB hK hT
    refine ⟨C, hC, ?_⟩
    intro ε hε base hbase Z a hist k flavor
    obtain ⟨hS, hgain⟩ := hh ε hε base hbase Z a hist k flavor
    have hs : 0 ≤ infraredScale D (base + k) := by
      exact div_nonneg D.dStar.property.le (by positivity)
    obtain ⟨U, V, heq, hU, hV⟩ := hg D (base + k) _ hS
    rw [runningCurvatureDifferenceMultiplier_eq_rescaled]
    refine ⟨U, V, heq, fun x => (hU x).trans ?_, fun y => (hV y).trans ?_⟩ <;>
      change C * Real.sqrt ((infraredScale D (base + k) / Z k) * infraredScale D (base + k)) ≤ _ <;>
      gcongr <;> exact hgain

end TiltedIsing.Impl.RG
