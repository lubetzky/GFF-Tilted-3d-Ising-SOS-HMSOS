-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSourceSampler

/-! # Production-observation inequalities for the contract

Lemma 5.32 [`lem:marked-source-comparison`]. These are the
production inequalities obtained once the recursive marked families
have been estimated and identified with their signed limits.
-/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The production scalar, fixed remainder, local bilinear and unit-column
bounds at one positive order. The engineering weight uses the outgoing
scale and the source index is `m - 1` because one source is pinned.
The full contract applies this predicate at the enlarged output weights. -/
def Item5PrescribedExpansion.ObservationBounds {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (κ b Cₘ η : ℝ) (m j : ℕ)
    (aIn : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := infraredScale D.shell (j + 1)
  let A := activities j (1 / 4) aIn a
  let E := ENNReal.ofReal (Cₘ * (2 : ℝ) ^ ((m : ℝ) * η * (j : ℝ)) * A)
  jointSectorMass (item5Difference (Y.connectedOutput j) (X.connectedOutput j)) κ b s 0 (m - 1) ≤ E ∧
  (∑' n, jointSectorMass (item5Difference (Y.sourcedRemainder j) (X.sourcedRemainder j))
    κ b s n (m - 1)) ≤ E ∧
  jointSectorMass (item5Difference (Y.positiveBeta j) (X.positiveBeta j)) κ b s 2 (m - 1) ≤ E ∧
  (m = 1 → ∀ k ≤ j, ∀ e v w v' w',
    ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
      Cₘ * memory (1 / 4) j k * A)

/-- The reserves and order of choice for the production-observation part
of the source. The fixed-position connecting reserve and the scale
conversion are paid before selecting the positive source order. -/
def KernelChart.Item5ObservationConclusion (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
  ∃ κ κWide b bWide δ₀ η₀ τ : ℝ,
    0 < κ ∧ Real.sqrt 2 * κ ≤ κWide ∧ κWide ≤ κ₀ ∧
    0 < τ ∧ 12 * (Real.sqrt 2 * κ) + τ ≤ κWide ∧
    1 ≤ b ∧ 2 * b ≤ bWide ∧ (2 : ℝ) ^ (5 / 2 : ℝ) * b ≤ bWide ∧
    0 < δ₀ ∧ max δ₀ (Cz * δ₀ ^ 2) ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < η₀ ∧
    ∀ m : ℕ, 0 < m → ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ (X Y : Item5PrescribedExpansion D) (δ η : ℝ) (j : ℕ) (aIn : ℝ) (a : ℕ → ℝ),
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a j →
        X.ObservationBounds Y κ b Cₘ η m j aIn a

/-- Supplies the outgoing validity for the production-observation
part of the sampler-general comparison. -/
theorem KernelChart.item5ObservationConclusion_of_valid_f54 (D : KernelChart)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hD : D.shell = A.shell) (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ)
    (hItem5 : (∀ j, D.sampler.Valid D.shell (j + 1)) →
      D.Item5ObservationConclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs) :
    D.Item5ObservationConclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs :=
  hItem5 (D.sourceSamplerValid_of_f54 A hS hD)

end TiltedIsing.Impl.RG.Packet3
