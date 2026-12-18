-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationContract

/-! # The finite absolute-mass clause on the recursive chronological marks

The absolute mass is computed on the actual recursively expanded Wick
and projection occurrences, after evaluation of the signed sine fibres.
-/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The nonnegative masses of the finite marks embedded at the scalar,
remainder and singleton local-bilinear output sectors. Their spatial
weights are supplied by `jointSectorMass`. -/
noncomputable def Item5Observation.finiteMassKernel {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) (P : Finset (Fin 2 → Pt))
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) : Fin 3 → SourceWord → Raw :=
  kernel fun q => ((expandChronological X Y F P hValid j q).mass : ℂ)

/-- The untagged absolute masses at a common finite cutoff. The positive
local term occupies only the singleton bilinear sector. The boundary
unit columns use the same bound as the interior columns. -/
def Item5PrescribedExpansion.FiniteMarkedBounds {D : KernelChart}
    (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (κ b Cₘ η : ℝ) (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := infraredScale D.shell (j + 1)
  let A := activities j (1 / 4) aIn a
  let E := ENNReal.ofReal (Cₘ * (2 : ℝ) ^ ((m : ℝ) * η * (j : ℝ)) * A)
  ∀ (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)),
    let mass := Item5Observation.finiteMassKernel X.toPrimitive Y.toPrimitive F P hValid j
    jointSectorMass (mass 0) κ b s 0 (m - 1) ≤ E ∧
    (∑' n, jointSectorMass (mass 1) κ b s n (m - 1)) ≤ E ∧
    jointSectorMass (mass 2) κ b s 2 (m - 1) ≤ E ∧
    (m = 1 → ∀ k ≤ j, ∀ e v w v' w',
      (Item5Observation.expandChronological X.toPrimitive Y.toPrimitive F P hValid j
        (.unit k e v w v' w')).mass ≤ Cₘ * memory (1 / 4) j k * A)

/-- Reserve order for the finite untagged mass clauses. The sampler and
its outgoing validity are fixed before all reserves and both expansions.
The connecting reserve is fixed before the positive source order, as is
the degree reserve paying for conversion to the manuscript's scale. -/
def KernelChart.Item5FiniteMarkedConclusion (D : KernelChart)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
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
        X.FiniteMarkedBounds Y hValid κ b Cₘ η m j aIn a

/-- Recover the finite marked statement on the chart once the shared
sampler estimate has been proved. -/
theorem KernelChart.item5FiniteMarkedConclusion_of_valid_f54 (D : KernelChart)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hD : D.shell = A.shell) (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ)
    (hItem5 : ∀ hValid, D.Item5FiniteMarkedConclusion hValid c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs) :
    D.Item5FiniteMarkedConclusion (D.sourceSamplerValid_of_f54 A hS hD)
      c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs :=
  hItem5 (D.sourceSamplerValid_of_f54 A hS hD)

end TiltedIsing.Impl.RG.Packet3
