-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ReferenceWitnessEvent
public import TiltedIsing.Impl.Transfer.PhysicalSosLawNode

/-! # Exact RG-output condition used when averaging SOS locality
eq. (6.15) [`eq:history-witness-tail`]. The probability is
under the actual diagonal SOS image law: its matching weight is the
complete physical SOS fiber partition from Proposition 6.10 [`prop:history-rooting`].
This module states the undelivered RG output; it does not prove that output.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge Filter Topology
open scoped Classical
noncomputable section

/-- The actual diagonal-image probability of the reference-only witness
event. Uniform rooting cancels in this ratio. -/
def sosInteractingWitnessProbability (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : ℝ :=
  (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    if sosReferenceWitnessEvent β n Θ₁ Θ₂ x s M.1.subgraph.edgeSet
      then physicalSosMatchingPartition β M else 0) /
    (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M)

/-- Exact statement of the undelivered RG output
eq. (6.15) [`eq:history-witness-tail`]. The compact slope
range is fixed before its constants and temperature threshold. The period
threshold then follows β, as in the standing SOS regime. -/
def SosInteractingWitnessTailStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
      sosInteractingWitnessProbability β n Θ₁ Θ₂ x s ≤
        C * Real.exp (-c * max (s:ℝ) (historyBudget β))

/-- The exact denominator in the source witness probability is positive;
this well-definedness fact is proved, not an added tail hypothesis. -/
theorem sosInteractingWitnessPartition_pos (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    0 < ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M := by
  have hh := (physicalSos_partition_ratio β hβ n Θ₁ Θ₂).2.2
  have hp := physicalSos_partition_pos β hβ n Θ₁ Θ₂
  rw [hh] at hp
  have hc : 0 ≤ (((n:ℕ):ℝ)^2 /
      ((n:ℕ)*((n:ℕ)+(Θ₁:ℕ)+(Θ₂:ℕ)):ℕ)) := by positivity
  by_contra hn
  have hle := le_of_not_gt hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc hle)) hp

end
end TiltedIsing.Impl.Sos
end

/-!
## Exact undelivered dependency

```lean
def SosInteractingWitnessTailStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
      sosInteractingWitnessProbability β n Θ₁ Θ₂ x s ≤
        C * Real.exp (-c * max (s:ℝ) (historyBudget β))
```

* Output condition only: no theorem asserting this Prop is introduced.
* Compact positive slope range: `K` and `CompactPositiveSlopes K` are fixed first.
* Constants: `∃ C c β₀`, with `C,c > 0`; the constants and temperature threshold may depend on K.
* Large inverse temperature and sufficiently large tori: `∀ β ≥ β₀`, then N.
* Uniform roots and sizes: `∀ x s`, with the source `s≥1` premise.
* Reference event and law: `sosInteractingWitnessProbability`, the literal
  event under the actual physical matching-fiber partition weights.
* Exponential tail: exactly `C*exp(-c*max(s,Bβ))`.
* Denominator positivity is independently proved by
  `sosInteractingWitnessPartition_pos` in the actual physical-law regime.
-/
