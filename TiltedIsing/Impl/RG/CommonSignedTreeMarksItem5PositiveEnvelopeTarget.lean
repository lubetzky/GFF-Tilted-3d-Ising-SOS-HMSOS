-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickEnvelopeRows

/-! # Translation-uniform induction target for the positive Wick step -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Reindex the same recursive occurrence at an absolute first-source
anchor. The choice is independent of the cutoff, weights and activity. -/
abbrev Item5RelativeOccurrenceTransport (A : Item5RemainderSlot → Item5AddressFamily) :=
  ∀ (m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m), (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix

/-- The three occurrence comparisons required by the internal envelope
target. All selection and coefficients are read from the actual families. -/
structure Item5PositiveAddressTransport (D : KernelChart) where
  remainder (X : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (X.addressRemainder j)
  marked (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (X.addressRemainderChange Y j)
  wick (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool) :
    Item5RelativeOccurrenceTransport (X.sourceWickAddresses Y j unary)

/-- The inherited positive-shell Wick estimate needed in the item 5
induction. The factor with the full marked source degree is linear
in that marked mass. The other branching allocations are estimated
from the smaller marked source degrees and the untouched children.
This proposition records the intermediate induction target. -/
def KernelChart.Item5PositiveWickEstimate (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  (∀ j, D.sampler.Valid D.shell (j + 1)) →
  0 < c₁ → 0 < cΓ → 0 < M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
  ∃ T : Item5PositiveAddressTransport D,
  ∃ κ κWide b bWide τ δ₀ η₀ B₀ Btag₀ Cu Cb : ℝ,
    0 < κ ∧ 12 * κ + 12 * τ ≤ κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ b ∧ 2 * b ≤ bWide ∧
    0 < τ ∧ 0 < δ₀ ∧ 0 < η₀ ∧ Cz * δ₀ ^ 2 ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < B₀ ∧ 0 < Btag₀ ∧ 0 < Cu ∧ 0 < Cb ∧
    ∀ (B Btag V Vtag : ℕ → ℝ) (m : ℕ),
      (∀ u ≤ m, 0 < B u ∧ 0 < Btag u) →
      (∀ u < m, 0 < V u ∧ 0 < Vtag u) →
      ∃ L Ltag : ℝ, 0 < L ∧ 0 < Ltag ∧
        ∀ (X Y : Item5PrescribedExpansion D) (δ η q aIn : ℝ) (a : ℕ → ℝ) (J : ℕ),
          0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ → 0 ≤ q →
          X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J →
          ∀ (tags : Set (Option ℕ)),
            X.OrdinaryEndpointBudget κWide bWide J tags q →
            Y.OrdinaryEndpointBudget κWide bWide J tags q →
            ∀ (F : Item5Cutoff) (j : ℕ), 0 < j → j ≤ J →
            ∀ (birth : Option ℕ), (∀ k, birth = some k → k < j) →
              let P := X.toPrimitive
              let Q := Y.toPrimitive
              let old := birth.elim P (fun k => P.replaceBefore Q k)
              let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
              let s := infraredScale D.shell j
              let act := birth.elim aIn a
              let d := act * memory (3 / 4) j (birth.getD 0)
              let growth (u : ℕ) := (2 : ℝ) ^ ((u + 1 : ℕ) * η * j)
              let all := fun _ : List (Option ℕ) => True
              let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
              let A (p : Item5RemainderSlot → Item5AddressFamily)
                  (keep : List (Option ℕ) → Prop) (r : Item5RemainderSlot) :=
                (p r).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
              let N₀ (p : Item5RemainderSlot → Item5AddressFamily) (keep : List (Option ℕ) → Prop) :=
                Item5OrdinaryRow.mass (fun r => A p keep r.slot) κ b s s
              let N (p : Item5RemainderSlot → Item5AddressFamily)
                  (pull : Item5RelativeOccurrenceTransport p) (keep : List (Option ℕ) → Prop)
                  (u : ℕ) (cap : ENNReal) :=
                Env (item5RelativeOccurrenceRow p (pull u) F
                  (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap
              let W (unary : Bool) (keep : List (Option ℕ) → Prop) (cap : ENNReal) :=
                Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new j unary)
                  (T.wick old new j unary m) F (Item5AddressFamily.allSegmentsWeight D τ keep)
                  κ b s (infraredScale D.shell (j + 1))) cap
              let Dmark := old.addressRemainderChange new j
              (∀ p ∈ ({old, new} : Set (Item5PrimitivePrefix D)),
                N₀ (p.addressRemainder j) all ≤ ENNReal.ofReal (B₀ * δ) ∧
                N₀ (p.addressRemainder j) tagged ≤ ENNReal.ofReal (B₀ * q) ∧
                ∀ u ≤ m,
                  N (p.addressRemainder j) (T.remainder p j) all u (ENNReal.ofReal (B u * growth u)) ∧
                  N (p.addressRemainder j) (T.remainder p j) tagged u (ENNReal.ofReal (Btag u * q * growth u))) →
              N₀ Dmark all ≤ ENNReal.ofReal (B₀ * d) →
              N₀ Dmark tagged ≤ ENNReal.ofReal (Btag₀ * q * d) →
              (∀ u < m,
                N Dmark (T.marked old new j) all u (ENNReal.ofReal (V u * growth u * d)) ∧
                N Dmark (T.marked old new j) tagged u (ENNReal.ofReal (Vtag u * q * growth u * d))) →
              ∀ (Vₘ Vtagₘ : ℝ), 0 ≤ Vₘ → 0 ≤ Vtagₘ →
              (N Dmark (T.marked old new j) all m (ENNReal.ofReal (Vₘ * growth m * d)) ∧
                N Dmark (T.marked old new j) tagged m (ENNReal.ofReal (Vtagₘ * q * growth m * d))) →
                W true all (ENNReal.ofReal (Cu * cΓ / b ^ 2 * Vₘ * growth m * d)) ∧
                W true tagged (ENNReal.ofReal (Cu * cΓ / b ^ 2 * Vtagₘ * q * growth m * d)) ∧
                W false all (ENNReal.ofReal ((Cb * δ * Vₘ + L) * growth m * d)) ∧
                W false tagged (ENNReal.ofReal ((Cb * δ * Vtagₘ + Cb * Vₘ + Ltag) * q * growth m * d))

end TiltedIsing.Impl.RG.Packet3
