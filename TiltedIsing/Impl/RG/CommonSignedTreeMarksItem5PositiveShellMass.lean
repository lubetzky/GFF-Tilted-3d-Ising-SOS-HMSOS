-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPositiveShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePivot

/-! # Inherited positive-shell masses on the actual allocated cutoff families -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The strong joined occurrence norm at one source pin. The spatial
weight is at `s` and the engineering and retained jet weights at `t`.
The source degree is `m + 1` and every ordered label is counted. -/
noncomputable def item5SourceAddressMassAtPin (A : Item5RemainderSlot → ENNReal)
    (κ b s t : ℝ) (m : ℕ) (y : Pt) : ENNReal :=
  ∑' n : ℕ, ∑' e : Item5PinnedSources m y, ∑' l : Fin (n + 2) → JetLeg,
    ∑' x : Fin (n + 2) → Pt,
      ENNReal.ofReal (b ^ (n + 2) / (n + 2).factorial *
        t ^ (-engineeringDimension (n + 2) (m + 1)) * t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.val))))) *
        A ⟨List.ofFn e.val, n + 2, l, x⟩

namespace Item5PrimitivePrefix

/-- The absolute unary or branching Wick mass before the trim, on the
same allocated address families and cutoff as the chronological
difference. The exterior average is included once. -/
noncomputable def sourceWickMarkMassAtPin {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (unary : Bool) (κ b τ : ℝ) (m : ℕ) (y : Pt)
    (keep : List (Option ℕ) → Prop) : ENNReal :=
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  item5SourceAddressMassAtPin (fun r =>
    ∑ π : Equiv.Perm (Fin r.degree),
      let p := r.exteriorProbe D π
      ‖p.weight‖ₑ *
        ∑ i ∈ ((Item5FieldRootAddress.window (e := p.slot.word) D j (F.1.lattice j)
            p.slot.positions).filter fun i => decide (i.1.siblings = 0) = unary),
          (i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
            (X.paired j).value (Y.paired j).value
            (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
            (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
            (X.addressRemainder j) (Y.addressRemainder j)
            (X.addressRemainderChange Y j)).cutoffMass F w) κ b s t m y

end Item5PrimitivePrefix

/-- The fixed-pin formulation of the inherited step, retained for comparison
with the occurrence envelope and the fixed-pin regressions. -/
def KernelChart.Item5PositiveWickEstimateAtPin (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  (∀ j, D.sampler.Valid D.shell (j + 1)) →
  0 < c₁ → 0 < cΓ → 0 < M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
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
              let N (p : Item5RemainderSlot → Item5AddressFamily) (keep : List (Option ℕ) → Prop)
                  (u : ℕ) (y : Pt) := item5SourceAddressMassAtPin (A p keep) κ b s s u y
              let E := fun keep y => old.sourceWickMarkMassAtPin new F j true κ b τ m y keep
              let G := fun keep y => old.sourceWickMarkMassAtPin new F j false κ b τ m y keep
              let Dmark := old.addressRemainderChange new j
              (∀ p ∈ ({old, new} : Set (Item5PrimitivePrefix D)),
                N₀ (p.addressRemainder j) all ≤ ENNReal.ofReal (B₀ * δ) ∧
                N₀ (p.addressRemainder j) tagged ≤ ENNReal.ofReal (B₀ * q) ∧
                ∀ u ≤ m, ∀ y,
                  N (p.addressRemainder j) all u y ≤ ENNReal.ofReal (B u * growth u) ∧
                  N (p.addressRemainder j) tagged u y ≤ ENNReal.ofReal (Btag u * q * growth u)) →
              N₀ Dmark all ≤ ENNReal.ofReal (B₀ * d) →
              N₀ Dmark tagged ≤ ENNReal.ofReal (Btag₀ * q * d) →
              (∀ u < m, ∀ y,
                N Dmark all u y ≤ ENNReal.ofReal (V u * growth u * d) ∧
                N Dmark tagged u y ≤ ENNReal.ofReal (Vtag u * q * growth u * d)) →
              ∀ (Vₘ Vtagₘ : ℝ), 0 ≤ Vₘ → 0 ≤ Vtagₘ →
              (∀ y, N Dmark all m y ≤ ENNReal.ofReal (Vₘ * growth m * d) ∧
                N Dmark tagged m y ≤ ENNReal.ofReal (Vtagₘ * q * growth m * d)) →
              ∀ y,
                E all y ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * Vₘ * growth m * d) ∧
                E tagged y ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * Vtagₘ * q * growth m * d) ∧
                G all y ≤ ENNReal.ofReal ((Cb * δ * Vₘ + L) * growth m * d) ∧
                G tagged y ≤ ENNReal.ofReal ((Cb * δ * Vtagₘ + Cb * Vₘ + Ltag) * q * growth m * d)

end TiltedIsing.Impl.RG.Packet3
