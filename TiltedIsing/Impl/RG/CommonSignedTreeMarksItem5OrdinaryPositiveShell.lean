-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryPinned
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedLocalBudget

/-! # Positive-shell induction estimate for the ordinary allocated word

This is the empty-word part of the child induction for Lemma 5.32 [`lem:marked-source-comparison`]. The finite Wick window and recursive child queries are those
of the simultaneous cutoff.
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

/-- Absolute mass before the trim of the selected arity part of the
ordinary Wick field. The exterior average, signed complete Wick
factor and earlier child addresses are those of `addressFieldMarks`. -/
noncomputable def ordinaryWickMarkMass {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (unary : Bool) (κ b τ : ℝ)
    (keep : List (Option ℕ) → Prop) : ENNReal :=
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  Item5OrdinaryRow.mass (fun r =>
    ∑ π : Equiv.Perm (Fin (r.1 + 1)),
      let p := r.slot.exteriorProbe D π
      ‖p.weight‖ₑ *
        ∑ i ∈ ((Item5FieldRootAddress.window (e := []) D j (F.1.lattice j)
            p.slot.positions).filter fun i => decide (i.1.siblings = 0) = unary),
          (i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
            (X.paired j).value (Y.paired j).value
            (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
            (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
            (X.addressRemainder j) (Y.addressRemainder j)
            (X.addressRemainderChange Y j)).cutoffMass F w) κ b s t

end Item5PrimitivePrefix

/-- The missing inherited ordinary Wick estimate. The four induction
hypotheses are occurrence masses at the previous depth on the same
cutoff. The strict scalar inequality leaves room to combine both Wick
sums with the existing direct carry at rate `3/4`. -/
def KernelChart.Item5OrdinaryPositiveShellEstimate (D : KernelChart)
    (c₁ cΓ M κ₀ ρ Cend Cz Cs : ℝ) : Prop :=
  (∀ j, D.sampler.Valid D.shell (j + 1)) →
  0 < c₁ → 0 < cΓ → 0 < M → 0 < κ₀ → 0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
  ∃ κ κWide b bWide τ δ₀ B Btag Ctrim Cu Cb : ℝ,
    0 < κ ∧ κ + 12 * τ ≤ κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ b ∧ 2 * b ≤ bWide ∧
    0 < τ ∧ 0 < δ₀ ∧ Cz * δ₀ ^ 2 ≤ 1 / 96 ∧
    0 < B ∧ 0 < Btag ∧ 0 < Ctrim ∧ 0 < Cu ∧ 0 < Cb ∧
    let gain := (2 : ℝ) ^ (-(15 / 16 : ℝ)) + Ctrim * (Cu * cΓ / b ^ 2 + Cb * δ₀)
    gain < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
    Btag * gain + B * Ctrim * Cb ≤ Btag * (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
    (∀ (F : Item5JointWindow) (j : ℕ) (A : Item5OrdinaryRow → ENNReal),
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + 1)
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F j A) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass A κ b s t) ∧
    ∀ (X Y : Item5PrescribedExpansion D) (δ η q aIn : ℝ) (a : ℕ → ℝ) (J : ℕ),
      0 ≤ δ → δ ≤ δ₀ → 0 ≤ q →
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
          let E := B * act * memory (3 / 4) j (birth.getD 0)
          let Etag := Btag * q * act * memory (3 / 4) j (birth.getD 0)
          let all := fun _ : List (Option ℕ) => True
          let tagged := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
          let N (V : Item5PrimitivePrefix D) (keep : List (Option ℕ) → Prop) :=
            Item5OrdinaryRow.mass (fun r => (V.addressRemainder j r.slot).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
          let Nmark (keep : List (Option ℕ) → Prop) :=
            Item5OrdinaryRow.mass (fun r => (old.addressRemainderChange new j r.slot).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
          (N old all ≤ ENNReal.ofReal (B * δ) ∧ N new all ≤ ENNReal.ofReal (B * δ)) →
          (N old tagged ≤ ENNReal.ofReal (B * q) ∧ N new tagged ≤ ENNReal.ofReal (B * q)) →
          Nmark all ≤ ENNReal.ofReal E → Nmark tagged ≤ ENNReal.ofReal Etag →
          old.ordinaryWickMarkMass new F j true κ b τ all ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * E) ∧
          old.ordinaryWickMarkMass new F j false κ b τ all ≤ ENNReal.ofReal (Cb * δ * E) ∧
          old.ordinaryWickMarkMass new F j true κ b τ tagged ≤
            ENNReal.ofReal (Cu * cΓ / b ^ 2 * Etag) ∧
          old.ordinaryWickMarkMass new F j false κ b τ tagged ≤
            ENNReal.ofReal (Cb * δ * Etag + Cb * q * E)

end TiltedIsing.Impl.RG.Packet3
