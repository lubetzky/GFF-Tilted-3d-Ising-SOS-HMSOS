-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFactors

import Mathlib.Tactic

/-! # Independent old-unit tables and joined endpoint budgets

Lemma 5.32 [`lem:marked-source-comparison`].
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The two prescribed expansions can use different old-unit covariances and
outgoing reference ratios even when their entire histories agree. -/
structure Item5PrescribedExpansion (D : KernelChart) extends Item5Expansion D where
  oldPair : ℕ → JetKernelOneStepPairingData D.p
  outgoing : ℕ → ℂ

namespace Item5PrescribedExpansion

variable {D : KernelChart}

/-- Convert the old-unit pairing once. Both recursive inputs consume the
resulting table through the common prescribed-prefix evaluator. -/
noncomputable def toPrimitive (X : Item5PrescribedExpansion D) : Item5PrimitivePrefix D :=
  ⟨X.toItem5Expansion, fun j => rescalePairing (X.oldPair j) (1 + (X.history j).2), X.outgoing⟩

/-- Evaluate the old-unit and outgoing tables on one production history. -/
noncomputable def ofExpansion (X : Item5Expansion D) (ref : ReferenceScalar) :
    Item5PrescribedExpansion D :=
  ⟨X, fun j => D.oldUnitPair (X.state j).1, X.outgoingRatio ref⟩

/-- At a fixed shell the prepared variation splits into the old-unit
covariance change and the incoming-ratio change. Equal histories cancel
the second term and leave the covariance comparison. -/
theorem toPrimitive_paired_sub (X Y : Item5PrescribedExpansion D) (j : ℕ) (l r : JetLeg × Pt) :
    (Y.toPrimitive.paired j).value l r - (X.toPrimitive.paired j).value l r =
      (1 + (Y.history j).2) * ((Y.oldPair j).value l r - (X.oldPair j).value l r) +
      ((Y.history j).2 - (X.history j).2) * (X.oldPair j).value l r := by
  simp only [toPrimitive, rescalePairing]
  ring

/-- Production preparation agrees at each visited shell under the nonzero
incoming divisor guard for that shell. -/
theorem ofExpansion_paired (X : Item5Expansion D) (ref : ReferenceScalar) (j : ℕ)
    (hz : 1 + (X.history j).2 ≠ 0) :
    ((ofExpansion X ref).toPrimitive.paired j) = D.pair (X.state j).1 :=
  D.rescale_oldUnitPair (X.state j).1 hz

/-- The production specialization recovers the prepared table used in both the
ordinary and sourced recursion. -/
theorem ofExpansion_toPrimitive (X : Item5Expansion D) (ref : ReferenceScalar)
    (hz : ∀ j, 1 + (X.history j).2 ≠ 0) :
    (ofExpansion X ref).toPrimitive = Item5PrimitivePrefix.ofExpansion X ref := by
  have h : (fun j => rescalePairing (D.oldUnitPair (X.state j).1) (1 + (X.history j).2)) =
      fun j => D.pair (X.state j).1 := by
    funext j
    exact D.rescale_oldUnitPair (X.state j).1 (hz j)
  simp only [toPrimitive, ofExpansion, Item5PrimitivePrefix.ofExpansion, h]

/-- The single-shell connected scalar in the given pairing and field units. -/
noncomputable def connectedOutput (X : Item5PrescribedExpansion D) (j : ℕ) : SourceWord → Raw :=
  fun e => sourceRGRawSector (n := 0) (fun _ _ =>
    connectedScalar (X.toPrimitive.paired j) (X.toPrimitive.sourcePrepared j) e)

/-- The singleton uses the fixed spatial trim. The higher positive orders
retain all their field-bearing degrees. -/
noncomputable def sourcedRemainder (X : Item5PrescribedExpansion D) (j : ℕ) : SourceWord → Raw :=
  Item5Expansion.positiveWords (X.toPrimitive.sourcePrefix (j + 1))

/-- The only positive local readout is the generated source bilinear. -/
noncomputable def positiveBeta (X : Item5PrescribedExpansion D) (j : ℕ) : SourceWord → Raw :=
  X.toPrimitive.positiveBeta j

/-- The prescribed remainder specializes to the production sourced prefix. -/
theorem ofExpansion_sourcedRemainder (X : Item5Expansion D) (ref : ReferenceScalar)
    (hz : ∀ j, 1 + (X.history j).2 ≠ 0) (j : ℕ) :
    (ofExpansion X ref).sourcedRemainder j = X.remainder j := by
  simp only [sourcedRemainder, Item5Expansion.remainder, ofExpansion_toPrimitive X ref hz,
    Item5PrimitivePrefix.ofExpansion_sourcePrefix]

/-- The prescribed scalar specializes to the production connected scalar. -/
theorem ofExpansion_connectedOutput (X : Item5Expansion D) (ref : ReferenceScalar)
    (hz : ∀ j, 1 + (X.history j).2 ≠ 0) (j : ℕ) :
    (ofExpansion X ref).connectedOutput j = X.scalar j := by
  have hs : (Item5PrimitivePrefix.ofExpansion X ref).state j = X.state j := by
    unfold Item5PrimitivePrefix.state Item5Expansion.state
    rw [Item5PrimitivePrefix.ofExpansion_ordinaryPrefix]
    rfl
  have hp : ((Item5PrimitivePrefix.ofExpansion X ref).paired j) = D.pair (X.state j).1 := rfl
  have hU : (Item5PrimitivePrefix.ofExpansion X ref).sourcePrepared j =
      D.sourceInput (X.state j) (D.sourcePrefix X.state X.initial X.source j) (X.source j) := by
    simp only [Item5PrimitivePrefix.sourcePrepared, hs, Item5PrimitivePrefix.ofExpansion_sourcePrefix]
    rfl
  unfold connectedOutput Item5Expansion.scalar
  rw [ofExpansion_toPrimitive X ref hz, hp, hU]

/-- Admissibility at the wide input weights. The ordinary endpoint uses the
spanning-tree covering norm, and the source endpoint includes its free part. -/
def Admissible (X : Item5PrescribedExpansion D)
    (κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ) (J : ℕ) : Prop :=
  (X.history 0).2 = 0 ∧
  wickJoinedNormAt X.ordinary κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ ∧
  SourceLaw X.initial ∧ KernelChart.sourceSymmetry X.initial ∧ SourceTranslation D.p X.initial ∧
  item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b
    (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal Cend ∧
  ∀ j ≤ J, ‖(X.history j).1‖ ≤ δ ∧
    ‖(X.history j).2‖ ≤ Cz * δ ^ 2 ∧ ‖X.outgoing j‖ ≤ Cz * δ ^ 2 ∧
    (∀ e v w, ‖X.source j e v w‖ ≤ Cs * (2 : ℝ) ^ (η * (j : ℝ))) ∧
    D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M

/-- Relative bounds on an old-unit covariance difference. Each selected sine
endpoint gains its signed displacement factor before the absolute value. On
plain shells only the two absent axes are tested. Ordinary Gram control
belongs to the two admissibility predicates. -/
def RelativePairing (X Y : Item5PrescribedExpansion D) (t : ℕ)
    (κ c₁ cΓ M d : ℝ) : Prop :=
  let s := infraredScale D.shell t
  ∀ (α β : Option (Fin 2)),
    (D.loc = .sine ∧ 0 < t ∨ α = none ∧ β = none) →
    let diff := fun l r => sineWickCovariance (Y.oldPair t).value α β l r -
      sineWickCovariance (X.oldPair t).value α β l r
    (∀ l r : JetLeg, let F (x : Pt) := ‖diff (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ (d * c₁ / s) *
        item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β r) ∧
    ∀ l r : JetLeg × Pt, ‖diff l r‖ ≤ (d * cΓ * s) *
        item5CenteredLegCost (M * s) s α l.1 * item5CenteredLegCost (M * s) s β r.1

/-- Price the two endpoint changes and the primitive shell changes on the
same geometry. The relative covariance budget uses only lines and entries. -/
def DifferenceBudget (X Y : Item5PrescribedExpansion D)
    (κ b ρ c₁ cΓ M η aIn : ℝ) (a : ℕ → ℝ) (J : ℕ) : Prop :=
  0 ≤ aIn ∧
  wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κ b
    (infraredScale D.shell 0) ≤ ENNReal.ofReal aIn ∧
  item5EndpointMass
    (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κ b (infraredScale D.shell 0) ρ ≤
    ENNReal.ofReal aIn ∧
  ∀ t ≤ J, 0 ≤ a t ∧
    ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
      ‖X.outgoing t - Y.outgoing t‖ ≤ a t ∧
    (∀ e v w, ‖X.source t e v w - Y.source t e v w‖ ≤
      a t * (2 : ℝ) ^ (η * (t : ℝ))) ∧
    X.RelativePairing Y t κ c₁ cΓ M (a t)

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
