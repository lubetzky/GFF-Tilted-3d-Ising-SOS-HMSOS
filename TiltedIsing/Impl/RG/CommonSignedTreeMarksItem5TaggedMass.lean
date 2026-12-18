-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteMarkedStatement

/-! # Mass restricted by an additional interaction and connecting segments

Manuscript Lemma 5.32 [`lem:marked-source-comparison`] and All selections are
on occurrences of the common family, before taking the spatial norm.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A connecting path selects recursive Wick links and internal links of
initial endpoints. Each occurrence can be selected once, including on
overlapping paths. Different links at the same sites remain distinct. -/
abbrev Item5AddressFamily.ConnectingSegments (A : Item5AddressFamily) :=
  (i : A.Ix) → Finset (Fin (A.wickLinks i).length ⊕ Fin (A.endpointLinks i).length)

/-- Wick links keep their own shells. Internal endpoint links use the
endpoint's birth shell, including along a carry to a later observation. -/
noncomputable def Item5AddressFamily.segmentLength (A : Item5AddressFamily)
    (D : KernelChart) (i : A.Ix) :
    Fin (A.wickLinks i).length ⊕ Fin (A.endpointLinks i).length → ℝ
  | .inl l =>
    let edge := (A.wickLinks i).get l
    conditionalRGScaledEdgeLength (infraredScale D.shell edge.shell) edge.black edge.white
  | .inr l =>
    let edge := (A.endpointLinks i).get l
    conditionalRGScaledEdgeLength (infraredScale D.shell 0) edge.1 edge.2

/-- At fixed positions keep the exponential of the selected segment lengths.
The signed sine fibres are already summed inside each coefficient. -/
noncomputable def Item5AddressFamily.markedMass (A : Item5AddressFamily)
    (D : KernelChart) (F : Item5Cutoff) (τ : ℝ)
    (keep : A.Ix → Prop) (path : A.ConnectingSegments) : ℝ := by
  classical
  exact ∑ i ∈ (A.select F).filter keep, ‖A.coefficient i‖ *
    Real.exp (τ * ∑ l ∈ path i, A.segmentLength D i l)

/-- Restrict by the presence of a distinct, untouched ordinary endpoint.
The tags select the initial ordinary endpoint or a set of prescribed
interaction scales. The budget applies on both sides of the telescope. -/
def Item5PrescribedExpansion.OrdinaryEndpointBudget {D : KernelChart}
    (X : Item5PrescribedExpansion D) (κ b : ℝ) (J : ℕ)
    (tags : Set (Option ℕ)) (q : ℝ) : Prop :=
  (none ∈ tags → wickJoinedNormAt X.ordinary κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal q) ∧
  ∀ t ≤ J, some t ∈ tags → ‖(X.history t).1‖ + ‖(X.history t).2‖ ≤ q

/-- The weighted absolute mass at one common cutoff, with the exponential
attached to the marked coefficient before summing output positions. -/
def Item5PrescribedExpansion.WeightedMarkedBoundsAt {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (F : Item5Cutoff) (κ b τ Cₘ η : ℝ)
    (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) (factor : ℝ)
    (keep : ∀ o : Item5Observation,
      (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).Ix → Prop)
    (path : ∀ o : Item5Observation,
      (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).ConnectingSegments) :
    Prop :=
  let s := infraredScale D.shell (j + 1)
  let A := activities j (1 / 4) aIn a
  let E := ENNReal.ofReal (factor * Cₘ * (2 : ℝ) ^ ((m : ℝ) * η * (j : ℝ)) * A)
  let evaluate (o : Item5Observation) :=
    (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).markedMass
      D F τ (keep o) (path o)
  let mass := Item5Observation.kernel fun o => (evaluate o : ℂ)
  jointSectorMass (mass 0) κ b s 0 (m - 1) ≤ E ∧
  (∑' n, jointSectorMass (mass 1) κ b s n (m - 1)) ≤ E ∧
  jointSectorMass (mass 2) κ b s 2 (m - 1) ≤ E ∧
  (m = 1 → ∀ k ≤ j, ∀ e v w v' w',
    evaluate (.unit k e v w v' w') ≤ factor * Cₘ * memory (1 / 4) j k * A)

/-- Both the full family and the subfamily with an additional required
ordinary endpoint keep the selected connecting exponential. The tagged
bound retains the endpoint activity even when it is zero. -/
def Item5PrescribedExpansion.WeightedMarkedBounds {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (κ κWide b bWide τ Cₘ η : ℝ)
    (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ (F : Item5Cutoff) (path : ∀ o : Item5Observation,
      (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).ConnectingSegments),
    X.WeightedMarkedBoundsAt Y F κ b τ Cₘ η m j aIn a 1 (fun _ _ => True) path ∧
    ∀ (tags : Set (Option ℕ)) (q : ℝ), 0 ≤ q →
      X.OrdinaryEndpointBudget κWide bWide j tags q →
      Y.OrdinaryEndpointBudget κWide bWide j tags q →
      X.WeightedMarkedBoundsAt Y F κ b τ Cₘ η m j aIn a q
        (fun o i => ∃ t ∈ (Item5Observation.addressChronological
          X.toPrimitive Y.toPrimitive j o).ordinaryEndpoints i, t ∈ tags) path

end TiltedIsing.Impl.RG.Packet3
