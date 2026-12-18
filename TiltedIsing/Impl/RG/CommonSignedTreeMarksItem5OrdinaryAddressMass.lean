-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProbeTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressPrefix

/-! # Ordinary probe mass on the actual mixed-prefix occurrences -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5AddressFamily

/-- Weight an occurrence by its ordinary tags and its recorded segments,
after the signed evaluation of its complete centered Wick labels.
A fixed trim column leaves all three lists unchanged. -/
@[expose] noncomputable def cutoffMass (A : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) : ENNReal :=
  ∑ i ∈ A.select F, ‖A.coefficient i‖ₑ *
    w (A.ordinaryEndpoints i) (A.wickLinks i) (A.endpointLinks i)

theorem cutoffMass_scale (A : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (z : ℂ) :
    (A.scale z).cutoffMass F w = ‖z‖ₑ * A.cutoffMass F w := by
  simp only [cutoffMass, scale, enorm_mul, mul_assoc, Finset.mul_sum]

theorem cutoffMass_bind {I : Type} (P : Item5Cutoff → Finset I) (A : I → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (bind P A).cutoffMass F w = ∑ i ∈ P F, (A i).cutoffMass F w := by
  simp only [cutoffMass, bind, Finset.sum_sigma]

end Item5AddressFamily

namespace Item5OrdinaryTrimAddress

/-- Canonical ordinary probe routing yields the same finite absolute
mass when the complete input occurrences are priced individually.
This applies to tagged or segment-weighted subfamilies and keeps the
trim column outside the signed Wick coefficient. -/
theorem cutoffMass_probes (D : KernelChart) (j : ℕ)
    (u : Item5OrdinaryRow) (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (Item5AddressFamily.bind (fun G => u.slot.probeWindow G.1 j) fun i =>
      let p := u.slot.canonicalProbe D j i
      (A p.slot).scale p.weight).cutoffMass F w =
      probeMass D F.1 j (fun r => (A r.slot).cutoffMass F w) u := by
  classical
  rw [Item5AddressFamily.cutoffMass_bind]
  unfold probeMass
  change (∑ i ∈ window F.1 j,
    let p := canonicalProbe D j u.slot.degree u.slot.legs u.slot.positions i
    ((A p.slot).scale p.weight).cutoffMass F w) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Item5AddressFamily.cutoffMass_scale]
  rcases i with _ | i <;> rfl

end Item5OrdinaryTrimAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- An actual ordinary remainder in the finite prefix carries exactly
the absolute mass of its canonical probes applied to the complete
unchanged field addresses of the preceding shell. -/
theorem addressRemainder_succ_ordinary_cutoffMass (B : Item5PrimitivePrefix D)
    (j : ℕ) (u : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (B.addressRemainder (j + 1) u.slot).cutoffMass F w =
      Item5OrdinaryTrimAddress.probeMass D F.1 j
        (fun r => (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F w) u := by
  rw [addressRemainder]
  exact Item5OrdinaryTrimAddress.cutoffMass_probes D j u
    (fun r => B.addressField j r (B.addressRemainder j)) F w

/-- The same transport on the signed chronological addresses of two
mixed prefixes. The predecessor is the full signed field change on
the same cutoff, including its inherited and fresh occurrences. -/
theorem addressRemainderChange_succ_ordinary_cutoffMass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (u : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (X.addressRemainderChange Y (j + 1) u.slot).cutoffMass F w =
      Item5OrdinaryTrimAddress.probeMass D F.1 j
        (fun r => (X.addressFieldChange Y j r.slot
          (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j)).cutoffMass F w) u := by
  rw [addressRemainderChange]
  exact Item5OrdinaryTrimAddress.cutoffMass_probes D j u
    (fun r => X.addressFieldChange Y j r
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)) F w

end Item5PrimitivePrefix

/-- Uniform transport of the joined ordinary masses on the actual
mixed finite prefixes. A single constant works for unchanged
occurrences and for the signed change between the two prefixes. -/
theorem KernelChart.item5OrdinaryAddressMass_transport (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        D.sampler.Valid D.shell (j + 1) →
        ∀ (F : Item5Cutoff) (X Y : Item5PrimitivePrefix D)
            (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          Item5OrdinaryRow.mass
              (fun r => (X.addressRemainder (j + 1) r.slot).cutoffMass F w) κ b t t ≤
            ENNReal.ofReal C * Item5OrdinaryRow.mass
              (fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F w) κ b s t
          ∧ Item5OrdinaryRow.mass
              (fun r => (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w) κ b t t ≤
            ENNReal.ofReal C * Item5OrdinaryRow.mass
              (fun r => (X.addressFieldChange Y j r.slot
                (X.addressRemainder j) (Y.addressRemainder j)
                (X.addressRemainderChange Y j)).cutoffMass F w) κ b s t := by
  obtain ⟨cap, hcap, hBound⟩ := Item5OrdinaryTrimAddress.summedProbeMass_bound D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hBound⟩ := hBound κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b hb j hv F X Y w s t
  constructor
  · simp_rw [X.addressRemainder_succ_ordinary_cutoffMass]
    exact hBound b hb j hv F.1 _
  · simp_rw [X.addressRemainderChange_succ_ordinary_cutoffMass]
    exact hBound b hb j hv F.1 _

end TiltedIsing.Impl.RG.Packet3
