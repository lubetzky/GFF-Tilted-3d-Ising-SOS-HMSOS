-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityTransport
public import TiltedIsing.Impl.RG.PeriodicLocalityShiftActivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgetFootprint

/-! # Activity determined by the intrinsically lifted torus pattern

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The actual quotient configuration equivalences are
applied to the common diagonal lift and to exterior replacement. There
is no large-period or embedded-neighborhood hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityIntrinsicActivityEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityIntrinsicActivityEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Match the pullback support convention with the intrinsic forward translation. -/
theorem quotientDiagonalShiftSupport_eq_periodicTranslation {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    quotientDiagonalShiftSupport (periodicActivityQuotient n Θ₁ Θ₂) (-K) (D : Set (TransverseTorus n Θ₁ Θ₂)) =
      (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂)) := by
  change {v : TransverseTorus n Θ₁ Θ₂ | v +
      (QuotientAddGroup.mk (-K, -K) : TransverseTorus n Θ₁ Θ₂) ∈ D} =
    (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))
  ext v
  change v + QuotientAddGroup.mk (-K, -K) ∈ D ↔
    v ∈ D.image (periodicLocalityColumnTranslation K)
  constructor
  · intro hv
    refine Finset.mem_image.mpr ⟨v + QuotientAddGroup.mk (-K, -K), hv, ?_⟩
    change (v + QuotientAddGroup.mk (-K, -K)) + QuotientAddGroup.mk (K, K) = v
    rw [add_assoc, ← QuotientAddGroup.mk_add]
    have hp : ((-K, -K) : HexCoord) + (K, K) = 0 := by ext <;> simp
    rw [hp, QuotientAddGroup.mk_zero, add_zero]
  · intro hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
    have he : v + QuotientAddGroup.mk (-K, -K) = w := by
      rw [← hwv]
      change (w + QuotientAddGroup.mk (K, K)) + QuotientAddGroup.mk (-K, -K) = w
      rw [add_assoc, ← QuotientAddGroup.mk_add]
      have hp : ((K, K) : HexCoord) + (-K, -K) = 0 := by ext <;> simp
      rw [hp, QuotientAddGroup.mk_zero, add_zero]
    rwa [he]

/-- Local footprint height recovery implies equality of actual quotient
activities under the intrinsic shift, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicActualActivity_eq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K) :
    periodicActivity β φ D =
      periodicActivity β ψ (periodicLocalitySupportTranslation K D) := by
  let Q := periodicActivityQuotient n Θ₁ Θ₂
  let h := periodicReferenceHeight φ
  let g := periodicReferenceHeight ψ
  have heq : ∀ x ∈ nbhd1 (quotientSupportLift Q
      (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))),
      (quotientDiagonalShiftHeight Q (-K) h).val x = g.val x := by
    intro x hx
    have hx2 : x ∈ nbhd2 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))) :=
      (show sqStarDistToSet x (quotientSupportLift Q
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))) ≤ 1 from hx).trans (by norm_num)
    have hN := nbhd2_mem_periodicFootprintNeighborhood _ x hx2
    have hh := periodicReference_localHeight_inverse φ ψ D K hheight x hN
    change φ.height (x + (-K, -K)) - -K = ψ.height x
    omega
  change quotientDefectActivity β Q h (D : Set (TransverseTorus n Θ₁ Θ₂)) =
    quotientDefectActivity β Q g (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))
  calc
    _ = quotientDefectActivity β Q (quotientDiagonalShiftHeight Q (-K) h)
        (quotientDiagonalShiftSupport Q (-K) (D : Set (TransverseTorus n Θ₁ Θ₂))) :=
      quotientDefectActivity_diagonalShift β Q (-K) h _
    _ = quotientDefectActivity β Q (quotientDiagonalShiftHeight Q (-K) h)
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂)) := by
      rw [quotientDiagonalShiftSupport_eq_periodicTranslation]
    _ = _ := quotientDefectActivity_eq_of_localHeight β Q _ g _ heq

/-- A single intrinsic shift preserves every candidate's actual quotient
activity. This proves the activity step in the proof of Lemma 4.10 [`lem:periodic-locality`] directly on
configuration-space fibers, including noncontractible supports. -/
theorem periodicLocality_activity {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ D : Finset (TransverseTorus n Θ₁ Θ₂),
      (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ (P : Set (PeriodicTile n Θ₁ Θ₂)) →
      periodicActivity β φ D =
        periodicActivity β ψ (periodicLocalitySupportTranslation K D) := by
  obtain ⟨K, hface⟩ := periodicReference_faceAt_intrinsicTranslation φ ψ P hPφ hPψ hconn
  refine ⟨K, ?_⟩
  intro D hD
  exact periodicActualActivity_eq_of_localHeight β φ ψ K D
    (periodicReference_columnHeight_shift_of_footprint_fixed_translation
      φ ψ P hPφ hPψ hconn K hface D hD)

end
end TiltedIsing.Impl.RG

/-!
## Activity-step statement (partial progress on `lem:periodic-locality`)

This is the actual-activity ingredient in the proof of Lemma 4.10 [`lem:periodic-locality`], not a declaration
of the full locality node or its planar-agreement clause.

```lean
theorem periodicLocality_activity {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ D : Finset (TransverseTorus n Θ₁ Θ₂),
      (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ (P : Set (PeriodicTile n Θ₁ Θ₂)) →
      periodicActivity β φ D =
        periodicActivity β ψ (periodicLocalitySupportTranslation K D)
```

* Every pair of compatible reference tilings: `φ ψ : PeriodicFootprintReference n Θ₁ Θ₂`.
* The common torus pattern and its occurrence in both references: `P`, `hPφ`, `hPψ`.
* Connectedness: `hconn` is connectedness of the induced honeycomb graph on the pattern's triangles.
* The intrinsic diagonal ambiguity is one integer: `∃ K`, before all candidate supports.
* Candidate supports with footprint inside P: `∀ D`, followed by the footprint subset implication.
* The actual activities agree: the final equality of `periodicActivity`, which is the
  excess-weighted sum over the quotient one-step configuration carrier.
* No large-n, contractibility, local-height or weight-equivalence assumption is added.
* Remaining node clauses: deterministic enlargement/family transport, equality of
  full/thin/fat coefficient sums, and agreement with a planar lift under the printed cutoff.
-/

