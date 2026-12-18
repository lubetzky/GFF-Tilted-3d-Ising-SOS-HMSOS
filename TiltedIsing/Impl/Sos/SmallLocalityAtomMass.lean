-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityAtomTransport
public import TiltedIsing.Impl.Sos.SmallLocalityMassReindex

/-! # The actual thin/fat statistic on the atom presentation

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The total high-excess footprint mass
is an additive statistic of the isolated actual history components.
Both parts of the enlarged coefficient can therefore be reindexed on
the same exact atom-family carrier as the full coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance atomMassTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance atomMassAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The contribution of one actual atom to the source high-excess footprint mass. -/
def sosBaseAtomHighMass (β : ℝ) (a : SosEnlargedBaseAtom φ hφ) : ℝ :=
  if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
    (sosBaseAtomFootprint a).card else 0

/-- The sole component's allocated excess is exactly the atom's full excess. -/
theorem sosBaseAtomComponent_excess (a : SosEnlargedBaseAtom φ hφ) :
    sosComponentTotalExcess a.1 (sosBaseAtomComponent a) = a.1.excess :=
  (sosSingleComponentHistory_excess_eq_component (sosExpansion_singleEquiv a)).symm

/-- Isolation preserves the base footprint, independently of the sole component label. -/
theorem sosEnlargedComponentAtom_footprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    sosBaseAtomFootprint (sosEnlargedComponentAtom h C) =
      sosStackCoverComponentPeriodicTiles h C := by
  letI : Subsingleton (historyOverlapGraph
      (sosSelectedTwoStepHistory h (fun D => D = C))).ConnectedComponent :=
    (sosGrouping_singleComponent_connected h C).preconnected.subsingleton_connectedComponent
  unfold sosBaseAtomFootprint sosEnlargedComponentAtom
  rw [show sosBaseAtomComponent
      (⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosGrouping_singleComponent_connected h C⟩ : SosEnlargedBaseAtom φ hφ) =
      sosEnlargedIsolatedComponent h C from Subsingleton.elim _ _]
  exact sosEnlargedIsolatedComponent_tiles h C

/-- The atom classifier is exactly the original source component classifier. -/
theorem sosEnlargedComponentAtom_highMass (β : ℝ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    sosBaseAtomHighMass β (sosEnlargedComponentAtom h C) =
      if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
          sosComponentTotalExcess h C then
        ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) else 0 := by
  unfold sosBaseAtomHighMass
  rw [sosEnlargedComponentAtom_footprint]
  have he : (sosEnlargedComponentAtom h C).1.excess = sosComponentTotalExcess h C :=
    sosGrouping_componentHistory_excess h C
  rw [he]

/-- The full high-excess mass is preserved by the actual history-to-atom equivalence. -/
theorem sosEnlargedHighExcessFootprintSize_eq_atoms (β : ℝ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedHighExcessFootprintSize β h =
      ∑ a ∈ (sosHistory_baseAtomEquiv h).1, sosBaseAtomHighMass β a := by
  calc
    _ = ∑ C : (historyOverlapGraph h).ConnectedComponent,
        sosBaseAtomHighMass β (sosEnlargedComponentAtom h C) := by
      unfold sosEnlargedHighExcessFootprintSize
      apply Fintype.sum_congr
      intro C
      exact (sosEnlargedComponentAtom_highMass β h C).symm
    _ = ∑ a : (sosHistory_baseAtomEquiv h).1, sosBaseAtomHighMass β a.1 :=
      (sosHistory_baseAtomIndexEquiv h).sum_comp (fun a => sosBaseAtomHighMass β a.1)
    _ = _ := Finset.sum_coe_sort _ _

/-- Reindex the actual enlarged history sum with an arbitrary test on its high-excess
mass. The choices `threshold ≤ mass` and its negation give thin and fat separately. -/
theorem sosEnlargedTestedCoefficient_eq_atoms {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (test : ℝ → Prop) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosEnlargedSummandIncluded S h P ∧ test (sosEnlargedHighExcessFootprintSize β h) then
        sosEnlargedCoefficientWeight β h else 0) =
      EnlargedGas.massTestCoefficient sosBaseAtomFootprint (sosBaseAtomPattern S)
        (fun a : SosEnlargedBaseAtom φ hφ => ENNReal.ofReal (Real.exp (-β * a.1.excess)))
        (sosBaseAtomHighMass β) test P := by
  rw [EnlargedGas.massTestCoefficient_eq_compatible_tsum]
  rw [← (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).tsum_eq]
  apply tsum_congr
  intro h
  simp only [← sosEnlargedHighExcessFootprintSize_eq_atoms,
    ← sosEnlargedSummandIncluded_iff_atoms S h P]
  by_cases ht : sosEnlargedSummandIncluded S h P ∧
      test (sosEnlargedHighExcessFootprintSize β h)
  · rw [if_pos ht, if_pos ht]
    exact sosHistory_baseAtomEquiv_weight β h
  · rw [if_neg ht, if_neg ht]

/-- The thin part is the same exact atom sum with the source mass threshold. -/
theorem sosEnlargedThinCoefficient_eq_atoms {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      EnlargedGas.massTestCoefficient sosBaseAtomFootprint (sosBaseAtomPattern S)
        (fun a : SosEnlargedBaseAtom φ hφ => ENNReal.ofReal (Real.exp (-β * a.1.excess)))
        (sosBaseAtomHighMass β) (fun m => historyThinThreshold β * P.card ≤ m) P :=
  sosEnlargedTestedCoefficient_eq_atoms S P _

/-- The fat part is the complementary source test on the identical atom carrier. -/
theorem sosEnlargedFatCoefficient_eq_atoms {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      EnlargedGas.massTestCoefficient sosBaseAtomFootprint (sosBaseAtomPattern S)
        (fun a : SosEnlargedBaseAtom φ hφ => ENNReal.ofReal (Real.exp (-β * a.1.excess)))
        (sosBaseAtomHighMass β) (fun m => ¬ historyThinThreshold β * P.card ≤ m) P :=
  by
    refine Eq.trans ?_ (sosEnlargedTestedCoefficient_eq_atoms (φ := φ) (hφ := hφ) S P
      (fun m => ¬ historyThinThreshold β * P.card ≤ m))
    unfold sosEnlargedFatCoefficient
    apply tsum_congr
    intro h
    by_cases hi : sosEnlargedSummandIncluded S h P
    · by_cases ht : sosEnlargedSummandIsThin β h P
      · simp [hi, ht, show historyThinThreshold β * P.card ≤
          sosEnlargedHighExcessFootprintSize β h from ht]
      · simp [hi, ht, show ¬ historyThinThreshold β * P.card ≤
          sosEnlargedHighExcessFootprintSize β h from ht]
    · simp [hi]

end
end TiltedIsing.Impl.Sos
end
