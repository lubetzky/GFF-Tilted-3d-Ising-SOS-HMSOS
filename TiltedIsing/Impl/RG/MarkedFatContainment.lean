-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessFamily
public import TiltedIsing.Impl.Lozenge.GeometryMixedFatSize

/-!
# Fat coefficient patterns belong to the marked family

Eq. (3.9) [`eq:mixed-coefficient`] defines a mixed coefficient by summing compatible defect
families with connected enlarged-pattern overlap graph. The proof of Proposition 3.12 [`prop:mixed-envelopes`]
selects its fat summands by the good footprint mass. The carrier below
uses the actual quotient footprints and their deterministic enlargements.
Activities are arbitrary nonnegative extended reals: the containment
argument uses only the existence of a contributing summand, so applies
in particular to the HMSOS activities and to every finite restriction.
The extended sum also includes the unrestricted family without imposing
a finiteness hypothesis on the available defects.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Compatibility of physical transverse supports means separation by
more than one star step in their full periodic lifts (Lemma 2.11 [`lem:polymer-factorization`]; Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). It is not tested in a chosen period cell. -/
def periodicMixedCompatible {n Θ₁ Θ₂ : ℕ+}
    (D E : Finset (TransverseTorus n Θ₁ Θ₂)) : Prop :=
  ∀ x ∈ periodicSupportLift D, ∀ y ∈ periodicSupportLift E,
    ¬ (x = y ∨ SqStarAdj x y)

/-- The source overlap graph joins distinct supports exactly when
their enlarged patterns share a lozenge (§3.1.4 [`sec:hmsos-rg-input`]). -/
def periodicMixedOverlapGraph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R : ℝ) (hR : 2 ≤ R)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : SimpleGraph F where
  Adj D E := D ≠ E ∧
    (periodicEnlargedFootprint φ D.val B L R hR ∩
      periodicEnlargedFootprint φ E.val B L R hR).Nonempty
  symm := ⟨by intro D E h; exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨by intro D h; exact h.1 rfl⟩

/-- The geometric data indexing a mixed-coefficient summand, exactly
the three summation restrictions at eq. (3.9) [`eq:mixed-coefficient`]. -/
def IsPeriodicMixedSummand {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : Prop :=
  (∀ D ∈ F, PeriodicSupportConnected D) ∧
  (∀ D ∈ F, ∀ E ∈ F, D ≠ E → periodicMixedCompatible D E) ∧
  (periodicMixedOverlapGraph φ B L R hR F).Connected ∧
  P = F.biUnion (fun D => periodicEnlargedFootprint φ D B L R hR)

/-- The fat part of the mixed coefficient, with its decompositions
summed rather than retained as pattern labels (eq. (3.9) [`eq:mixed-coefficient`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]). Setting unavailable activities to zero gives restricted
coefficients with the same carrier. -/
def periodicMixedFatCoefficient {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
    if IsPeriodicMixedSummand φ B L R hR P F ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card
    then ∏ D ∈ F, z D else 0

/-- A nonzero coefficient supplies an actual fat summand. No
summability or positive-activity premise is needed for this implication. -/
theorem periodicMixedFatCoefficient_exists_summand {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal}
    {B L R d : ℝ} {hR : 2 ≤ R} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hc : periodicMixedFatCoefficient φ z B L R d hR P ≠ 0) :
    ∃ F, IsPeriodicMixedSummand φ B L R hR P F ∧
      periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card := by
  classical
  by_contra hn
  apply hc
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  have hF : ¬ (IsPeriodicMixedSummand φ B L R hR P F ∧
      periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) := fun h => hn ⟨F, h⟩
  exact if_neg hF

/-- Source compatibility in the full lift implies the disjointness
needed by the quotient twenty-five-footprint bound. -/
theorem IsPeriodicMixedSummand.pairwise_disjoint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {B L R : ℝ} {hR : 2 ≤ R}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))}
    (h : IsPeriodicMixedSummand φ B L R hR P F) :
    Pairwise (fun D E : F => Disjoint D.val E.val) := by
  intro D E hne
  apply Finset.disjoint_left.mpr
  intro v hvD hvE
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact h.2.1 D.val D.property E.val E.property
    (fun he => hne (Subtype.ext he)) x hvD x hvE (Or.inl rfl)

/-- The union equation can be indexed by the family subtype without
adding labels or duplicating supports. -/
theorem IsPeriodicMixedSummand.union_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {B L R : ℝ} {hR : 2 ≤ R}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))}
    (h : IsPeriodicMixedSummand φ B L R hR P F) :
    P = Finset.univ.biUnion (fun D : F => periodicEnlargedFootprint φ D.val B L R hR) := by
  rw [h.2.2.2]
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨D, hD, hq⟩ => ⟨⟨D, hD⟩, hq⟩,
    fun ⟨D, hq⟩ => ⟨D.val, D.property, hq⟩⟩

/-- `prop:mixed-envelopes#simultaneous-six-class`, the proof of Proposition 3.12 [`prop:mixed-envelopes`],
in the periodic setting of Proposition 3.12 [`prop:mixed-envelopes`]. Absolute constants precede
the inverse temperature, reference, activities, supports and pattern.
The hypothesis is an actual contributing fat summand, not a class
presentation. The output also proves the source minimum size. -/
theorem mixedEnvelopes_simultaneousSixClass :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      0 < β ∧ ∃ hR : 2 ≤ Sos.historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
      Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      ∀ (P : Finset (PeriodicTile n Θ₁ Θ₂))
        (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      IsPeriodicMixedSummand φ (Sos.historyBudget β) (Sos.historyLength β)
        (Sos.historyRadius β) hR P F →
      periodicMixedGoodMass φ (fun D : F => D.val) (Sos.historyBudget β) <
        Sos.historyThinThreshold β * P.card →
      Sos.historyBudget β ≤ P.card ∧
      (∑ D : F, ((periodicFootprintPattern φ D.val).card : ℝ)) ≤ 25 * P.card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
          (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β)
          (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) P.card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ P := by
  obtain ⟨C, c, hC, hc, hgeom⟩ := periodicMixedSixClass_of_scales
  refine ⟨C, c, hC, hc, ?_⟩
  have hsc := witnessScales_eventually hC hc (by norm_num : (0 : ℝ) < 1)
  have hd : Tendsto Sos.historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [hsc, eventually_gt_atTop (0 : ℝ),
    hd.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with β hsc hβ hd
  have hB : Sos.historyBudget β = witnessBudget β := by
    unfold Sos.historyBudget witnessBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have hR : 2 ≤ Sos.historyRadius β := hsc.1
  refine ⟨hβ, hR, ?_⟩
  intro n Θ₁ Θ₂ φ hsys P F hconn hF hgood
  have hL : C * Sos.historyRadius β ^ 2 ≤ Sos.historyLength β := hsc.2.2.1
  have hBscale : C * Sos.historyLength β ≤ Sos.historyBudget β := by rw [hB]; exact hsc.2.2.2.1
  have hPne : P.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨q, hq, _⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ P v.val).mp v.property
    exact ⟨q, hq⟩
  have hsize := periodicMixedFat_size φ (fun D : F => D.val)
    (fun D => (hF.1 D.val D.property).1) _ _ _ _ hR
    (by unfold Sos.historyBudget; positivity) hd P hPne hF.union_eq hgood
  exact ⟨hsize, hgeom n Θ₁ Θ₂ φ _ _ _ _ hR hL hBscale hsys F
    (fun D => D.val) (fun D => hF.1 D.val D.property) hF.pairwise_disjoint P hF.union_eq hconn hgood.le⟩

/-- Fat mixed-coefficient containment completes the marked-family
bridge, §4.1.3 [`sec:hmsos-rg-verification`]. This theorem discharges the presentation used
by `_of_fatPresentation` from a nonzero mixed fat coefficient. -/
theorem periodicMixedFatCoefficient_mem_markedWitnessFamily :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ Sos.historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
      Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      ∀ (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      periodicMixedFatCoefficient φ z (Sos.historyBudget β) (Sos.historyLength β)
        (Sos.historyRadius β) (Sos.historyThinThreshold β) hR P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily C β n Θ₁ Θ₂ := by
  obtain ⟨C, c, hC, hc, hevent⟩ := mixedEnvelopes_simultaneousSixClass
  refine ⟨max C 1, c, le_max_right _ _, hc, ?_⟩
  filter_upwards [hevent] with β hβ
  obtain ⟨hβ, hR, hb⟩ := hβ
  refine ⟨hR, ?_⟩
  intro n Θ₁ Θ₂ φ hsys z P hconn hcoef
  obtain ⟨F, hF, hgood⟩ := periodicMixedFatCoefficient_exists_summand hcoef
  obtain ⟨hsize, _, hp⟩ := hb n Θ₁ Θ₂ φ hsys P F hconn hF hgood
  obtain ⟨root⟩ := hconn.nonempty
  obtain ⟨p, hp⟩ := hp root.val root.property
  have hcard : (periodicTilePattern n Θ₁ Θ₂ P).card = P.card := hp ▸ p.size_eq
  let p' : PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
      (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β)
      (C * Sos.historyRadius β ^ 2 / Sos.historyLength β)
      (periodicTilePattern n Θ₁ Θ₂ P).card root.val :=
    { p with
      size_eq := p.size_eq.trans hcard.symm
      remainder_le := by rw [hcard]; exact p.remainder_le
      exceptional_le := by rw [hcard]; exact p.exceptional_le }
  exact mem_markedWitnessFamily_of_fatPresentation
    (by rwa [hcard]) hβ.le p' hp

end
end TiltedIsing.Impl.RG

/-!

### `mixedEnvelopes_simultaneousSixClass`

```lean
theorem mixedEnvelopes_simultaneousSixClass:
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
 0 < β ∧ ∃ hR: 2 ≤ Sos.historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
 Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 ∀ (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (F: Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 IsPeriodicMixedSummand φ (Sos.historyBudget β) (Sos.historyLength β)
 (Sos.historyRadius β) hR P F →
 periodicMixedGoodMass φ (fun D: F => D.val) (Sos.historyBudget β) <
 Sos.historyThinThreshold β * P.card →
 Sos.historyBudget β ≤ P.card ∧
 (∑ D: F, ((periodicFootprintPattern φ D.val).card: ℝ)) ≤ 25 * P.card ∧
 ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
 ∃ p: PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
 (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β)
 (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) P.card root,
 p.tiles = periodicTilePattern n Θ₁ Θ₂ P
```

* Absolute constants C(75), independent of all geometric data: `∃ C c`, before β.
* Large inverse temperature: `∀ᶠ β in atTop`; positive β and the derived radius bound are included.
* Fixed periodic reference and admissible large torus: `n Θ₁ Θ₂`, `φ`, and the radius/systole inequality. This is the periodic clause of Proposition 3.12 [`prop:mixed-envelopes`].
* Finite connected pattern: `P` and the induced-honeycomb `Connected` hypothesis, as in the statement preceding the mixed coefficient.
* Compatible summand family with connected overlap graph and union P: `IsPeriodicMixedSummand ... P F`. Its definition includes each actual connected transverse support, physical compatibility, the literal enlarged-pattern overlap graph, and the union equation; no presentation is assumed.
* Assignment to the fat part: the strict good-mass inequality; `periodicMixedGoodMass` counts footprint sizes with multiplicity.
* The minimum size Bβ: the first conclusion.
* Total bad-footprint mass ≤25|P|: the second conclusion proves the stronger bound for ALL footprints, hence for its bad subfamily.
* Simultaneous six class unions and removed pieces: the constructed `PeriodicSixUnionPresentation`, with its `union_eq`, `closure_eq`, actual finite ball centers, remainder and canonical fixed class labels.
* Exceptional count CR²(25s/L), with 25 absorbed into C(75): the presentation's `exceptional_le` at budget `C * R² / L` and size `P.card`.
* Remainder (dβ+CLβ/Bβ)s: the presentation's `remainder_le` with that exact budget.
* The counted object is the original pattern, without decomposition labels: `p.tiles = periodicTilePattern ... P`.

### `periodicMixedFatCoefficient_mem_markedWitnessFamily`

```lean
theorem periodicMixedFatCoefficient_mem_markedWitnessFamily:
 ∃ C c: ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
 ∃ hR: 2 ≤ Sos.historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
 Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 ∀ (z: Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 periodicMixedFatCoefficient φ z (Sos.historyBudget β) (Sos.historyLength β)
 (Sos.historyRadius β) (Sos.historyThinThreshold β) hR P ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily C β n Θ₁ Θ₂
```

* The marked family's fixed enlarged constant: `∃ C c`, before β, periods, reference, activities and pattern.
* Sufficiently large β and volume: `∀ᶠ β in atTop` and the radius/systole condition, which holds for all sufficiently large n because the systole is at least n/3.
* Actual fat coefficient patterns: `periodicMixedFatCoefficient ... P ≠ 0`. This coefficient is the source sum over compatible summands with connected enlarged-pattern overlap graph and the source strict fat-assignment test; its nonnegative activities are arbitrary, so the implication applies to the HMSOS activities and all their restrictions.
* Finite connected patterns in the statement of the source coefficient: the induced-honeycomb `Connected` hypothesis.
* Containment with the remainder C(dβ+Lβ/Bβ): membership in the existing `markedWitnessFamily C β ...`.
* At least Bβ tiles, matching validity, connectedness, geometric class cores and both budgets: all supplied by that membership. Duplicates are removed because it is membership of an actual pattern in a set, not of a summand or presentation.
* Reconstruction-witness containment is the previously compiled `PeriodicStackWitnessConclusion.mem_markedWitnessFamily`. The constant can be enlarged uniformly using `markedWitnessFamily_mono`.
* `_of_fatPresentation` is discharged here: the proof extracts a contributing summand, constructs its simultaneous presentation and proves its minimum size before applying that helper. The theorem does not take a presentation as a premise.

```text
'TiltedIsing.Impl.RG.mixedEnvelopes_simultaneousSixClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.periodicMixedFatCoefficient_mem_markedWitnessFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.periodicMixedFatCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicFootprintPattern_sum_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicMixedSixClass_of_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicMixedFat_size' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Intermediate proof
errors were corrected, without changing heartbeat limits. No earlier
periodic-witness proof file has been edited.

The source HMSOS activities' numerical estimates and their identification
with other packets' physical-fiber activity carriers are not proved in
this module. This containment theorem is uniform in the activity function
and does not need those estimates. It is not a proof of the activity sum,
merged numerical bounds, fat merged-support count, or marked collection
budget.
-/
