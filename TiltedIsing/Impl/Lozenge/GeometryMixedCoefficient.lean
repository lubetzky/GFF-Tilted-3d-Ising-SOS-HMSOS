-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPattern
public import TiltedIsing.Impl.Tetris.CorrectCount

/-!
# The positive mixed coefficient

Eq. (3.9) [`eq:mixed-coefficient`]: the sum uses actual HMSOS-restricted one-step
preimage counts and exactly the shared-lozenge overlap graph. The
extended nonnegative sum is defined without a convergence premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- HMSOS defect activity, Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; eq. (2.8) [`eq:activity`]. The
one-step count is restricted to the two HMSOS monotonicity constraints
using the `HMSOSOneStepPreimages`, as in §3.1 [`sec:hmsos`]. -/
def hmsosDefectActivity (φ : PlanarFootprintReference) (β : ℝ) (D : Finset Square) : ENNReal :=
  ∑' E : ℕ, ((HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).ncard : ENNReal) *
    ENNReal.ofReal (Real.exp (-β * (E : ℝ)))

theorem hmsosDefectActivity_le (φ : PlanarFootprintReference) (β : ℝ) (D : Finset Square) :
    hmsosDefectActivity φ β D ≤ defectActivity β (TiltedIsing.columnHeight φ.spin) D := by
  apply ENNReal.tsum_le_tsum
  intro E
  gcongr
  exact_mod_cast hmsosOneStepPreimageCount_le (TiltedIsing.columnHeight φ.spin) D E

/-- The defect supports summed in eq. (3.9) [`eq:mixed-coefficient`] are nonempty finite
square-star-connected sets. -/
def IsPlanarDefectSupport (D : Finset Square) : Prop :=
  D.Nonempty ∧ SqStarConnected (D : Set Square)

/-- The nonempty compatible connected decompositions with union `P`,
exactly the three restrictions under the sum in eq. (3.9) [`eq:mixed-coefficient`]. -/
def IsPlanarMixedSummand (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) : Prop :=
  F.Nonempty ∧
    (∀ D ∈ F, IsPlanarDefectSupport D) ∧
    (F : Set (Finset Square)).Pairwise (fun D E => ¬ footprintIncompatible D E) ∧
    ((enlargedPatternOverlapGraph φ β hR).induce (F : Set (Finset Square))).Connected ∧
    F.biUnion (enlargedPattern φ β hR) = P

/-- The mixed coefficient with an available-support restriction, Lemma 3.11 [`lem:mixed-locality`]. Restrictions select supports; they do not alter the geometry
or weight of a retained support. -/
def restrictedMixedCoefficient (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (available : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' F : Finset (Finset Square),
    if IsPlanarMixedSummand φ β hR P F ∧ (∀ D ∈ F, D ∈ available)
    then ∏ D ∈ F, hmsosDefectActivity φ β D else 0

/-- Eq. (3.9) [`eq:mixed-coefficient`]. This is the sum over
nonempty compatible defect families with connected enlarged-pattern
overlap graph and enlarged-pattern union exactly equal to `P`. -/
def mixedCoefficient (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' F : Finset (Finset Square),
    if IsPlanarMixedSummand φ β hR P F
    then ∏ D ∈ F, hmsosDefectActivity φ β D else 0

theorem restrictedMixedCoefficient_univ (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    restrictedMixedCoefficient φ β hR Set.univ P = mixedCoefficient φ β hR P := by
  simp [restrictedMixedCoefficient, mixedCoefficient]

/-- Removing available defects only removes nonnegative summands. -/
theorem restrictedMixedCoefficient_mono (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) {A B : Set (Finset Square)} (hAB : A ⊆ B)
    (P : Finset (HexVertex × HexVertex)) :
    restrictedMixedCoefficient φ β hR A P ≤ restrictedMixedCoefficient φ β hR B P := by
  apply ENNReal.tsum_le_tsum
  intro F
  split_ifs with hA hB
  · exact le_rfl
  · exact False.elim (hB ⟨hA.1, fun D hD => hAB (hA.2 D hD)⟩)
  · exact bot_le
  · exact le_rfl

/-- All mixed coefficients are nonnegative (Lemma 3.11 [`lem:mixed-locality`]). -/
theorem mixedCoefficient_nonneg (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    0 ≤ mixedCoefficient φ β hR P := bot_le

end
end TiltedIsing.Impl.Lozenge

/-!
## `eq:mixed-coefficient`

```lean
def mixedCoefficient (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' F : Finset (Finset Square),
    if IsPlanarMixedSummand φ β hR P F
    then ∏ D ∈ F, hmsosDefectActivity φ β D else 0
```

* Inverse temperature and reference: `β` and `φ`, with the history-scale radius regime `hR`.
* For every finite connected pattern P in the reference tiling: `P : Finset (HexVertex × HexVertex)`; the formula is also defined for every other finite P by the same sum, without adding hypotheses or special branches.
* Sum over nonempty families: `F : Finset (Finset Square)` and `F.Nonempty` in `IsPlanarMixedSummand`.
* Defect supports: `∀ D ∈ F, IsPlanarDefectSupport D` requires nonempty square-star-connected supports.
* Compatible: the pairwise negation of the `footprintIncompatible` predicate in `IsPlanarMixedSummand`.
* Connected enlarged-pattern overlap graph: the induced graph on F is `Connected`.
* Exact union P: `F.biUnion (enlargedPattern φ β hR) = P`.
* Product of zβ,φ(D): `∏ D ∈ F, hmsosDefectActivity φ β D`, where the activity sums the HMSOS-restricted one-step preimage counts weighted by `exp (-β * E)`.
* No additional constants or convergence premise: the sum is in ENNReal; infinity is preserved.
-/

/-!
Verification: `#print axioms TiltedIsing.Impl.Lozenge.mixedCoefficient`
returned `[propext, Classical.choice, Quot.sound]`.
-/
