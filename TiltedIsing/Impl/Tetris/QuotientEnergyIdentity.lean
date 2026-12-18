-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientInjectivity
import TiltedIsing.Frozen.Defs.IsingEnergy
import TiltedIsing.Impl.Tetris.Witness

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

local instance quotientEnergySitesFinite (Q : FiniteTransverseQuotient) :
    Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q

noncomputable local instance quotientEnergySitesFintype (Q : FiniteTransverseQuotient) :
    Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _

noncomputable local instance quotientEnergyEdgesFintype (Q : FiniteTransverseQuotient) :
    Fintype (QuotientEdgeOrbit Q) := inferInstance

/-- The bond energy in a fundamental cell of a finite transverse quotient: dots count the
positive vertical bonds, and the two arrow counts on each direction-labelled transverse edge
count its positive horizontal bonds. The edge direction remains part of the representative, so
loops and parallel edge orbits retain their multiplicity. This is the quotient-cell form of the
frozen `TiltedIsing.isingEnergy` bond count (the paper, eq. (2.4) [`eq:exact-excess`],
§2.2 [`sec:enumeration`], and Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientIsingEnergy (Q : FiniteTransverseQuotient) (σ : Cube → Bool) : ℕ :=
  (∑ v : TransverseQuotientSites Q,
    dots σ (quotientSiteRepresentative Q v)) +
  ∑ e : QuotientEdgeOrbit Q,
    (arrows σ (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
      arrows σ (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1)

private theorem quotientEnergy_arrMin_sosSpin (h : Square → ℤ) (x y : Square) :
    arrMin (sosSpin h) (x, y) = 0 := by
  by_cases hxy : h x ≤ h y
  · have hempty : arrowLevels (sosSpin h) y x = ∅ := by
      ext z
      simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hy, hx⟩
        have hy' : ¬ z < h y := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hy
        have hx' : z < h x := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hx
        omega
      · intro hfalse
        contradiction
    simp [arrMin, arrows, hempty]
  · have hyx : h y ≤ h x := le_of_lt (lt_of_not_ge hxy)
    have hempty : arrowLevels (sosSpin h) x y = ∅ := by
      ext z
      simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, hy⟩
        have hx' : ¬ z < h x := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hx
        have hy' : z < h y := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hy
        omega
      · intro hfalse
        contradiction
    simp [arrMin, arrows, hempty]

private theorem quotientEnergy_column_eq_reference
    {Q : FiniteTransverseQuotient} {h : QuotientPeriodicHeight Q}
    {σ : Cube → Bool} {D : Set (TransverseQuotientSites Q)}
    (hσ : IsQuotientModification Q σ h D) {x : Square}
    (hx : QuotientAddGroup.mk x ∉ D) : column σ x = column (sosSpin h.1) x := by
  have hnot : x ∉ PlaneDiffSupport σ h.1 := by
    rw [hσ.2.2.2]
    simpa [quotientSupportLift] using hx
  funext z
  change σ (x.1, x.2, z) = sosSpin h.1 (x.1, x.2, z)
  exact eq_sosSpin_of_not_mem_diffSupport
    (c := (x.1, x.2, z)) (by simpa [squareOfCube] using hnot)

private theorem quotientEnergy_sqAdj (Q : FiniteTransverseQuotient)
    (e : QuotientEdgeOrbit Q) :
    SqAdj (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 := by
  rcases e with ⟨v, j⟩
  fin_cases j <;>
    simp [quotientEdgeLift, quotientDirectionVector, SqAdj]

private theorem quotientEnergy_edgeBalance
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q))
    (hσ : IsQuotientModification Q σ h D) (e : QuotientEdgeOrbit Q) :
    arrows σ (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
        arrows σ (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1 =
      (arrows (sosSpin h.1) (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
        arrows (sosSpin h.1) (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1) +
      2 * (if quotientEdgeTouchesSupport D e then
        arrMin σ (quotientEdgeLift Q e) else 0) := by
  let x := (quotientEdgeLift Q e).1
  let y := (quotientEdgeLift Q e).2
  change arrows σ x y + arrows σ y x =
    (arrows (sosSpin h.1) x y + arrows (sosSpin h.1) y x) +
      2 * (if quotientEdgeTouchesSupport D e then arrMin σ (x, y) else 0)
  have hpre : IsAdmissiblePreimage σ h.1 :=
    ⟨quotientModification_admissible hσ, hσ.2.2.1⟩
  have hbase : IsAdmissiblePreimage (sosSpin h.1) h.1 :=
    isAdmissiblePreimage_sosSpin h.1
  have hbal := arrows_add_arrows σ h.1 hpre x y
    (quotientEnergy_sqAdj Q e)
  have hbasebal := arrows_add_arrows (sosSpin h.1) h.1 hbase x y
    (quotientEnergy_sqAdj Q e)
  have hbaseMin := quotientEnergy_arrMin_sosSpin h.1 x y
  have hbalNat : arrows σ x y + arrows σ y x =
      (h.1 y - h.1 x).natAbs + 2 * arrMin σ (x, y) := by
    rw [← Int.natCast_natAbs] at hbal
    exact_mod_cast hbal
  have hbasebalNat : arrows (sosSpin h.1) x y + arrows (sosSpin h.1) y x =
      (h.1 y - h.1 x).natAbs + 2 * arrMin (sosSpin h.1) (x, y) := by
    rw [← Int.natCast_natAbs] at hbasebal
    exact_mod_cast hbasebal
  by_cases ht : quotientEdgeTouchesSupport D e
  · rw [hbalNat, hbasebalNat, hbaseMin]
    simp [ht]
  · have hx : QuotientAddGroup.mk x ∉ D := by
      have htail : QuotientAddGroup.mk x = e.1 := by
        simpa [x, quotientEdgeTail] using (quotientEdgeLift_endpoints Q e).1
      intro hx
      have hx' : e.1 ∉ D := by
        intro he
        exact ht (Or.inl he)
      exact hx' (htail ▸ hx)
    have hy : QuotientAddGroup.mk y ∉ D := by
      have hhead : QuotientAddGroup.mk y = quotientEdgeHead e := by
        simpa [y] using (quotientEdgeLift_endpoints Q e).2
      intro hy
      have hy' : quotientEdgeHead e ∉ D := by
        intro he
        exact ht (Or.inr he)
      exact hy' (hhead ▸ hy)
    have hcolx := quotientEnergy_column_eq_reference (x := x) hσ hx
    have hcoly := quotientEnergy_column_eq_reference (x := y) hσ hy
    have harxy : arrows σ x y = arrows (sosSpin h.1) x y := by
      unfold arrows arrowLevels
      congr 1
      ext z
      rw [hcolx, hcoly]
    have haryx : arrows σ y x = arrows (sosSpin h.1) y x := by
      unfold arrows arrowLevels
      congr 1
      ext z
      rw [hcoly, hcolx]
    simp [ht, harxy, haryx]

private theorem quotientEnergy_dotSplit
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q))
    (hσ : IsQuotientModification Q σ h D) :
    (∑ v : TransverseQuotientSites Q, dots σ (quotientSiteRepresentative Q v)) =
      (∑ v : TransverseQuotientSites Q,
        dots (sosSpin h.1) (quotientSiteRepresentative Q v)) +
      ∑ v : TransverseQuotientSites Q,
        if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0 := by
  classical
  have hdot (v : TransverseQuotientSites Q) :
      dots σ (quotientSiteRepresentative Q v) =
        dots (sosSpin h.1) (quotientSiteRepresentative Q v) +
          (if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0) := by
    let x := quotientSiteRepresentative Q v
    by_cases hv : v ∈ D
    · have hpos : 1 ≤ dots σ x := by
        have hdotset : (dotLevels σ x).Nonempty := by
          obtain ⟨z, hz⟩ := exists_dotLevel_of_hasEnds σ x (hσ.2.1.1 x)
          exact ⟨z, hz⟩
        exact Nat.succ_le_of_lt ((Set.ncard_pos (dotLevels_finite (hσ.2.1.1 x))).2 hdotset)
      rw [dots_sosSpin]
      simp only [if_pos hv]
      calc
        dots σ x = (dots σ x - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        _ = 1 + (dots σ x - 1) := Nat.add_comm _ _
    · have hx : QuotientAddGroup.mk x ∉ D := by
        intro hx
        apply hv
        rw [← quotientSiteRepresentative_spec Q v]
        exact hx
      have hcol := quotientEnergy_column_eq_reference (x := x) hσ hx
      have hsame : dots σ x = dots (sosSpin h.1) x := by
        unfold dots dotLevels
        rw [hcol]
      simpa [x, hv] using hsame
  calc
    _ = ∑ v : TransverseQuotientSites Q,
          (dots (sosSpin h.1) (quotientSiteRepresentative Q v) +
            (if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hdot v
    _ = _ := Finset.sum_add_distrib

/-- Generic finite-cell energy identity. The definition `quotientIsingEnergy` counts
all three positive bond directions, once for every vertex orbit and every direction label;
thus loops, parallel horizontal orbits, and period-offset seams are included. Its difference
from the reference graph energy is exactly the vertex-and-edge-orbit excess
`quotientPreimageExcessOn` (the paper, eq. (2.4) [`eq:exact-excess`], §2.2 [`sec:enumeration`], and
Lemma 2.15 [`lem:quotient-one-step`]).

The rectangular instance is the frozen `TiltedIsing.isingEnergy` after reindexing the square
fundamental cell. The generic carrier has no single rectangular parameter `n`, so the theorem
uses the same frozen bond count expressed on the quotient's own fundamental-cell representatives.

```lean
theorem quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
 (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (σ : Cube → Bool) (D: Set (TransverseQuotientSites Q))
 (hσ : IsQuotientModification Q σ h D):
 quotientPreimageExcessOn Q σ D =
 quotientIsingEnergy Q σ - quotientIsingEnergy Q (sosSpin h.1)
```
* `Q` is any finite-index transverse period lattice with its offset homomorphism.
* `h` is a reference height equivariant under those offsets.
* `σ` is a quotient-periodic plane no-bubble modification with the same column charges and
 exact support `D`.
* The conclusion identifies its excess, summed over quotient vertices and direction-labelled
 edge orbits, with the finite-cell Ising energy difference.
-/
theorem quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q))
    (hσ : IsQuotientModification Q σ h D) :
    quotientPreimageExcessOn Q σ D =
      quotientIsingEnergy Q σ - quotientIsingEnergy Q (sosSpin h.1) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  have hdot := quotientEnergy_dotSplit Q h σ D hσ
  have hedge (e : QuotientEdgeOrbit Q) := quotientEnergy_edgeBalance Q h σ D hσ e
  have hedgeSum :
      (∑ e : QuotientEdgeOrbit Q,
        (arrows σ (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
          arrows σ (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1)) =
        (∑ e : QuotientEdgeOrbit Q,
          (arrows (sosSpin h.1) (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
            arrows (sosSpin h.1) (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1)) +
          2 * (∑ e : QuotientEdgeOrbit Q,
            if quotientEdgeTouchesSupport D e then arrMin σ (quotientEdgeLift Q e) else 0) := by
    calc
      _ = ∑ e : QuotientEdgeOrbit Q,
            ((arrows (sosSpin h.1) (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
                arrows (sosSpin h.1) (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1) +
              2 * (if quotientEdgeTouchesSupport D e then
                arrMin σ (quotientEdgeLift Q e) else 0)) := by
              apply Finset.sum_congr rfl
              intro e he
              exact hedge e
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit : quotientIsingEnergy Q σ =
      quotientIsingEnergy Q (sosSpin h.1) + quotientPreimageExcessOn Q σ D := by
    unfold quotientIsingEnergy quotientPreimageExcessOn
    rw [hdot, hedgeSum]
    ac_rfl
  omega

end TiltedIsing.Impl.Tetris

end
