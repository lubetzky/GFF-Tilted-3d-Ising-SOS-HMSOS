-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness

/-! # Finite unions of fat torus regions

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] unites constituent ball cores and charges their exceptional
regions and thin tiles to the merged mass. This geometric union argument
needs no agreement between ambient tilings: the regions are intrinsic.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory
noncomputable section
open scoped Classical

/-- Finite subadditivity for the existing flat-torus area, including
nonmeasurable sets and wrapping regions. -/
theorem flatTorusArea_finite_iUnion_le {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ (⋃ j, A j) ≤ ∑ j, flatTorusArea n Θ₁ Θ₂ (A j) := by
  simpa only [flatTorusArea_eq_domain_measure, orthonormalTorusLift_eq_preimage,
    Set.preimage_iUnion, Set.inter_iUnion] using
    measure_iUnion_fintype_le (μ := diagonalAreaFactor • (volume : Measure GeometryPlane))
      (fun j => orthonormalPeriodDomain n Θ₁ Θ₂ ∩ orthonormalTorusLift n Θ₁ Θ₂ (A j))

/-- Finite unions of same-radius ball cores are ball cores of that radius. -/
theorem flatTorusBallUnion_iUnion {ι : Type*}
    (n Θ₁ Θ₂ : ℕ+) (S : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂ (⋃ j, S j) R =
      ⋃ j, flatTorusBallUnion n Θ₁ Θ₂ (S j) R := by
  ext x
  simp only [flatTorusBallUnion, Set.mem_iUnion, Set.mem_iUnion₂]
  aesop

/-- Combining fat constituent regions and a small exceptional region.
The area-sum hypothesis is a bookkeeping ingredient, subsequently supplied
by disjoint constituent supports and the witness bound |W| ≤ |U|.
This is a helper for the proof of Lemma 4.12 [`lem:marked-union-envelopes`], not a source-node substitute. -/
theorem isFatTorus_finite_union_of_areaSum {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (G U : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (ε r ε' : {x : ℝ // 0 < x}) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hA : ∀ j, IsFatTorus n Θ₁ Θ₂ (A j) ε r)
    (hU : U = (⋃ j, A j) ∪ G)
    (hs : (∑ j, flatTorusArea n Θ₁ Θ₂ (A j)) ≤
      ENNReal.ofReal a * flatTorusArea n Θ₁ Θ₂ U)
    (hG : flatTorusArea n Θ₁ Θ₂ G ≤ ENNReal.ofReal d * flatTorusArea n Θ₁ Θ₂ U)
    (he : ε.val * a + d ≤ ε'.val) : IsFatTorus n Θ₁ Θ₂ U ε' r := by
  choose F E hdecomp hF hE using hA
  choose S hS using hF
  refine ⟨⋃ j, F j, (⋃ j, E j) ∪ G, ?_, ?_, ?_⟩
  · rw [hU]
    simp_rw [hdecomp]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    aesop
  · exact ⟨⋃ j, S j, by rw [flatTorusBallUnion_iUnion]; simp_rw [hS]⟩
  · calc
      flatTorusArea n Θ₁ Θ₂ ((⋃ j, E j) ∪ G) ≤
          (∑ j, flatTorusArea n Θ₁ Θ₂ (E j)) + flatTorusArea n Θ₁ Θ₂ G :=
        (flatTorusArea_union_le n Θ₁ Θ₂ _ _).trans
          (add_le_add (flatTorusArea_finite_iUnion_le n Θ₁ Θ₂ E) le_rfl)
      _ ≤ (∑ j, ENNReal.ofReal ε.val * flatTorusArea n Θ₁ Θ₂ (A j)) +
          ENNReal.ofReal d * flatTorusArea n Θ₁ Θ₂ U :=
        add_le_add (Finset.sum_le_sum fun j _ => hE j) hG
      _ = ENNReal.ofReal ε.val * (∑ j, flatTorusArea n Θ₁ Θ₂ (A j)) +
          ENNReal.ofReal d * flatTorusArea n Θ₁ Θ₂ U := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ε.val * (ENNReal.ofReal a * flatTorusArea n Θ₁ Θ₂ U) +
          ENNReal.ofReal d * flatTorusArea n Θ₁ Θ₂ U := by gcongr
      _ = ENNReal.ofReal (ε.val * a + d) * flatTorusArea n Θ₁ Θ₂ U := by
        rw [ENNReal.ofReal_add (mul_nonneg ε.property.le ha) hd,
          ENNReal.ofReal_mul ε.property.le, add_mul, mul_assoc]
      _ ≤ ENNReal.ofReal ε'.val * flatTorusArea n Θ₁ Θ₂ U :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl

/-- Summing the existing tile-area comparison charges a family of
constituents to their total tile mass, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem periodicCoveredRegion_family_areaSum {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hP : ∀ j, (P j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (a : ℝ) (ha : 0 ≤ a) (hs : (∑ j, ((P j).card : ℝ)) ≤ a * U.card) :
    (∑ j, flatTorusArea n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))) ≤
      ENNReal.ofReal (32 * a) * flatTorusArea n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ U)) := by
  have hcount : (∑ j, ((P j).card : ENNReal)) ≤ ENNReal.ofReal a * U.card := by
    have hc := ENNReal.ofReal_le_ofReal hs
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun j _ => Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul ha] using hc
  have hupper (j : ι) : flatTorusArea n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j))) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (P j).card) := by
    have hh := flatTorusArea_periodicCoveredSupportRegion_le n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (P j))
    rwa [periodicPatternSupport_card n Θ₁ Θ₂ φ hφ M hM (P j) (hP j),
      Nat.cast_mul, Nat.cast_ofNat] at hh
  have hlower := card_le_flatTorusArea_periodicCoveredSupportRegion n Θ₁ Θ₂ φ hφ M hM U hU
  have h32 : ENNReal.ofReal (32 : ℝ) * ENNReal.ofReal (1 / 16) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  calc
    _ ≤ ∑ j, ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (P j).card) :=
      Finset.sum_le_sum fun j _ => hupper j
    _ = ENNReal.ofReal (1 / Real.sqrt 3) * (2 * ∑ j, ((P j).card : ENNReal)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (ENNReal.ofReal a * U.card)) := by gcongr
    _ = ENNReal.ofReal (32 * a) *
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * U.card) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
      calc
        _ = ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal a * U.card * 2 := by ring
        _ = _ := by rw [← h32]; ring
    _ ≤ _ := mul_le_mul' le_rfl hlower

end
end TiltedIsing.Impl.Lozenge
end
