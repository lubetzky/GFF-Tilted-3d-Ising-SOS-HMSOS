-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetMeasure

/-!
# Boundary-layer budgets for periodic net cells

The two-sided layer used in the support encoding at
§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]. The area is the
quotient area, including for unions which wrap around the torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- Quotient area is the value of a fixed measure on the part of a lift in
one fundamental domain. This identity applies to arbitrary sets. -/
theorem flatTorusArea_eq_domain_measure (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ W =
      (diagonalAreaFactor • (volume : Measure GeometryPlane))
        (orthonormalPeriodDomain n Θ₁ Θ₂ ∩ orthonormalTorusLift n Θ₁ Θ₂ W) := by
  rw [flatTorusArea_eq_orthonormalDomain]
  rfl

/-- Subadditivity of the actual quotient area, with no measurability
restriction on the two regions (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem flatTorusArea_union_le (n Θ₁ Θ₂ : ℕ+)
    (A B : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ (A ∪ B) ≤
      flatTorusArea n Θ₁ Θ₂ A + flatTorusArea n Θ₁ Θ₂ B := by
  simp only [flatTorusArea_eq_domain_measure, orthonormalTorusLift_eq_preimage,
    Set.preimage_union, Set.inter_union_distrib_left]
  exact measure_union_le _ _

/-- Subtracting a measurable finite-area subregion from a quotient-area
bound, as required for the shell in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem flatTorusArea_sdiff_le_of_le_add (n Θ₁ Θ₂ : ℕ+)
    (A B : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hB : MeasurableSet (orthonormalTorusLift n Θ₁ Θ₂ B)) (hsub : B ⊆ A)
    (hfin : flatTorusArea n Θ₁ Θ₂ B ≠ ⊤) (c : ENNReal)
    (h : flatTorusArea n Θ₁ Θ₂ A ≤ flatTorusArea n Θ₁ Θ₂ B + c) :
    flatTorusArea n Θ₁ Θ₂ (A \ B) ≤ c := by
  let μ : Measure GeometryPlane := diagonalAreaFactor • volume
  let F := orthonormalPeriodDomain n Θ₁ Θ₂
  have he (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
      flatTorusArea n Θ₁ Θ₂ W = μ (F ∩ orthonormalTorusLift n Θ₁ Θ₂ W) :=
    flatTorusArea_eq_domain_measure n Θ₁ Θ₂ W
  have hBA : F ∩ orthonormalTorusLift n Θ₁ Θ₂ B ⊆
      F ∩ orthonormalTorusLift n Θ₁ Θ₂ A := by
    simp only [orthonormalTorusLift_eq_preimage]
    exact Set.inter_subset_inter_right _ (Set.preimage_mono hsub)
  have hdiff : F ∩ orthonormalTorusLift n Θ₁ Θ₂ (A \ B) =
      (F ∩ orthonormalTorusLift n Θ₁ Θ₂ A) \ (F ∩ orthonormalTorusLift n Θ₁ Θ₂ B) := by
    simp only [orthonormalTorusLift_eq_preimage]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage]
    tauto
  rw [he, hdiff]
  apply (measure_sdiff_le_iff_le_add
    ((measurableSet_orthonormalPeriodDomain n Θ₁ Θ₂).inter hB).nullMeasurableSet hBA
      (by rwa [← he])).mpr
  rwa [he A, he B] at h

/-- Unconditional outer estimate for a finite flat ball union. The
small-radius hypotheses of the source are not needed by the proof. -/
theorem flatTorusBallUnion_outer_boundary (n Θ₁ Θ₂ : ℕ+)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t) ≤
      ENNReal.ofReal ((1 + t / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  have he : flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R =
      orthonormalTorusRegion n Θ₁ Θ₂
        (ballUnion (s.image flatCenterRepresentative : Set GeometryPlane) R) := by
    rw [← flatCenterRepresentatives_image s, flatTorusBallUnion_eq_orthonormalRegion]
  dsimp only
  rw [he]
  exact flatTorus_outer_boundary_of_representatives n Θ₁ Θ₂ _
    (flatCenterRepresentatives_injOn s) hR ht

/-- The outer shell itself has area `O(t/R)` rather than the area of the
whole thickening (the proof of Lemma 3.9 [`lem:periodic-unions`]). Empty center sets are allowed. -/
theorem flatTorusBallUnion_outer_shell (n Θ₁ Θ₂ : ℕ+)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t \ A) ≤
      ENNReal.ofReal (2 * t / R + (t / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  change flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t \ A) ≤
    ENNReal.ofReal (2 * t / R + (t / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A
  by_cases ht0 : t = 0
  · simp [ht0, flatTorusThickening, thickening, orthonormalTorusRegion_eq_image,
      flatTorusArea, diagonalArea]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases htop : flatTorusArea n Θ₁ Θ₂ A = ⊤
  · simp [htop, ENNReal.mul_top (by positivity :
      ENNReal.ofReal (2 * t / R + (t / R) ^ 2) ≠ 0)]
  have hmeas : MeasurableSet (orthonormalTorusLift n Θ₁ Θ₂ A) := by
    rw [orthonormalTorusLift_eq_preimage]
    have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_flatTorusBall n Θ₁ Θ₂ _ R
    exact (hA.preimage (continuous_quotient_mk'.comp
      diagonalEuclideanEquiv.symm.continuous)).measurableSet
  have hsub : A ⊆ flatTorusThickening n Θ₁ Θ₂ A t := by
    intro x hx
    exact (mem_flatTorusThickening_iff n Θ₁ Θ₂ A t x).mpr
      ⟨x, hx, by simpa [flatTorusDist] using htpos⟩
  apply flatTorusArea_sdiff_le_of_le_add n Θ₁ Θ₂ _ A hmeas hsub htop
  have hcoef : ENNReal.ofReal ((1 + t / R) ^ 2) =
      1 + ENNReal.ofReal (2 * t / R + (t / R) ^ 2) := by
    rw [show (1 + t / R) ^ 2 = 1 + (2 * t / R + (t / R) ^ 2) by ring,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
  simpa only [hcoef, add_mul, one_mul] using
    flatTorusBallUnion_outer_boundary n Θ₁ Θ₂ s hR ht

/-- Two-sided torus layer, with the precise linear cost needed for the
mixed-cell packing in the proof of Lemma 3.9 [`lem:periodic-unions`]. No contractibility is assumed. -/
theorem flatTorusBallUnion_twoSided_boundary (n Θ₁ Θ₂ : ℕ+)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R / 2) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    flatTorusArea n Θ₁ Θ₂
        (flatTorusThickening n Θ₁ Θ₂ A t \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
      ENNReal.ofReal (5 * t / R) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  have he : A = orthonormalTorusRegion n Θ₁ Θ₂
      (ballUnion (s.image flatCenterRepresentative : Set GeometryPlane) R) := by
    dsimp [A]
    rw [← flatCenterRepresentatives_image s, flatTorusBallUnion_eq_orthonormalRegion]
  have hi : flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
      ENNReal.ofReal (2 * t / R) * flatTorusArea n Θ₁ Θ₂ A := by
    rw [he]
    exact flatTorus_inner_boundary_of_representatives n Θ₁ Θ₂ _
      (flatCenterRepresentatives_injOn s) hR ht (by linarith)
  have hsub : flatTorusThickening n Θ₁ Θ₂ A t \ flatTorusInnerCore n Θ₁ Θ₂ A t ⊆
      (flatTorusThickening n Θ₁ Θ₂ A t \ A) ∪ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have hq : 0 ≤ t / R := div_nonneg ht hR.le
  have hq1 : t / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
  calc
    _ ≤ flatTorusArea n Θ₁ Θ₂
        ((flatTorusThickening n Θ₁ Θ₂ A t \ A) ∪
          (A \ flatTorusInnerCore n Θ₁ Θ₂ A t)) := flatTorusArea_mono n Θ₁ Θ₂ hsub
    _ ≤ flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t \ A) +
        flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) :=
      flatTorusArea_union_le n Θ₁ Θ₂ _ _
    _ ≤ ENNReal.ofReal (2 * t / R + (t / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A +
        ENNReal.ofReal (2 * t / R) * flatTorusArea n Θ₁ Θ₂ A :=
      add_le_add (flatTorusBallUnion_outer_shell n Θ₁ Θ₂ s hR ht) hi
    _ = ENNReal.ofReal (4 * t / R + (t / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      have heq : 4 * t / R + (t / R) ^ 2 = 4 * (t / R) + (t / R) ^ 2 := by ring
      have heq' : 5 * t / R = 5 * (t / R) := by ring
      rw [heq, heq']
      nlinarith

/-- The occupied-cell budget for an actual ball union, in quotient area.
This is the continuous geometric part of the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem FlatTorusNet.occupiedCells_ballUnion_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ} (hR : 0 < R) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    (N.occupiedCells A).card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      ENNReal.ofReal ((1 + 2 * l / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A :=
  (N.occupiedCells_area_bound hl hsys _).trans
    (flatTorusBallUnion_outer_boundary n Θ₁ Θ₂ s hR (by positivity))

/-- A point of the inner core cannot be within open distance `t` of the
complement. The proof works directly with covering-plane representatives,
so it also covers empty and full quotient regions. -/
theorem flatTorusInnerCore_disjoint_thickening_compl (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (t : ℝ) :
    Disjoint (flatTorusInnerCore n Θ₁ Θ₂ A t)
      (flatTorusThickening n Θ₁ Θ₂ Aᶜ t) := by
  apply Set.disjoint_left.mpr
  intro z hzcore hznear
  rw [flatTorusInnerCore, orthonormalTorusRegion_eq_image] at hzcore
  obtain ⟨u, hu, rfl⟩ := hzcore
  obtain ⟨y, hy, huy⟩ :=
    (mem_flatTorusThickening_iff n Θ₁ Θ₂ Aᶜ t _).mp hznear
  have hyball : y ∈ flatTorusBall n Θ₁ Θ₂ (orthonormalTorusProjection n Θ₁ Θ₂ u) t := by
    rw [flatTorusBall_eq_dist]
    change flatTorusDist n Θ₁ Θ₂ y (orthonormalTorusProjection n Θ₁ Θ₂ u) < t
    simpa only [flatTorusDist, dist_comm] using huy
  rw [flatTorusBall_eq_orthonormalRegion, orthonormalTorusRegion_eq_image] at hyball
  obtain ⟨v, hv, hproj⟩ := hyball
  have hvc : v ∈ (orthonormalTorusLift n Θ₁ Θ₂ A)ᶜ := by
    rw [orthonormalTorusLift_eq_preimage]
    change orthonormalTorusProjection n Θ₁ Θ₂ v ∉ A
    rwa [hproj]
  have hlow := hu.2.trans (infEDist_le_edist_of_mem hvc)
  change dist v u < t at hv
  have hhigh : edist u v < ENNReal.ofReal t :=
    edist_lt_ofReal.mpr (by simpa only [dist_comm] using hv)
  exact (not_lt_of_ge hlow) hhigh

/-- Half-scale packing for an arbitrary recorded subset of net centers.
The containing region can be a two-sided boundary layer (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.halfBalls_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (S : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (hS : S ⊆ N.centers)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hsub : (⋃ c ∈ S, flatTorusBall n Θ₁ Θ₂ c (l / 2)) ⊆ W) :
    S.card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      flatTorusArea n Θ₁ Θ₂ W := by
  classical
  letI : MeasurableSpace (FlatDiagonalTorus n Θ₁ Θ₂) := borel _
  letI : BorelSpace (FlatDiagonalTorus n Θ₁ Θ₂) := ⟨rfl⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (FlatDiagonalTorus n Θ₁ Θ₂))
      (fun c => flatTorusBall n Θ₁ Θ₂ c (l / 2)) := by
    intro c hc d hd hcd
    exact N.halfBalls_disjoint (hS hc) (hS hd) hcd
  have hm : ∀ c ∈ S, MeasurableSet ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      flatTorusBall n Θ₁ Θ₂ c (l / 2)) := by
    intro c _
    exact (isOpen_flatTorusBall n Θ₁ Θ₂ c (l / 2)).measurableSet.preimage
      (continuous_quotient_mk' : Continuous (flatTorusProjection n Θ₁ Θ₂)).measurable
  have hball (c : FlatDiagonalTorus n Θ₁ Θ₂) :
      flatTorusArea n Θ₁ Θ₂ (flatTorusBall n Θ₁ Θ₂ c (l / 2)) =
        ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) := by
    rw [flatTorusArea_ball n Θ₁ Θ₂ c (by positivity) (by linarith)]
    have heq : periodicNetAreaConstant * l ^ 2 =
        diagonalAreaFactor.toReal * ((l / 2) ^ 2 * Real.pi) := by
      unfold periodicNetAreaConstant
      ring
    rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal diagonalAreaFactor_ne_top]
  have h := flatTorusArea_mono n Θ₁ Θ₂ hsub
  rw [flatTorusArea_biUnion_finset n Θ₁ Θ₂ S _ hdisj hm] at h
  simpa only [hball, Finset.sum_const, nsmul_eq_mul] using h

/-- Cells meeting both a region and its complement. Boundary contacts are
retained, as in the closed-cell animal encoding (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.crossingCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact N.occupiedCells A ∩ N.occupiedCells Aᶜ

/-- Half-balls of crossing cells lie in the two-sided `2l` layer. This
proves the geometric charging step rather than assuming a layer budget. -/
theorem FlatTorusNet.crossing_halfBalls_subset {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (⋃ c ∈ N.crossingCells A, flatTorusBall n Θ₁ Θ₂ c (l / 2)) ⊆
      flatTorusThickening n Θ₁ Θ₂ A (2 * l) \
        flatTorusInnerCore n Θ₁ Θ₂ A (2 * l) := by
  classical
  intro z hz
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
  have hcA := (Finset.mem_inter.mp hc).1
  have hcC := (Finset.mem_inter.mp hc).2
  have hza := N.occupied_halfBalls_subset hl A (Set.mem_iUnion₂.mpr ⟨c, hcA, hzc⟩)
  have hzc' := N.occupied_halfBalls_subset hl Aᶜ (Set.mem_iUnion₂.mpr ⟨c, hcC, hzc⟩)
  exact ⟨hza, fun hzcore => Set.disjoint_left.mp
    (flatTorusInnerCore_disjoint_thickening_compl n Θ₁ Θ₂ A (2 * l)) hzcore hzc'⟩

/-- Mixed geometric cells of a ball union have the source's linear
boundary cost, uniformly in the torus (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.crossingCells_ballUnion_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ}
    (hR : 0 < R) (hlR : 4 * l ≤ R) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    (N.crossingCells A).card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      ENNReal.ofReal (10 * l / R) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  have hS : N.crossingCells A ⊆ N.centers := by
    intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).1
  have hp := N.halfBalls_area_bound hl hsys (N.crossingCells A) hS _
    (N.crossing_halfBalls_subset hl A)
  have hb := flatTorusBallUnion_twoSided_boundary n Θ₁ Θ₂ s hR
    (by positivity : 0 ≤ 2 * l) (by linarith : 2 * l ≤ R / 2)
  have he : 5 * (2 * l) / R = 10 * l / R := by ring
  rw [he] at hb
  exact hp.trans hb

end TiltedIsing.Impl.Lozenge
