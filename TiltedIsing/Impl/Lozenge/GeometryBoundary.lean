-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# Boundary layers of unions of balls

The planar carrier and neighborhoods for §3.1.2 [`sec:fattening`].
The outer neighborhood is the open thickening. Extended distances keep the definitions valid
for the empty union and for a union equal to the whole plane.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Metric Set

/-- An orthonormal Euclidean plane for the area estimate at eq. (3.2) [`eq:ball-union-boundary-layer`]. -/
abbrev GeometryPlane := EuclideanSpace ℝ (Fin 2)

/-- A union of open balls with an arbitrary (possibly empty) set of centers, §3.1.2 [`sec:fattening`]. -/
def ballUnion (centers : Set GeometryPlane) (R : ℝ) : Set GeometryPlane :=
  ⋃ c ∈ centers, ball c R

/-- The inner core at depth `t`, §3.1.2 [`sec:fattening`]. The distance is extended-valued. -/
def innerCore (A : Set GeometryPlane) (t : ℝ) : Set GeometryPlane :=
  {x ∈ A | ENNReal.ofReal t ≤ infEDist x Aᶜ}

/-- Closed nearest-center cells, used only for a finite family in §3.1.2 [`sec:fattening`]. -/
def nearestCell (s : Finset GeometryPlane) (c : GeometryPlane) : Set GeometryPlane :=
  {x | ∀ d ∈ s, dist x c ≤ dist x d}

private theorem measurableSet_nearestCell (s : Finset GeometryPlane) (c : GeometryPlane) :
    MeasurableSet (nearestCell s c) := by
  simpa only [nearestCell, ofPred_forall, id_eq] using (isClosed_iInter fun (d : GeometryPlane) => isClosed_iInter fun (_ : d ∈ s) => isClosed_le (continuous_id.dist (continuous_const : Continuous fun _ : GeometryPlane => c))
    (continuous_id.dist (continuous_const : Continuous fun _ : GeometryPlane => d))).measurableSet

private theorem homothety_measurableSet_image (c : GeometryPlane) {a : ℝ} (ha : a ≠ 0)
    {S : Set GeometryPlane} (hS : MeasurableSet S) :
    MeasurableSet (AffineMap.homothety c a '' S) := by
  have hinv : AffineMap.homothety c a '' S =
      AffineMap.homothety c a⁻¹ ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← AffineMap.comp_apply, ← AffineMap.homothety_mul, ha] using hy
    · intro hx
      refine ⟨AffineMap.homothety c a⁻¹ x, hx, ?_⟩
      simp [← AffineMap.comp_apply, ← AffineMap.homothety_mul, ha]
  rw [hinv]
  exact hS.preimage (AffineMap.homothety_continuous c a⁻¹).measurable

/-- Contracting a nearest-center cell strictly toward its center makes that center uniquely
nearest. This also makes images of different closed cells disjoint, without discarding ties. -/
private theorem homothety_strict_nearest {s : Finset GeometryPlane} {c d x : GeometryPlane}
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : x ∈ nearestCell s c)
    (hd : d ∈ s) (hcd : c ≠ d) :
    dist (AffineMap.homothety c a x) c < dist (AffineMap.homothety c a x) d := by
  have hnear := hx d hd
  have hidentity :
      dist (AffineMap.homothety c a x) d ^ 2 -
        dist (AffineMap.homothety c a x) c ^ 2 =
      a * (dist x d ^ 2 - dist x c ^ 2) + (1 - a) * dist c d ^ 2 := by
    simp only [dist_eq_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, abs_of_pos ha]
    rw [real_inner_comm d c]
    ring
  have hpos : 0 < (1 - a) * dist c d ^ 2 :=
    mul_pos (sub_pos.mpr ha1) (sq_pos_of_pos (dist_pos.mpr hcd))
  have hnonneg : 0 ≤ a * (dist x d ^ 2 - dist x c ^ 2) :=
    mul_nonneg ha.le (sub_nonneg.mpr (sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hnear))
  nlinarith [dist_nonneg (x := AffineMap.homothety c a x) (y := c),
    dist_nonneg (x := AffineMap.homothety c a x) (y := d)]

/-- Finite-family radius comparison obtained by contracting Voronoi pieces. -/
theorem ballUnion_finite_contraction (s : Finset GeometryPlane) {R a : ℝ}
    (_hR : 0 < R) (ha : 0 < a) (ha1 : a < 1) :
    ENNReal.ofReal (a ^ 2) * volume (ballUnion (s : Set GeometryPlane) R) ≤
      volume (ballUnion (s : Set GeometryPlane) (a * R)) := by
  classical
  let P := fun c => ball c R ∩ nearestCell s c
  let Q := fun c => AffineMap.homothety c a '' P c
  have hP : ∀ c, MeasurableSet (P c) := fun c =>
    measurableSet_ball.inter (measurableSet_nearestCell s c)
  have hQ : ∀ c, MeasurableSet (Q c) := fun c =>
    homothety_measurableSet_image c ha.ne' (hP c)
  have hcover : ballUnion (s : Set GeometryPlane) R = ⋃ c ∈ s, P c := by
    ext x
    simp only [ballUnion, mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨d, hd, hxd⟩
      obtain ⟨c, hc, hmin⟩ := s.exists_min_image (fun c => dist x c) ⟨d, hd⟩
      exact ⟨c, hc, lt_of_le_of_lt (hmin d hd) hxd, hmin⟩
    · rintro ⟨c, hc, hxc, _⟩
      exact ⟨c, hc, hxc⟩
  have hdisj : (s : Set GeometryPlane).PairwiseDisjoint Q := by
    intro c hc d hd hcd
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxc := homothety_strict_nearest ha ha1 hx.2 hd hcd
    have hyd := homothety_strict_nearest ha ha1 hy.2 hc hcd.symm
    rw [heq] at hyd
    exact (lt_asymm hxc hyd)
  have hsubset : (⋃ c ∈ s, Q c) ⊆ ballUnion (s : Set GeometryPlane) (a * R) := by
    rintro z hz
    obtain ⟨c, hc, x, hx, rfl⟩ := mem_iUnion₂.mp hz
    apply mem_iUnion₂.mpr
    refine ⟨c, hc, ?_⟩
    change dist (AffineMap.homothety c a x) c < a * R
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm,
      add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_lt_mul_of_pos_left hx.1 ha
  calc
    ENNReal.ofReal (a ^ 2) * volume (ballUnion (s : Set GeometryPlane) R)
        ≤ ENNReal.ofReal (a ^ 2) * ∑ c ∈ s, volume (P c) := by
          gcongr
          rw [hcover]
          exact measure_biUnion_finset_le s P
    _ = ∑ c ∈ s, volume (Q c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      simp [Q, Measure.addHaar_image_homothety, finrank_euclideanSpace,
        abs_of_nonneg (sq_nonneg a)]
    _ = volume (⋃ c ∈ s, Q c) := (measure_biUnion_finset hdisj (fun c _ => hQ c)).symm
    _ ≤ volume (ballUnion (s : Set GeometryPlane) (a * R)) := measure_mono hsubset

/-- Radius comparison for arbitrary unions, by a countable open subcover and increasing finite
subfamilies. No finiteness of area or nonemptiness of the centers is required. -/
theorem ballUnion_contraction (centers : Set GeometryPlane) {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1) :
    ENNReal.ofReal (a ^ 2) * volume (ballUnion centers R) ≤
      volume (ballUnion centers (a * R)) := by
  classical
  obtain ⟨T, hTc, hTcount, hTcover⟩ := TopologicalSpace.isOpen_biUnion_countable centers
    (fun c => ball c R) (fun _ _ => isOpen_ball)
  have := hTcount.to_subtype
  let F : Finset T → Finset GeometryPlane := fun s => s.image Subtype.val
  let U : Finset T → Set GeometryPlane := fun s => ballUnion (F s : Set GeometryPlane) R
  have hU : Directed (· ⊆ ·) U := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩ <;>
      apply iUnion₂_mono' <;> intro c hc
    · exact ⟨c, Finset.mem_image.mpr (by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨d, Finset.mem_union_left t hd, rfl⟩), subset_rfl⟩
    · exact ⟨c, Finset.mem_image.mpr (by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨d, Finset.mem_union_right s hd, rfl⟩), subset_rfl⟩
  have hcover : (⋃ s, U s) = ballUnion centers R := by
    change (⋃ s, U s) = ⋃ c ∈ centers, ball c R
    rw [← hTcover]
    ext x
    simp only [U, F, ballUnion, mem_iUnion, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨s, c, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d, d.property, hx⟩
    · rintro ⟨c, hc, hx⟩
      exact ⟨{⟨c, hc⟩}, c, ⟨⟨c, hc⟩, Finset.mem_singleton_self _, rfl⟩, hx⟩
  rw [← hcover, hU.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro s
  refine (ballUnion_finite_contraction (F s) hR ha ha1).trans (measure_mono ?_)
  apply iUnion₂_mono'
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨d, hTc d.property, subset_rfl⟩

private theorem isOpen_ballUnion (centers : Set GeometryPlane) (R : ℝ) :
    IsOpen (ballUnion centers R) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

private theorem measurableSet_innerCore (centers : Set GeometryPlane) (R t : ℝ) :
    MeasurableSet (innerCore (ballUnion centers R) t) := by
  exact (isOpen_ballUnion centers R).measurableSet.inter
    (isClosed_le continuous_const continuous_infEDist).measurableSet

private theorem smaller_balls_subset_innerCore (centers : Set GeometryPlane) {R t : ℝ}
    (ht : 0 ≤ t) : ballUnion centers (R - t) ⊆ innerCore (ballUnion centers R) t := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
  refine ⟨mem_iUnion₂.mpr ⟨c, hc, lt_of_lt_of_le hxc (sub_le_self R ht)⟩, ?_⟩
  apply le_infEDist.mpr
  intro y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hyc : R ≤ dist y c := by
    by_contra h
    exact hy (mem_iUnion₂.mpr ⟨c, hc, lt_of_not_ge h⟩)
  have htri := dist_triangle y x c
  rw [dist_comm y x] at htri
  change dist x c < R - t at hxc
  linarith

/-- The inner boundary-layer inequality in eq. (3.2) [`eq:ball-union-boundary-layer`], including infinite area. -/
theorem ballUnion_inner_boundary (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R) :
    volume (ballUnion centers R \ innerCore (ballUnion centers R) t) ≤
      ENNReal.ofReal (2 * t / R) * volume (ballUnion centers R) := by
  by_cases ht0 : t = 0
  · simp [ht0, innerCore]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hk : 0 < ENNReal.ofReal (2 * t / R) := by positivity
  by_cases htop : volume (ballUnion centers R) = ⊤
  · simp [htop, ENNReal.mul_top hk.ne']
  have hcore : innerCore (ballUnion centers R) t ⊆ ballUnion centers R := fun _ h => h.1
  have hcorefin : volume (innerCore (ballUnion centers R) t) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (measure_mono hcore)
  apply (measure_sdiff_le_iff_le_add
    (measurableSet_innerCore centers R t).nullMeasurableSet hcore hcorefin).mpr
  by_cases htend : t = R
  · rw [htend]
    have hk1 : (1 : ENNReal) ≤ ENNReal.ofReal (2 * R / R) := by
      rw [show 2 * R / R = 2 by field_simp]
      norm_num
    calc
      volume (ballUnion centers R) ≤ ENNReal.ofReal (2 * R / R) *
          volume (ballUnion centers R) := by simpa [mul_comm] using mul_le_mul_right hk1 (volume (ballUnion centers R))
      _ ≤ volume (innerCore (ballUnion centers R) R) +
          ENNReal.ofReal (2 * R / R) * volume (ballUnion centers R) := le_add_self
  have htlt : t < R := lt_of_le_of_ne htR htend
  have ha : 0 < 1 - t / R := by rw [sub_pos, div_lt_one hR]; exact htlt
  have ha1 : 1 - t / R < 1 := by have : 0 < t / R := div_pos htpos hR; linarith
  have hsmall := ballUnion_contraction centers hR ha ha1
  have heq : (1 - t / R) * R = R - t := by field_simp
  rw [heq] at hsmall
  have hinner : ENNReal.ofReal ((1 - t / R) ^ 2) * volume (ballUnion centers R) ≤
      volume (innerCore (ballUnion centers R) t) :=
    hsmall.trans (measure_mono (smaller_balls_subset_innerCore centers ht))
  have hcoef : (1 : ENNReal) ≤ ENNReal.ofReal ((1 - t / R) ^ 2) +
      ENNReal.ofReal (2 * t / R) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _)]
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have heq : (1 - t / R) ^ 2 + 2 * t / R = 1 + (t / R) ^ 2 := by ring
      rw [heq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · positivity
  calc
    volume (ballUnion centers R) ≤
        (ENNReal.ofReal ((1 - t / R) ^ 2) + ENNReal.ofReal (2 * t / R)) *
          volume (ballUnion centers R) := by
            simpa [mul_comm] using mul_le_mul_right hcoef (volume (ballUnion centers R))
    _ = ENNReal.ofReal ((1 - t / R) ^ 2) * volume (ballUnion centers R) +
        ENNReal.ofReal (2 * t / R) * volume (ballUnion centers R) := add_mul ..
    _ ≤ volume (innerCore (ballUnion centers R) t) +
        ENNReal.ofReal (2 * t / R) * volume (ballUnion centers R) := by gcongr

/-- The outer boundary-layer inequality in eq. (3.2) [`eq:ball-union-boundary-layer`]. We use the open thickening,
`infEDist < ofReal t`; at `t = 0` it is empty. -/
theorem ballUnion_outer_boundary (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    volume (thickening t (ballUnion centers R)) ≤
      ENNReal.ofReal ((1 + t / R) ^ 2) * volume (ballUnion centers R) := by
  by_cases ht0 : t = 0
  · simp [ht0, thickening]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hRt : 0 < R + t := by positivity
  have ha : 0 < R / (R + t) := div_pos hR hRt
  have ha1 : R / (R + t) < 1 := (div_lt_one hRt).mpr (by linarith)
  have hsmall := ballUnion_contraction centers hRt ha ha1
  rw [div_mul_cancel₀ R hRt.ne'] at hsmall
  have hc : ENNReal.ofReal ((1 + t / R) ^ 2) * ENNReal.ofReal ((R / (R + t)) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have heq : (1 + t / R) ^ 2 * (R / (R + t)) ^ 2 = 1 := by field_simp
    rw [heq, ENNReal.ofReal_one]
  have hsub : thickening t (ballUnion centers R) ⊆ ballUnion centers (R + t) := by
    simp only [ballUnion, thickening_iUnion]
    apply iUnion₂_mono
    intro c hc
    simpa only [add_comm t R] using thickening_ball c t R
  calc
    volume (thickening t (ballUnion centers R)) ≤ volume (ballUnion centers (R + t)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + t / R) ^ 2) *
        (ENNReal.ofReal ((R / (R + t)) ^ 2) * volume (ballUnion centers (R + t))) := by
          rw [← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal ((1 + t / R) ^ 2) * volume (ballUnion centers R) := by gcongr

/-- Eq. (3.2) [`eq:ball-union-boundary-layer`]. The centers are arbitrary and area is
extended-valued. The inner estimate holds for `0 ≤ t ≤ R`, the outer for every `t ≥ 0`. -/
theorem ballUnion_boundary_layer (centers : Set GeometryPlane) (R : ℝ) (hR : 0 < R) :
    (∀ t : ℝ, 0 ≤ t → t ≤ R →
      volume (ballUnion centers R \ innerCore (ballUnion centers R) t) ≤
        ENNReal.ofReal (2 * t / R) * volume (ballUnion centers R)) ∧
    (∀ t : ℝ, 0 ≤ t → volume (thickening t (ballUnion centers R)) ≤
      ENNReal.ofReal ((1 + t / R) ^ 2) * volume (ballUnion centers R)) :=
  ⟨fun _ ht htR => ballUnion_inner_boundary centers hR ht htR,
   fun _ ht => ballUnion_outer_boundary centers hR ht⟩

/-!
## Eq. (3.2) [`eq:ball-union-boundary-layer`]

```lean
theorem ballUnion_boundary_layer (centers : Set GeometryPlane) (R : ℝ) (hR : 0 < R) :
    (∀ t : ℝ, 0 ≤ t → t ≤ R →
      volume (ballUnion centers R \ innerCore (ballUnion centers R) t) ≤
        ENNReal.ofReal (2 * t / R) * volume (ballUnion centers R)) ∧
    (∀ t : ℝ, 0 ≤ t → volume (thickening t (ballUnion centers R)) ≤
      ENNReal.ofReal ((1 + t / R) ^ 2) * volume (ballUnion centers R))
```

- Arbitrary family of centers: `centers : Set GeometryPlane`, without finiteness or nonemptiness.
- Two-dimensional Euclidean area: `GeometryPlane = EuclideanSpace ℝ (Fin 2)` and `volume`.
- Positive common radius: `R` and `hR : 0 < R`.
- Union of open radius-`R` balls: `ballUnion centers R`.
- Inner distance convention: `innerCore A t = {x ∈ A | ofReal t ≤ infEDist x Aᶜ}`.
- Every `0 ≤ t ≤ R`: `∀ t`, `0 ≤ t → t ≤ R →` in the first conjunct.
- Inner boundary estimate: `volume (A \ innerCore A t) ≤ ofReal (2*t/R) * volume A`.
- Every `t ≥ 0`: `∀ t`, `0 ≤ t →` in the second conjunct.
- Outer neighborhood: open `Metric.thickening`; at zero radius it is empty.
- Outer estimate: the second conjunct has the exact factor `ofReal ((1 + t/R)^2)`.
- Infinite areas: all area values and coefficients are in `ENNReal`; no finite-area premise.
- Proof: finite closed Voronoi pieces contract to disjoint strict nearest-center pieces; area scales
  quadratically. Second countability and directed finite subunions then give arbitrary centers.
- Instruction correction: extended distances replace `infDist`, so the empty family is included.

-/

end TiltedIsing.Impl.Lozenge

end
