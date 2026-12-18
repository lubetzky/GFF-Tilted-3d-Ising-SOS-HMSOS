-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePeriodicCells
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCenteringBridge
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCellIntegral

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Centering and scaled physical cells

The affine map from a lattice cell of side `1/k` to its unit cell has Jacobian `k⁻²`.
The source centering estimate then uses the mean-zero periodic correction on these unit cells
(§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open scoped Pointwise
open TiltedIsing.Impl.Lozenge

/-- Scaling a one-dimensional lattice cell of side one to side `1/k` contributes the Jacobian
factor `k⁻¹`. This is the coordinatewise substitution used in the two-dimensional cell map. -/
theorem coordinateChange_scaledIntervalIntegral
    (n : ℤ) (k : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ) :
    k⁻¹ * ∫ x in (n : ℝ)..((n : ℝ) + 1), f (x / k) =
      ∫ x in (n : ℝ) / k..((n : ℝ) + 1) / k, f x := by
  simpa [smul_eq_mul] using
    (intervalIntegral.inv_smul_integral_comp_div (f := f) k
      (a := (n : ℝ)) (b := (n : ℝ) + 1))

/-- The two-dimensional scaled cell integral. The affine coordinate map sends the cell based at
`z` with side `1/k` to the unit cell based at `z`; the product of the coordinate Jacobians is
`k⁻²`. The iterated integrals are Fubini's form of the frozen Euclidean cell integrals. -/
theorem coordinateChange_scaledUnitCell_integral
    (z : ℤ × ℤ) (k : ℝ) (hk : k ≠ 0) (F : ℝ × ℝ → ℝ) :
    (k⁻¹) ^ 2 *
        ∫ x in (z.1 : ℝ)..((z.1 : ℝ) + 1),
          ∫ y in (z.2 : ℝ)..((z.2 : ℝ) + 1), F (x / k, y / k) =
      ∫ x in (z.1 : ℝ) / k..((z.1 : ℝ) + 1) / k,
        ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x, y) := by
  have hy (x : ℝ) :
      k⁻¹ * ∫ y in (z.2 : ℝ)..((z.2 : ℝ) + 1), F (x / k, y / k) =
        ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x / k, y) :=
    coordinateChange_scaledIntervalIntegral z.2 k hk (fun y => F (x / k, y))
  have hx :
      k⁻¹ * ∫ x in (z.1 : ℝ)..((z.1 : ℝ) + 1),
          ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x / k, y) =
        ∫ x in (z.1 : ℝ) / k..((z.1 : ℝ) + 1) / k,
          ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x, y) :=
    coordinateChange_scaledIntervalIntegral z.1 k hk
      (fun x => ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x, y))
  calc
    _ = k⁻¹ * ∫ x in (z.1 : ℝ)..((z.1 : ℝ) + 1),
          (k⁻¹ * ∫ y in (z.2 : ℝ)..((z.2 : ℝ) + 1), F (x / k, y / k)) := by
            rw [intervalIntegral.integral_const_mul]
            ring
    _ = k⁻¹ * ∫ x in (z.1 : ℝ)..((z.1 : ℝ) + 1),
          (∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x / k, y)) := by
            congr 2
            funext x
            exact hy x
    _ = _ := hx

/-- Product coordinates of the frozen Euclidean plane. This measurable equivalence preserves
Lebesgue measure because `WithLp.toLp` and the two-coordinate Pi/product equivalence both do. -/
noncomputable def coordinateChangeEuclideanProductMeasurableEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ DiagonalPoint :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.finTwoArrow)

/-- The product-coordinate map from the frozen Euclidean plane preserves volume. -/
theorem coordinateChangeEuclideanProduct_measurePreserving :
    MeasurePreserving coordinateChangeEuclideanProductMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure DiagonalPoint) := by
  change MeasurePreserving
    ((MeasurableEquiv.finTwoArrow) ∘
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
    volume volume
  exact (measurePreserving_finTwoArrow volume).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- The product-coordinate cell set corresponding to a frozen pairing cell. -/
def coordinateChangeProductScaledTestCell (k : ℕ+) (z : ℤ × ℤ) : Set DiagonalPoint :=
  {u : DiagonalPoint |
    (z.1 : ℝ) / (k : ℝ) ≤ u.1 ∧ u.1 < ((z.1 : ℝ) + 1) / (k : ℝ) ∧
    (z.2 : ℝ) / (k : ℝ) ≤ u.2 ∧ u.2 < ((z.2 : ℝ) + 1) / (k : ℝ)}

/-- The Euclidean cell in the frozen test pairing pulls back to the corresponding
product-coordinate cell. -/
theorem coordinateChangeEuclideanPhysicalTestCell_preimage
    (k : ℕ+) (z : ℤ × ℤ) :
    coordinateChangeEuclideanProductMeasurableEquiv ⁻¹'
      coordinateChangeProductScaledTestCell k z =
      {u : EuclideanSpace ℝ (Fin 2) |
        (z.1 : ℝ) / (k : ℝ) ≤ u 0 ∧ u 0 < ((z.1 : ℝ) + 1) / (k : ℝ) ∧
        (z.2 : ℝ) / (k : ℝ) ≤ u 1 ∧ u 1 < ((z.2 : ℝ) + 1) / (k : ℝ)} := by
  ext u
  simp [coordinateChangeEuclideanProductMeasurableEquiv,
    coordinateChangeProductScaledTestCell, MeasurableEquiv.coe_trans,
    MeasurableEquiv.coe_toLp, MeasurableEquiv.finTwoArrow]

/-- The frozen Euclidean test-cell integral is its product-coordinate integral. -/
theorem coordinateChangePhysicalHeightCellTestIntegral_eq_productCellIntegral
    (k : ℕ+) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℤ × ℤ) :
    coordinateChangePhysicalHeightCellTestIntegral k f z =
      ∫ u in coordinateChangeProductScaledTestCell k z,
        f ((coordinateChangeEuclideanProductMeasurableEquiv).symm u) := by
  unfold coordinateChangePhysicalHeightCellTestIntegral
  rw [← coordinateChangeEuclideanPhysicalTestCell_preimage k z]
  simpa using (coordinateChangeEuclideanProduct_measurePreserving).setIntegral_preimage_emb
    coordinateChangeEuclideanProductMeasurableEquiv.measurableEmbedding
    (fun u => f ((coordinateChangeEuclideanProductMeasurableEquiv).symm u))
    (coordinateChangeProductScaledTestCell k z)

/-- The product-coordinate side-`1/k` test cell is the scalar image of the unit lattice cell. -/
theorem coordinateChangeProductScaledTestCell_eq_smulUnitCell
    (k : ℕ+) (z : ℤ × ℤ) :
    coordinateChangeProductScaledTestCell k z =
      ((k : ℝ)⁻¹) • coordinateChangePhysicalUnitCell z := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  let r : ℝ := (k : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hrinv : r⁻¹ = (k : ℝ) := by simp [r]
  ext p
  change ((z.1 : ℝ) / (k : ℝ) ≤ p.1 ∧
      p.1 < ((z.1 : ℝ) + 1) / (k : ℝ) ∧
      (z.2 : ℝ) / (k : ℝ) ≤ p.2 ∧
      p.2 < ((z.2 : ℝ) + 1) / (k : ℝ)) ↔
    p ∈ r •
      (Set.Ico (z.1 : ℝ) ((z.1 : ℝ) + 1) ×ˢ
        Set.Ico (z.2 : ℝ) ((z.2 : ℝ) + 1))
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hr)]
  rw [hrinv]
  simp only [Set.mem_prod, Set.mem_Ico, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, ?_⟩
    · constructor
      · nlinarith [(div_le_iff₀ hk).mp h₁]
      · nlinarith [(lt_div_iff₀ hk).mp h₂]
    · constructor
      · nlinarith [(div_le_iff₀ hk).mp h₃]
      · nlinarith [(lt_div_iff₀ hk).mp h₄]
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (div_le_iff₀ hk).mpr
      nlinarith [h₁]
    · apply (lt_div_iff₀ hk).mpr
      nlinarith [h₂]
    · apply (div_le_iff₀ hk).mpr
      nlinarith [h₃]
    · apply (lt_div_iff₀ hk).mpr
      nlinarith [h₄]

/-- The frozen Euclidean test-cell integral is the unit-cell integral with the source Jacobian
`k⁻²`. This connects `testPairing`'s Euclidean cells directly to the affine change of variables.
-/
theorem coordinateChangePhysicalHeightCellTestIntegral_eq_scaledUnitCell
    (k : ℕ+) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℤ × ℤ) :
    coordinateChangePhysicalHeightCellTestIntegral k f z =
      ((k : ℝ)⁻¹) ^ 2 *
        ∫ u in coordinateChangePhysicalUnitCell z,
          f ((coordinateChangeEuclideanProductMeasurableEquiv).symm
            ((k : ℝ)⁻¹ • u)) := by
  let r : ℝ := (k : ℝ)⁻¹
  let g : DiagonalPoint → ℝ := fun u =>
    f ((coordinateChangeEuclideanProductMeasurableEquiv).symm u)
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hdim : Module.finrank ℝ DiagonalPoint = 2 := by simp [DiagonalPoint]
  have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure DiagonalPoint)) (f := g)
    (s := coordinateChangePhysicalUnitCell z) hr
  have hscale' :
      ∫ u in coordinateChangePhysicalUnitCell z, g (r • u) =
        (r ^ 2)⁻¹ * ∫ u in r • coordinateChangePhysicalUnitCell z, g u := by
    simpa [hdim, smul_eq_mul] using hscale
  have hcell : coordinateChangeProductScaledTestCell k z =
      r • coordinateChangePhysicalUnitCell z := by
    simpa [r] using coordinateChangeProductScaledTestCell_eq_smulUnitCell k z
  have hproduct := coordinateChangePhysicalHeightCellTestIntegral_eq_productCellIntegral k f z
  calc
    coordinateChangePhysicalHeightCellTestIntegral k f z =
        ∫ u in r • coordinateChangePhysicalUnitCell z, g u := by
          rw [hproduct, hcell]
    _ = r ^ 2 * ∫ u in coordinateChangePhysicalUnitCell z, g (r • u) := by
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      have hcancel :
          r ^ 2 * ∫ u in coordinateChangePhysicalUnitCell z, g (r • u) =
            ∫ u in r • coordinateChangePhysicalUnitCell z, g u := by
        calc
          _ = r ^ 2 * ((r ^ 2)⁻¹ *
              ∫ u in r • coordinateChangePhysicalUnitCell z, g u) := by rw [hscale']
          _ = _ := by field_simp [hr2]
      exact hcancel.symm
    _ = ((k : ℝ)⁻¹) ^ 2 *
        ∫ u in coordinateChangePhysicalUnitCell z,
          f ((coordinateChangeEuclideanProductMeasurableEquiv).symm
            ((k : ℝ)⁻¹ • u)) := by
      simp [r, g]

/-- A finite rectangular cover for the lattice cells meeting the scale-`k` image of a fixed
coordinate box of radius `R`. The one-cell margin accounts for cells that meet the box only at
their edge. -/
def coordinateChangeSupportCellCover (R k : ℕ) : Finset (ℤ × ℤ) :=
  let N : ℤ := (R * k + 1 : ℕ)
  Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N

/-- The support-cell cover contains every cell intersecting the rescaled fixed box. -/
theorem coordinateChange_scaledSupportCell_mem_cover
    (R k : ℕ) {z : ℤ × ℤ} {x : ℝ × ℝ}
    (hx₁ : |x.1| ≤ (R : ℝ)) (hx₂ : |x.2| ≤ (R : ℝ))
    (hcell₁ : (z.1 : ℝ) ≤ (k : ℝ) * x.1 ∧
      (k : ℝ) * x.1 < (z.1 : ℝ) + 1)
    (hcell₂ : (z.2 : ℝ) ≤ (k : ℝ) * x.2 ∧
      (k : ℝ) * x.2 < (z.2 : ℝ) + 1) :
    z ∈ coordinateChangeSupportCellCover R k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hNcast : ((R * k + 1 : ℕ) : ℝ) = (R : ℝ) * (k : ℝ) + 1 := by
    push_cast
    ring
  have hupper₁ : (z.1 : ℝ) ≤ ((R * k + 1 : ℕ) : ℝ) := by
    have hx := (abs_le.mp hx₁).2
    have hmul := mul_le_mul_of_nonneg_left hx hk
    rw [hNcast]
    linarith [hcell₁.1]
  have hlower₁ : -((R * k + 1 : ℕ) : ℝ) ≤ (z.1 : ℝ) := by
    have hx := (abs_le.mp hx₁).1
    have hmul := mul_le_mul_of_nonneg_left hx hk
    rw [hNcast]
    linarith [hcell₁.2]
  have hupper₂ : (z.2 : ℝ) ≤ ((R * k + 1 : ℕ) : ℝ) := by
    have hx := (abs_le.mp hx₂).2
    have hmul := mul_le_mul_of_nonneg_left hx hk
    rw [hNcast]
    linarith [hcell₂.1]
  have hlower₂ : -((R * k + 1 : ℕ) : ℝ) ≤ (z.2 : ℝ) := by
    have hx := (abs_le.mp hx₂).1
    have hmul := mul_le_mul_of_nonneg_left hx hk
    rw [hNcast]
    linarith [hcell₂.2]
  have hupper₁' : z.1 ≤ (R * k + 1 : ℕ) := by exact_mod_cast hupper₁
  have hlower₁' : -((R * k + 1 : ℕ) : ℤ) ≤ z.1 := by exact_mod_cast hlower₁
  have hupper₂' : z.2 ≤ (R * k + 1 : ℕ) := by exact_mod_cast hupper₂
  have hlower₂' : -((R * k + 1 : ℕ) : ℤ) ≤ z.2 := by exact_mod_cast hlower₂
  change z ∈ Finset.Icc (-((R * k + 1 : ℕ) : ℤ))
      ((R * k + 1 : ℕ) : ℤ) ×ˢ
    Finset.Icc (-((R * k + 1 : ℕ) : ℤ)) ((R * k + 1 : ℕ) : ℤ)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hlower₁', hupper₁'⟩,
      Finset.mem_Icc.mpr ⟨hlower₂', hupper₂'⟩⟩

/-- The number of lattice cells meeting a fixed compact box after scaling is `O(k²)`. More
precisely, if the test support lies in `[-R,R]²`, the cell cover has at most
`(2R+3)² k²` elements for every positive integer scale. -/
theorem coordinateChangeSupportCellCover_card_bound
    (R k : ℕ) (hk : 1 ≤ k) :
    (coordinateChangeSupportCellCover R k).card ≤ ((2 * R + 3) * k) ^ 2 := by
  let N : ℤ := (R * k + 1 : ℕ)
  have hN : 0 ≤ N := by dsimp [N]; exact_mod_cast Nat.zero_le (R * k + 1)
  have hcardOne : (Finset.Icc (-N) N).card = 2 * (R * k + 1) + 1 := by
    rw [Int.card_Icc]
    have harg : N + 1 - (-N) = ((2 * (R * k + 1) + 1 : ℕ) : ℤ) := by
      dsimp [N]
      push_cast
      ring
    rw [harg, Int.toNat_natCast]
  have hcard : (coordinateChangeSupportCellCover R k).card = (2 * (R * k + 1) + 1) ^ 2 := by
    change (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).card = _
    rw [Finset.card_product, hcardOne]
    rw [pow_two]
  rw [hcard]
  have hlin : 2 * (R * k + 1) + 1 ≤ (2 * R + 3) * k := by nlinarith
  nlinarith [sq_nonneg ((2 * R + 3) * k - (2 * (R * k + 1) + 1))]

/-- Summing a uniformly `O(k⁻¹)` cell error over `O(k²)` support cells, with the prefactor
`k⁻²`, gives the source's `O(k⁻¹)` centering remainder. -/
theorem coordinateChange_scaledCellSum_remainder_bound
    (R k : ℕ) (hk : 1 ≤ k) (Ccell : ℝ) (hCcell : 0 ≤ Ccell)
    (err : ℤ × ℤ → ℝ)
    (hbound : ∀ z ∈ coordinateChangeSupportCellCover R k,
      |err z| ≤ Ccell / (k : ℝ)) :
    |((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ coordinateChangeSupportCellCover R k, err z| ≤
      Ccell * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hcoeff : 0 ≤ ((k : ℝ)⁻¹) ^ 2 := sq_nonneg _
  have hsum : |∑ z ∈ coordinateChangeSupportCellCover R k, err z| ≤
      ((coordinateChangeSupportCellCover R k).card : ℝ) * (Ccell / (k : ℝ)) := by
    calc
      _ ≤ ∑ z ∈ coordinateChangeSupportCellCover R k, |err z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ coordinateChangeSupportCellCover R k, Ccell / (k : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        exact hbound z hz
      _ = _ := by simp
  have hcard := coordinateChangeSupportCellCover_card_bound R k hk
  have hcard' : ((coordinateChangeSupportCellCover R k).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) * (k : ℝ)) ^ 2 := by exact_mod_cast hcard
  calc
    _ = ((k : ℝ)⁻¹) ^ 2 *
        |∑ z ∈ coordinateChangeSupportCellCover R k, err z| := by rw [abs_mul, abs_of_nonneg hcoeff]
    _ ≤ ((k : ℝ)⁻¹) ^ 2 *
        (((coordinateChangeSupportCellCover R k).card : ℝ) * (Ccell / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum hcoeff
    _ ≤ ((k : ℝ)⁻¹) ^ 2 *
        ((((2 * R + 3 : ℕ) : ℝ) * (k : ℝ)) ^ 2 * (Ccell / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcard'
          (div_nonneg hCcell (le_of_lt hkpos))) hcoeff
    _ = Ccell * ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
      field_simp [ne_of_gt hkpos]

/-- The Fubini form of the two-dimensional periodic remainder on one unit cell. The partial
integrals `Hx` and `Hy` are taken in the other coordinate, so the two one-dimensional
zero-average estimates apply separately. -/
noncomputable def coordinateChangePeriodicRectangleFubiniRemainder
    (n m : ℤ) (k θ₁ θ₂ : ℝ) (F : ℝ × ℝ → ℝ)
    (Hx Hy : ℝ → ℝ) : ℝ :=
  θ₁ * (∫ x in (n : ℝ)..((n : ℝ) + 1),
      coordinateChangePeriodicSawtooth x * Hx (x / k)) +
    θ₂ * (∫ y in (m : ℝ)..((m : ℝ) + 1),
      coordinateChangePeriodicSawtooth y * Hy (y / k))

/-- Product-Fubini centering on a two-dimensional cell. Its bound is the sum of the two
one-dimensional cell bounds, one for each coordinate of the periodic sawtooth. -/
theorem coordinateChangePeriodicRectangleFubiniRemainder_bound
    (n m : ℤ) (k C θ₁ θ₂ : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (_F : ℝ × ℝ → ℝ) (Hx Hy : ℝ → ℝ)
    (_hHx : ∀ t, Hx t = ∫ y in (m : ℝ)..((m : ℝ) + 1), _F (t, y / k))
    (_hHy : ∀ t, Hy t = ∫ x in (n : ℝ)..((n : ℝ) + 1), _F (x / k, t))
    (hHxCont : Continuous Hx) (hHyCont : Continuous Hy)
    (hHxLip : ∀ x y, |Hx x - Hx y| ≤ C * |x - y|)
    (hHyLip : ∀ x y, |Hy x - Hy y| ≤ C * |x - y|)
    (hSawInt₁ : IntervalIntegrable coordinateChangePeriodicSawtooth volume n (n + 1))
    (hSawInt₂ : IntervalIntegrable coordinateChangePeriodicSawtooth volume m (m + 1)) :
    |coordinateChangePeriodicRectangleFubiniRemainder n m k θ₁ θ₂ _F Hx Hy| ≤
      (|θ₁| + |θ₂|) * (C / (2 * k)) := by
  have h₁ := coordinateChangePeriodicSawtooth_cellRemainder_bound n k C hk hC Hx
    hHxCont hHxLip hSawInt₁
  have h₂ := coordinateChangePeriodicSawtooth_cellRemainder_bound m k C hk hC Hy
    hHyCont hHyLip hSawInt₂
  unfold coordinateChangePeriodicRectangleFubiniRemainder
  calc
    |θ₁ * (∫ x in (n : ℝ)..((n : ℝ) + 1),
        coordinateChangePeriodicSawtooth x * Hx (x / k)) +
      θ₂ * (∫ y in (m : ℝ)..((m : ℝ) + 1),
        coordinateChangePeriodicSawtooth y * Hy (y / k))| ≤
      |θ₁ * (∫ x in (n : ℝ)..((n : ℝ) + 1),
        coordinateChangePeriodicSawtooth x * Hx (x / k))| +
      |θ₂ * (∫ y in (m : ℝ)..((m : ℝ) + 1),
        coordinateChangePeriodicSawtooth y * Hy (y / k))| := abs_add_le _ _
    _ = |θ₁| * |∫ x in (n : ℝ)..((n : ℝ) + 1),
        coordinateChangePeriodicSawtooth x * Hx (x / k)| +
      |θ₂| * |∫ y in (m : ℝ)..((m : ℝ) + 1),
        coordinateChangePeriodicSawtooth y * Hy (y / k)| := by rw [abs_mul, abs_mul]
    _ ≤ |θ₁| * (C / (2 * k)) + |θ₂| * (C / (2 * k)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg θ₁))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg θ₂))
    _ = (|θ₁| + |θ₂|) * (C / (2 * k)) := by ring

/-- Summing the two-dimensional periodic remainder over the cells meeting a fixed support gives
the stated `O(k⁻¹)` centering error. The box radius is `R`, and `C` bounds the test's
coordinatewise Lipschitz constant. -/
theorem coordinateChange_periodicRemainder_sum_bound
    (R k : ℕ) (hk : 1 ≤ k) (C θ₁ θ₂ : ℝ) (hC : 0 ≤ C)
    (err : ℤ × ℤ → ℝ)
    (herr : ∀ z ∈ coordinateChangeSupportCellCover R k,
      |err z| ≤ (|θ₁| + |θ₂|) * (C / (2 * (k : ℝ)))) :
    |((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ coordinateChangeSupportCellCover R k, err z| ≤
      (|θ₁| + |θ₂|) * (C / 2) *
        ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  let Ccell := (|θ₁| + |θ₂|) * (C / 2)
  have hCcell : 0 ≤ Ccell := by dsimp [Ccell]; positivity
  have herr' : ∀ z ∈ coordinateChangeSupportCellCover R k,
      |err z| ≤ Ccell / (k : ℝ) := by
    intro z hz
    calc
      |err z| ≤ (|θ₁| + |θ₂|) * (C / (2 * (k : ℝ))) := herr z hz
      _ = Ccell / (k : ℝ) := by dsimp [Ccell]; field_simp
  simpa [Ccell, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    coordinateChange_scaledCellSum_remainder_bound R k hk Ccell hCcell err herr'

/-! ### Statement — scaled physical cell Jacobian

`coordinateChange_scaledUnitCell_integral` states, verbatim:

```lean
theorem coordinateChange_scaledUnitCell_integral
    (z : ℤ × ℤ) (k : ℝ) (hk : k ≠ 0) (F : ℝ × ℝ → ℝ) :
    (k⁻¹) ^ 2 *
        ∫ x in (z.1 : ℝ)..((z.1 : ℝ) + 1),
          ∫ y in (z.2 : ℝ)..((z.2 : ℝ) + 1), F (x / k, y / k) =
      ∫ x in (z.1 : ℝ) / k..((z.1 : ℝ) + 1) / k,
        ∫ y in (z.2 : ℝ) / k..((z.2 : ℝ) + 1) / k, F (x, y)
```

- The source cell index is `z`; its side-one cell is mapped to the side-`1/k` test cell.
- Each coordinate substitution contributes `k⁻¹`, so the two-dimensional Jacobian is `k⁻²`.
- The right-hand iterated integral is the product-coordinate form of the frozen Euclidean cell
  integral in `coordinateChangePhysicalHeightCellTestIntegral`.
- Source: §6.1 [`sec:quantitative-coordinate-change`].

-/

/-! ### Statement — frozen Euclidean cell Jacobian

`coordinateChangePhysicalHeightCellTestIntegral_eq_scaledUnitCell` states, verbatim:

```lean
theorem coordinateChangePhysicalHeightCellTestIntegral_eq_scaledUnitCell
    (k : ℕ+) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℤ × ℤ) :
    coordinateChangePhysicalHeightCellTestIntegral k f z =
      ((k : ℝ)⁻¹) ^ 2 *
        ∫ u in coordinateChangePhysicalUnitCell z,
          f ((coordinateChangeEuclideanProductMeasurableEquiv).symm
            ((k : ℝ)⁻¹ • u))
```

- `k` is the scale and `z` is the unit lattice-cell corner.
- The frozen Euclidean side-`1/k` cell is pulled back to the product cell by the
  measure-preserving Euclidean/product-coordinate equivalence.
- Both coordinate substitutions contribute `k⁻¹`; their product is the displayed `k⁻²`.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

/-! ### Statement — support-cell count and periodic remainder

`coordinateChangeSupportCellCover_card_bound` states, verbatim:

```lean
theorem coordinateChangeSupportCellCover_card_bound
    (R k : ℕ) (hk : 1 ≤ k) :
    (coordinateChangeSupportCellCover R k).card ≤ ((2 * R + 3) * k) ^ 2
```

`coordinateChange_periodicRemainder_sum_bound` states, verbatim:

```lean
theorem coordinateChange_periodicRemainder_sum_bound
    (R k : ℕ) (hk : 1 ≤ k) (C θ₁ θ₂ : ℝ) (hC : 0 ≤ C)
    (err : ℤ × ℤ → ℝ)
    (herr : ∀ z ∈ coordinateChangeSupportCellCover R k,
      |err z| ≤ (|θ₁| + |θ₂|) * (C / (2 * (k : ℝ)))) :
    |((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ coordinateChangeSupportCellCover R k, err z| ≤
      (|θ₁| + |θ₂|) * (C / 2) *
        ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ)
```

- The rectangular cover contains every side-`1/k` cell meeting the scaled box support.
- The product of the one-dimensional periodic remainders bounds each two-dimensional cell by
  `(|θ₁|+|θ₂|) C/(2k)`.
- There are at most `(2R+3)² k²` cells. The source prefactor `k⁻²` therefore leaves an
  `O(k⁻¹)` remainder.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
