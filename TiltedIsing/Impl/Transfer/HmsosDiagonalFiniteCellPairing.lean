-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInterpolationSupportCounts
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeFiniteCoordinateBridge
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringNode
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCellIntegral

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Scalar diagonal surface and frozen cell pairings

This module records the finite-cell form of the diagonal interpolation bridge. The residual is
always an ordinary finite sum of real random variables; no `L²`-valued integral is used in the
probability argument (the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped ContDiff NNReal

private theorem hmsosMatchingEastStep_measurable (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingEastStep M p) := by
  unfold matchingEastStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 0 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe)

private theorem hmsosMatchingNorthStep_measurable (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingNorthStep M p) := by
  unfold matchingNorthStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 1 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe)

private theorem hmsosIntegerIntegral_measurable
    (f : ℤ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Measurable (f z)) (z : ℤ) :
    Measurable (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (measurable_const : Measurable
        (fun _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
          fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) -
            f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        have hidx : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
        rw [hidx] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

/-- A fixed matching-height coordinate is measurable. -/
theorem hmsosMatchingHeight_measurable (x : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M x) := by
  unfold matchingHeight
  exact (hmsosIntegerIntegral_measurable
      (fun y M => matchingNorthStep M (0, y))
      (fun y => hmsosMatchingNorthStep_measurable (0, y)) x.2).add
    (hmsosIntegerIntegral_measurable
      (fun y M => matchingEastStep M (y, x.2))
      (fun y => hmsosMatchingEastStep_measurable (y, x.2)) x.1)

private theorem hmsosMatchingHeightField_measurable :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M) := by
  apply measurable_pi_iff.mpr
  intro x
  exact hmsosMatchingHeight_measurable x

/-- Frozen diagonal test pairing on the matching law as a finite corner sum, whenever the scaled
test vanishes on every cell outside `S`. -/
theorem hmsosDiagonalTestPairing_eq_corner_sum
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k : ℕ+)
    (F : DiagonalPoint → ℝ)
    (S : Finset HexCoord)
    (hcellzero : ∀ x, x ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell x,
      F (coordinateChangeRescale (k : ℝ) u) = 0) :
    TiltedIsing.testPairing (L.measure.map matchingHeight) k
        (coordinateChangeProductTest F) (matchingHeight M) =
      ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          ∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale (k : ℝ)
              (u + diagonalPointOfHexCoord x)) := by
  classical
  have hheightInt (x : HexCoord) :
      Integrable (fun N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        (matchingHeight N x : ℝ)) L.measure := by
    have hi := diagonalLiftHeight_integrable L.measure (diagonalPointOfHexCoord x)
    have heq : (fun N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        (matchingHeight N x : ℝ)) = fun N =>
          diagonalLiftHeight N (diagonalPointOfHexCoord x) := by
      funext N
      exact (diagonalLiftHeight_integer N x).symm
    rw [heq]
    exact hi
  have hmapMean (x : HexCoord) :
      (∫ g : HexCoord → ℤ, (g x : ℝ) ∂(L.measure.map matchingHeight)) =
      ∫ N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching,
        (matchingHeight N x : ℝ) ∂L.measure := by
    let f : (HexCoord → ℤ) → ℝ := fun g => (g x : ℝ)
    have hf : Measurable f :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply x)
    have hiMap : Integrable f (L.measure.map matchingHeight) := by
      exact (integrable_map_measure hf.aestronglyMeasurable
        hmsosMatchingHeightField_measurable.aemeasurable).2 (hheightInt x)
    simpa [f] using integral_map hmsosMatchingHeightField_measurable.aemeasurable
      hf.aestronglyMeasurable
  have hcoef (x : HexCoord) :
      ((matchingHeight M x : ℝ) -
        ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(L.measure.map matchingHeight)) =
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) := by
    rw [hmapMean]
    exact (quantitativeCoordinateChangeG_lattice_centered L M x).symm
  unfold TiltedIsing.testPairing
  rw [tsum_eq_sum (s := S) (fun x hx => ?_)]
  · have hsum :
        (∑ x ∈ S,
          ((matchingHeight M x : ℝ) -
            ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(L.measure.map matchingHeight)) *
            coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) =
        ∑ x ∈ S,
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            (((k : ℝ)⁻¹) ^ 2 *
              ∫ u in hmsosDiagonalOriginCell,
                F (coordinateChangeRescale (k : ℝ)
                  (u + diagonalPointOfHexCoord x))) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hcoef]
      change quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          coordinateChangePhysicalHeightCellTestIntegral k
            (coordinateChangeProductTest F) x = _
      rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
      let d := diagonalPointOfHexCoord x
      let τ : DiagonalPoint ≃ᵐ DiagonalPoint := MeasurableEquiv.addLeft d
      have hτ : MeasurePreserving τ volume volume := by
        exact measurePreserving_add_left volume d
      have hpre : τ ⁻¹' coordinateChangePhysicalUnitCell x =
          hmsosDiagonalOriginCell := by
        ext u
        rcases u with ⟨u₁, u₂⟩
        rcases x with ⟨x₁, x₂⟩
        change (diagonalPointOfHexCoord (x₁, x₂) + (u₁, u₂)) ∈
            coordinateChangePhysicalUnitCell (x₁, x₂) ↔
          (u₁, u₂) ∈ hmsosDiagonalOriginCell
        simp [d, coordinateChangePhysicalUnitCell, hmsosDiagonalOriginCell,
          diagonalPointOfHexCoord, Set.mem_prod, Set.mem_Ico, Prod.fst_add,
          Prod.snd_add]
      have hshift := hτ.setIntegral_preimage_emb τ.measurableEmbedding
        (fun v : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) v))
        (coordinateChangePhysicalUnitCell x)
      rw [hpre] at hshift
      have hshift' :
          (∫ u in coordinateChangePhysicalUnitCell x,
            F (coordinateChangeRescale (k : ℝ) u)) =
          ∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale (k : ℝ)
              (u + diagonalPointOfHexCoord x)) := by
        simpa [d, τ, MeasurableEquiv.coe_addLeft, add_comm] using hshift.symm
      change quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (((k : ℝ)⁻¹) ^ 2 *
            ∫ u in coordinateChangePhysicalUnitCell x,
              F (coordinateChangeRescale (k : ℝ) u)) =
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (((k : ℝ)⁻¹) ^ 2 *
            ∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale (k : ℝ)
                (u + diagonalPointOfHexCoord x)))
      exact congrArg (fun z : ℝ =>
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (((k : ℝ)⁻¹) ^ 2 * z)) hshift'
    unfold coordinateChangeFrozenCellIntegral at hsum
    rw [hsum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  ·
    have hzero : coordinateChangeFrozenCellIntegral k
        (coordinateChangeProductTest F) x = 0 := by
      have hz := hcellzero x hx
      change coordinateChangePhysicalHeightCellTestIntegral k
        (coordinateChangeProductTest F) x = 0
      rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
      rw [setIntegral_eq_zero_of_forall_eq_zero hz]
      ring
    change ((matchingHeight M x : ℝ) -
      ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(L.measure.map matchingHeight)) *
      coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x = 0
    rw [hzero]
    simp

/-- The scalar continuum interpolation pairing for the actual diagonal surface. -/
noncomputable def hmsosDiagonalSurfaceInterpolationPairing
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ t : DiagonalPoint,
    quantitativeCoordinateChangeG L M t * F (coordinateChangeRescale k t)

/-- Compact support forces the scaled test to vanish on every cell outside its finite
support-derived cover. -/
theorem hmsosDiagonal_scaledTest_cellzero_outside_cover
    (k : ℕ+) (F : DiagonalPoint → ℝ) (R : ℕ)
    (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    ∀ z, z ∉ coordinateChangeSupportCellCover R (k : ℕ) →
      ∀ u ∈ coordinateChangePhysicalUnitCell z,
        F (coordinateChangeRescale (k : ℝ) u) = 0 := by
  intro z hz u hu
  by_contra hne
  have hts : coordinateChangeRescale (k : ℝ) u ∈ tsupport F :=
    subset_tsupport F (by simpa [Function.mem_support] using hne)
  have hn := hR _ hts
  have hx₁ : |(coordinateChangeRescale (k : ℝ) u).1| ≤ (R : ℝ) := by
    have hproj := (norm_fst_le (coordinateChangeRescale (k : ℝ) u)).trans hn
    simpa [Real.norm_eq_abs] using hproj
  have hx₂ : |(coordinateChangeRescale (k : ℝ) u).2| ≤ (R : ℝ) := by
    have hproj := (norm_snd_le (coordinateChangeRescale (k : ℝ) u)).trans hn
    simpa [Real.norm_eq_abs] using hproj
  rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast k.property
  have hrescale₁ : (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 = u.1 := by
    simp only [coordinateChangeRescale]
    field_simp
  have hrescale₂ : (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 = u.2 := by
    simp only [coordinateChangeRescale]
    field_simp
  have hcell₁ : (z.1 : ℝ) ≤ (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 ∧
      (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).1 < (z.1 : ℝ) + 1 := by
    simpa [hrescale₁] using hu₁
  have hcell₂ : (z.2 : ℝ) ≤ (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 ∧
      (k : ℝ) * (coordinateChangeRescale (k : ℝ) u).2 < (z.2 : ℝ) + 1 := by
    simpa [hrescale₂] using hu₂
  exact hz (coordinateChange_scaledSupportCell_mem_cover R (k : ℕ)
    hx₁ hx₂ hcell₁ hcell₂)

/-- The actual scalar continuum surface pairing is the finite sum of its translated unit-cell
integrals over the fixed compact-support cover. -/
theorem hmsosDiagonalSurfaceInterpolationPairing_eq_finiteCellSum
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (k : ℕ+) :
    hmsosDiagonalSurfaceInterpolationPairing L M F (k : ℝ) =
      ((k : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          ∫ u in hmsosDiagonalOriginCell,
            quantitativeCoordinateChangeG L M
                (u + diagonalPointOfHexCoord x) *
              F (coordinateChangeRescale (k : ℝ)
                (u + diagonalPointOfHexCoord x)) := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  let q : DiagonalPoint → ℝ := fun t =>
    quantitativeCoordinateChangeG L M t * F (coordinateChangeRescale (k : ℝ) t)
  have hscale : coordinateChangeRescale (k : ℝ) =
      fun t : DiagonalPoint => ((k : ℝ)⁻¹) • t := by
    funext t
    ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hscaledCont : Continuous (fun t : DiagonalPoint =>
      F (coordinateChangeRescale (k : ℝ) t)) := by
    rw [hscale]
    have hc : Continuous (fun _ : DiagonalPoint => (k : ℝ)⁻¹) := continuous_const
    exact hF.comp (hc.smul continuous_id)
  have hscaledCompact : HasCompactSupport
      (fun t : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) t)) := by
    rw [hscale]
    exact hcompact.comp_smul (by positivity)
  have hGcont : Continuous (fun t : DiagonalPoint =>
      quantitativeCoordinateChangeG L M t) := by
    unfold quantitativeCoordinateChangeG
    exact ((diagonalLiftHeight_continuous_forVolume M).add
      (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd)
  have hqcont : Continuous q := by
    dsimp [q]
    exact hGcont.mul hscaledCont
  have hqcompact : HasCompactSupport q := by
    exact HasCompactSupport.mul_left hscaledCompact
  have hpartition := coordinateChange_integral_eq_tsum_unitCells q hqcont hqcompact
  have hcellzero : ∀ z, z ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell z,
      q u = 0 := by
    intro z hz u hu
    dsimp [q]
    rw [hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR z hz u hu]
    ring
  have hcellintzero : ∀ z, z ∉ S →
      ∫ u in coordinateChangePhysicalUnitCell z, q u = 0 := by
    intro z hz
    calc
      ∫ u in coordinateChangePhysicalUnitCell z, q u =
          ∫ u in coordinateChangePhysicalUnitCell z, (0 : ℝ) := by
        apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
        intro u hu
        exact hcellzero z hz u hu
      _ = 0 := by simp
  have htsum : (∑' z : HexCoord,
      ∫ u in coordinateChangePhysicalUnitCell z, q u) =
      ∑ z ∈ S, ∫ u in coordinateChangePhysicalUnitCell z, q u :=
    tsum_eq_sum (fun z hz => hcellintzero z hz)
  have hcelltranslate : ∀ x ∈ S,
      (∫ u in coordinateChangePhysicalUnitCell x, q u) =
        ∫ u in hmsosDiagonalOriginCell,
          quantitativeCoordinateChangeG L M
              (u + diagonalPointOfHexCoord x) *
            F (coordinateChangeRescale (k : ℝ)
              (u + diagonalPointOfHexCoord x)) := by
    intro x hx
    let d := diagonalPointOfHexCoord x
    let τ : DiagonalPoint ≃ᵐ DiagonalPoint := MeasurableEquiv.addLeft d
    have hτ : MeasurePreserving τ volume volume := measurePreserving_add_left volume d
    have hpre : τ ⁻¹' coordinateChangePhysicalUnitCell x =
        hmsosDiagonalOriginCell := by
      ext u
      rcases u with ⟨u₁, u₂⟩
      rcases x with ⟨x₁, x₂⟩
      change (diagonalPointOfHexCoord (x₁, x₂) + (u₁, u₂)) ∈
          coordinateChangePhysicalUnitCell (x₁, x₂) ↔
        (u₁, u₂) ∈ hmsosDiagonalOriginCell
      simp [coordinateChangePhysicalUnitCell, hmsosDiagonalOriginCell,
        diagonalPointOfHexCoord, Set.mem_prod, Set.mem_Ico]
    have hshift := hτ.setIntegral_preimage_emb τ.measurableEmbedding q
      (coordinateChangePhysicalUnitCell x)
    rw [hpre] at hshift
    have hshift' :
        (∫ u in coordinateChangePhysicalUnitCell x, q u) =
          ∫ u in hmsosDiagonalOriginCell, q (u + diagonalPointOfHexCoord x) := by
      simpa [q, d, τ, MeasurableEquiv.coe_addLeft, add_comm] using hshift.symm
    simpa [q] using hshift'
  unfold hmsosDiagonalSurfaceInterpolationPairing
  rw [hpartition, htsum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  exact hcelltranslate x hx

/-- Exact finite-cell expansion of the continuum-minus-frozen scalar pairing. -/
theorem hmsosDiagonalSurfaceInterpolationPairing_difference_eq_cellExpansion
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (k : ℕ+) :
    hmsosDiagonalSurfaceInterpolationPairing L M F (k : ℝ) -
      TiltedIsing.testPairing (L.measure.map matchingHeight) k
        (coordinateChangeProductTest F) (matchingHeight M) =
    ((k : ℝ)⁻¹) ^ 2 *
      ((∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          hmsosScalarActualCellResidualCentered L M x *
            F (coordinateChangeRescale (k : ℝ) (diagonalPointOfHexCoord x))) +
        hmsosScalarActualCellResidualMean L *
          ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
            F (coordinateChangeRescale (k : ℝ) (diagonalPointOfHexCoord x)) +
        ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          hmsosActualDiagonalCellTestVariation L M x (k : ℝ) F) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  have hcellzero : ∀ x, x ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell x,
      F (coordinateChangeRescale (k : ℝ) u) = 0 :=
    hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR
  have hsurface := hmsosDiagonalSurfaceInterpolationPairing_eq_finiteCellSum
    L M F hF hcompact R hR k
  have htest := hmsosDiagonalTestPairing_eq_corner_sum L M k F S hcellzero
  let cellSurface (x : HexCoord) : ℝ :=
    ∫ u in hmsosDiagonalOriginCell,
      quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
        F (coordinateChangeRescale (k : ℝ)
          (u + diagonalPointOfHexCoord x))
  let cellCorner (x : HexCoord) : ℝ :=
    quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
      ∫ u in hmsosDiagonalOriginCell,
        F (coordinateChangeRescale (k : ℝ)
          (u + diagonalPointOfHexCoord x))
  have hcombine :
      hmsosDiagonalSurfaceInterpolationPairing L M F (k : ℝ) -
        TiltedIsing.testPairing (L.measure.map matchingHeight) k
          (coordinateChangeProductTest F) (matchingHeight M) =
      ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S, (cellSurface x - cellCorner x) := by
    rw [hsurface, htest]
    calc
      _ = ((k : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S, cellSurface x) - ∑ x ∈ S, cellCorner x) := by ring
      _ = ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S, (cellSurface x - cellCorner x) := by
        congr 1
        rw [Finset.sum_sub_distrib]
  have hsplit := hmsosActualDiagonalCellPairing_difference_sum_eq_scalarCentered_and_mean
    L M (k : ℝ) F hF S
  have hsplit' :
      ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S, (cellSurface x - cellCorner x) =
        ((k : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S, hmsosScalarActualCellResidualCentered L M x *
              F (coordinateChangeRescale (k : ℝ) (diagonalPointOfHexCoord x))) +
            hmsosScalarActualCellResidualMean L *
              ∑ x ∈ S, F (coordinateChangeRescale (k : ℝ)
                (diagonalPointOfHexCoord x)) +
            ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x (k : ℝ) F) := by
    simpa [cellSurface, cellCorner, S] using hsplit
  rw [hcombine, hsplit']

/-- The non-residual terms in the finite-cell expansion are uniformly `O(k⁻¹)` for a smooth,
compactly supported, integral-zero test. -/
theorem hmsosDiagonalSurfaceInterpolationRemainder_abs_le
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ)
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ))
    (D : ℝ≥0) (hLip : LipschitzWith D F) (n : ℕ)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    |((n + 1 : ℝ)⁻¹) ^ 2 *
      (hmsosScalarActualCellResidualMean L *
          ∑ x ∈ coordinateChangeSupportCellCover R (n + 1),
            F (coordinateChangeRescale ((n + 1 : ℕ) : ℝ)
              (diagonalPointOfHexCoord x)) +
        ∑ x ∈ coordinateChangeSupportCellCover R (n + 1),
          hmsosActualDiagonalCellTestVariation L M x ((n + 1 : ℕ) : ℝ) F)| ≤
      64 * (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (D : ℝ) / (n + 1 : ℝ) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  let S := coordinateChangeSupportCellCover R (n + 1)
  let Ccount : ℝ := (((2 * R + 3 : ℕ) : ℝ) ^ 2)
  have hCcount : 0 ≤ Ccount := by positivity
  have hq : 0 < (n + 1 : ℝ) := by positivity
  have hcard : (S.card : ℝ) ≤ Ccount * (n + 1 : ℝ) ^ 2 := by
    simpa [S, Ccount] using hmsosInterpolationSupportCover_card_bound R n
  have hcellzero : ∀ x, x ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell x,
      F (coordinateChangeRescale (n + 1 : ℝ) u) = 0 := by
    intro x hx u hu
    have hk : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) = (n + 1 : ℝ) := by simp
    rw [← hk]
    exact hmsosDiagonal_scaledTest_cellzero_outside_cover
      ⟨n + 1, Nat.succ_pos n⟩ F R hR x hx u hu
  have hcorner := hmsosDiagonalCornerRiemannSum_zeroMean_bound
    (n + 1 : ℝ) hq F hF.continuous hcompact hzero D hLip S Ccount hCcount hcard hcellzero
  have hvariation := hmsosActualDiagonalCellTestVariation_sum_abs_le
    L M (n + 1 : ℝ) hq F D hLip S Ccount hCcount hcard
  have hmean : |hmsosScalarActualCellResidualMean L| ≤ 32 := by
    dsimp [hmsosScalarActualCellResidualMean]
    calc
      |∫ N, hmsosActualDiagonalCellResidual L N (0, 0) ∂L.measure| ≤
          ∫ N, |hmsosActualDiagonalCellResidual L N (0, 0)| ∂L.measure :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching, (32 : ℝ) ∂L.measure := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => abs_nonneg _)
        · exact integrable_const 32
        · filter_upwards [] with N
          exact hmsosActualDiagonalCellResidual_abs_le L N (0, 0)
      _ = 32 := by simp
  have hcornerMean :
      |hmsosScalarActualCellResidualMean L *
          (((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x)))| ≤
        32 * Ccount * (D : ℝ) / (n + 1 : ℝ) := by
    calc
      _ = |hmsosScalarActualCellResidualMean L| *
          |((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x))| := by
        rw [abs_mul]
      _ ≤ 32 * (Ccount * (D : ℝ) / (n + 1 : ℝ)) :=
        mul_le_mul hmean hcorner (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hvar' :
      |((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
        hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F| ≤
      32 * Ccount * (D : ℝ) / (n + 1 : ℝ) := by
    simpa using hvariation
  have hsum :
      |hmsosScalarActualCellResidualMean L *
          (((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x))) +
        ((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F| ≤
        64 * Ccount * (D : ℝ) / (n + 1 : ℝ) := by
    calc
      _ ≤ |hmsosScalarActualCellResidualMean L *
            (((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
              F (coordinateChangeRescale (n + 1 : ℝ)
                (diagonalPointOfHexCoord x)))| +
          |((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F| := abs_add_le _ _
      _ ≤ 32 * Ccount * (D : ℝ) / (n + 1 : ℝ) +
          32 * Ccount * (D : ℝ) / (n + 1 : ℝ) := add_le_add hcornerMean hvar'
      _ = _ := by ring
  have hfactor' :
      |((n + 1 : ℝ)⁻¹) ^ 2 *
        (hmsosScalarActualCellResidualMean L * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x)) +
          ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F)| =
      |hmsosScalarActualCellResidualMean L *
          (((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x))) +
        ((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F| := by
    congr 1
    ring
  calc
    _ = |hmsosScalarActualCellResidualMean L *
          (((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
            F (coordinateChangeRescale (n + 1 : ℝ)
              (diagonalPointOfHexCoord x))) +
        ((n + 1 : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F| := by
      simpa [S] using hfactor'
    _ ≤ 64 * Ccount * (D : ℝ) / (n + 1 : ℝ) := by
      have hsum' := hsum
      simpa [S, Ccount] using hsum'

/-- For a smooth compactly supported zero-mean test, the actual scalar continuum surface
pairing and the frozen diagonal `testPairing` differ by a quantity tending to zero in
probability. The proof combines the finite scalar residual average, the zero-mean corner
Riemann-sum bound, and the deterministic within-cell variation bound; it does not use an
`L²`-valued Bochner integral (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (F : DiagonalPoint → ℝ) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    TendstoInMeasure L.measure
      (fun n M => hmsosDiagonalSurfaceInterpolationPairing L M F
          ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) -
        TiltedIsing.testPairing (L.measure.map matchingHeight)
          ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F) (matchingHeight M))
      atTop (fun _ => 0) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨R₀, hR₀⟩ := hcompact.isBounded.subset_closedBall (0 : DiagonalPoint)
  let R : ℕ := ⌈max 0 R₀⌉₊
  have hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ) := by
    intro t ht
    have hb := hR₀ ht
    have hb' : dist t (0 : DiagonalPoint) ≤ R₀ := Metric.mem_closedBall.mp hb
    have hn : ‖t‖ ≤ max 0 R₀ := by
      have hn' : ‖t‖ ≤ R₀ := by simpa [dist_eq_norm] using hb'
      exact hn'.trans (le_max_right _ _)
    exact hn.trans (by exact_mod_cast (Nat.le_ceil (max 0 R₀)))
  obtain ⟨W₀, hW₀⟩ := hF.continuous.bounded_above_of_compact_support hcompact
  let W : ℝ := max W₀ 0
  have hW : 0 ≤ W := le_max_right _ _
  have hFbound : ∀ t, |F t| ≤ W := by
    intro t
    have ht := hW₀ t
    rw [Real.norm_eq_abs] at ht
    exact ht.trans (le_max_left _ _)
  let lipWitness := ContDiff.lipschitzWith_of_hasCompactSupport
    (f := F) hcompact hF (by norm_num)
  let D : ℝ≥0 := lipWitness.choose
  have hLip : LipschitzWith D F := lipWitness.choose_spec
  let Ccount : ℝ := (((2 * R + 3 : ℕ) : ℝ) ^ 2)
  let scale : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  let S : ℕ → Finset HexCoord := fun n =>
    coordinateChangeSupportCellCover R (n + 1)
  let w : ℕ → HexCoord → ℝ := fun n x =>
    F (coordinateChangeRescale ((n + 1 : ℕ) : ℝ) (diagonalPointOfHexCoord x))
  let η : HexCoord → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ :=
    fun x M => hmsosScalarActualCellResidualCentered L M x
  have hres := hmsosInterpolationActualResidualAverage_tendstoInMeasure
    L hMix R F W hW hFbound
  have hres' : TendstoInMeasure L.measure
      (hmsosFiniteScalarResidualAverage S w η) atTop (fun _ => 0) := by
    simpa [S, w, η] using hres
  let rem (n : ℕ) (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) : ℝ :=
    (((n + 1 : ℝ)⁻¹) ^ 2) *
      (hmsosScalarActualCellResidualMean L * ∑ x ∈ S n, w n x +
        ∑ x ∈ S n, hmsosActualDiagonalCellTestVariation L M x
          ((n + 1 : ℝ)) F)
  have hpoint : ∀ n M,
      hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
        TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
          (coordinateChangeProductTest F) (matchingHeight M) =
      hmsosFiniteScalarResidualAverage S w η n M + rem n M := by
    intro n M
    let k := scale n
    have hk : (k : ℝ) = (n + 1 : ℝ) := by simp [k, scale]
    have hkNat : (k : ℕ) = n + 1 := by simp [k, scale]
    have hkCast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [show (scale n : ℝ) = (n + 1 : ℝ) by simp [scale]]
    have hexp := hmsosDiagonalSurfaceInterpolationPairing_difference_eq_cellExpansion
      L M F hF.continuous hcompact R hR k
    rw [hk, hkNat] at hexp
    have hsumComm :
        ∑ x ∈ S n, hmsosScalarActualCellResidualCentered L M x * w n x =
          ∑ x ∈ S n, w n x * hmsosScalarActualCellResidualCentered L M x := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    have havg : ((n + 1 : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ S n, hmsosScalarActualCellResidualCentered L M x * w n x =
          hmsosFiniteScalarResidualAverage S w η n M := by
      have hcoeff' : ((n + 1 : ℝ)⁻¹) ^ 2 = ((n + 1 : ℝ) ^ 2)⁻¹ := by
        field_simp
        <;> ring
      rw [hcoeff']
      change ((n + 1 : ℝ) ^ 2)⁻¹ *
          ∑ x ∈ S n, hmsosScalarActualCellResidualCentered L M x * w n x =
        ((n + 1 : ℝ) ^ 2)⁻¹ *
          ∑ x ∈ S n, w n x * hmsosScalarActualCellResidualCentered L M x
      rw [hsumComm]
    have hexp' :
        hmsosDiagonalSurfaceInterpolationPairing L M F (n + 1 : ℝ) -
          TiltedIsing.testPairing (L.measure.map matchingHeight) k
            (coordinateChangeProductTest F) (matchingHeight M) =
        ((n + 1 : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S n,
              hmsosScalarActualCellResidualCentered L M x * w n x) +
            hmsosScalarActualCellResidualMean L * ∑ x ∈ S n, w n x +
            ∑ x ∈ S n,
              hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F) := by
      simpa only [k, scale, S, w, η, hkCast] using hexp
    calc
      _ = ((n + 1 : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S n,
              hmsosScalarActualCellResidualCentered L M x * w n x) +
            hmsosScalarActualCellResidualMean L * ∑ x ∈ S n, w n x +
            ∑ x ∈ S n,
              hmsosActualDiagonalCellTestVariation L M x (n + 1 : ℝ) F) := hexp'
      _ = hmsosFiniteScalarResidualAverage S w η n M + rem n M := by
        rw [← havg]
        dsimp [rem]
        ring
  let B : ℝ := 64 * Ccount * (D : ℝ)
  have hremBound : ∀ n M, |rem n M| ≤ B / (n + 1 : ℝ) := by
    intro n M
    have hbound := hmsosDiagonalSurfaceInterpolationRemainder_abs_le
      L F hF hcompact hzero R hR D hLip n M
    simpa [rem, S, w, B, Ccount] using hbound
  have hsmallBound : Tendsto (fun n : ℕ => B / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat B).comp
      (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ => B / (n + 1 : ℝ)) =
        fun n => B / ((n + 1 : ℕ) : ℝ) := by
      funext n
      norm_num
    rw [heq]
    exact hcomp
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let ε₀ := ε / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hresEvent := (tendstoInMeasure_iff_measureReal_norm.mp hres') ε₀ hε₀
  have hsmall : ∀ᶠ n : ℕ in atTop, B / (n + 1 : ℝ) < ε₀ :=
    hsmallBound.eventually (Iio_mem_nhds hε₀)
  have hmeasureBound : ∀ᶠ n : ℕ in atTop,
      L.measure.real {M | ε ≤ ‖(fun M =>
          hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
            TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
              (coordinateChangeProductTest F) (matchingHeight M)) M‖} ≤
        L.measure.real {M | ε₀ ≤ ‖hmsosFiniteScalarResidualAverage S w η n M‖} := by
    filter_upwards [hsmall] with n hsmall
    refine measureReal_mono ?_ (by finiteness)
    intro M hM
    have hdecomp := hpoint n M
    change ε ≤ ‖hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
      TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
        (coordinateChangeProductTest F) (matchingHeight M)‖ at hM
    rw [hdecomp] at hM
    have htri := norm_add_le
      (hmsosFiniteScalarResidualAverage S w η n M) (rem n M)
    have hresidual : ε₀ ≤ ‖hmsosFiniteScalarResidualAverage S w η n M‖ := by
      have hrem := hremBound n M
      norm_num [ε₀, Real.norm_eq_abs] at hM htri hrem hsmall ⊢
      nlinarith
    exact hresidual
  have hmeasureBound' : ∀ᶠ n : ℕ in atTop,
      L.measure.real {M | ε ≤ ‖(fun M =>
          hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
            TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
              (coordinateChangeProductTest F) (matchingHeight M)) M - 0‖} ≤
        L.measure.real {M | ε₀ ≤ ‖hmsosFiniteScalarResidualAverage S w η n M - 0‖} := by
    simpa using hmeasureBound
  have hfinalScale : Tendsto
      (fun n : ℕ => L.measure.real {M | ε ≤ ‖(fun M =>
        hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
          TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
            (coordinateChangeProductTest F) (matchingHeight M)) M - 0‖})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hresEvent (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) hmeasureBound'
  have hfinal : Tendsto
      (fun n : ℕ => L.measure.real {M | ε ≤ ‖(fun M =>
        hmsosDiagonalSurfaceInterpolationPairing L M F (scale n : ℝ) -
          TiltedIsing.testPairing (L.measure.map matchingHeight) (scale n)
            (coordinateChangeProductTest F) (matchingHeight M)) M - 0‖})
      atTop (𝓝 0) := hfinalScale
  simpa [scale] using hfinal

/-! ### Helper statement

`hmsosDiagonalTestPairing_eq_corner_sum` is the finite frozen `testPairing` sum on the
diagonal law `L.measure.map matchingHeight`; its coefficient is identified with the actual
surface corner value by `coordinateChangeMeanDiagonalLift_lattice`. No source-facing statement is
changed here.
-/

end TiltedIsing.Impl.Transfer

end
