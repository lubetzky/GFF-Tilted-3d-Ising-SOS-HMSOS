-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalFiniteCellPairing
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmFiniteVector

import Mathlib.Tactic

/-! # Finite-scalar diagonal pairing fields for Palm conditioning

The finite frozen diagonal `testPairing` can itself be represented in `L²` as a finite sum of
lattice height coordinates. This is a finite scalar-sum construction; it does not identify a
pointwise continuum integral with an `L²`-valued Bochner integral. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge

/-- The frozen pairing represented as a finite sum of lattice `L²` height coordinates over a
support-derived cell cover. The cover hypotheses are the same as in the exact scalar corner-sum
identity. -/
noncomputable def hmsosDiagonalFrozenTestPairingL2
    (L : StationaryErgodicLozengeLaw) (k : ℕ+) (F : DiagonalPoint → ℝ) (R : ℕ) :
    Lp ℝ 2 L.measure :=
  ((k : ℝ)⁻¹) ^ 2 • ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
    (∫ u in hmsosDiagonalOriginCell,
      F (coordinateChangeRescale (k : ℝ) (u + diagonalPointOfHexCoord x))) •
      coordinateChangeG_L2 L (diagonalPointOfHexCoord x)

/-- The frozen finite-cell coefficients have zero total mass for an integral-zero test. This is
the cancellation of the cocycle's additive root height in the scalar pairing shift identity. -/
theorem hmsosDiagonalFrozenCellCoefficients_sum_zero
    (k : ℕ+) (F : DiagonalPoint → ℝ) (R : ℕ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0)
    (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
      ∫ u in hmsosDiagonalOriginCell,
        F (coordinateChangeRescale (k : ℝ) (u + diagonalPointOfHexCoord x)) = 0 := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  let Fscaled : DiagonalPoint → ℝ := fun u => F (coordinateChangeRescale (k : ℝ) u)
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  have hscale (u : DiagonalPoint) :
      coordinateChangeRescale (k : ℝ) u = ((k : ℝ)⁻¹) • u := by
    ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hscaledCont : Continuous Fscaled := by
    dsimp [Fscaled]
    change Continuous (fun u : DiagonalPoint => F (u.1 / (k : ℝ), u.2 / (k : ℝ)))
    fun_prop
  have hscaledCompact : HasCompactSupport Fscaled := by
    dsimp [Fscaled]
    let e : DiagonalPoint ≃ₜ DiagonalPoint :=
      Homeomorph.smulOfNeZero (α := DiagonalPoint) (k : ℝ)⁻¹ (inv_ne_zero hk.ne')
    have h := hcompact.comp_homeomorph e
    have heq : (fun u : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) u)) = F ∘ e := by
      funext u
      congr 1
      rw [hscale]
      rfl
    rw [heq]
    exact h
  have hscaledZero : ∫ u : DiagonalPoint, Fscaled u = 0 := by
    dsimp [Fscaled]
    rw [show (fun u : DiagonalPoint => F (coordinateChangeRescale (k : ℝ) u)) =
      fun u => F (((k : ℝ)⁻¹) • u) by funext u; rw [hscale]]
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) F ((k : ℝ)⁻¹)
      (hR := inv_nonneg.mpr hk.le)]
    simp [hzero]
  have hcellzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u = 0 := by
    intro x hx
    calc
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u =
          ∫ u in coordinateChangePhysicalUnitCell x, (0 : ℝ) := by
        apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
        intro u hu
        exact hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR x hx u hu
      _ = 0 := by simp
  have hpartition := coordinateChange_integral_eq_tsum_unitCells Fscaled
    hscaledCont hscaledCompact
  have htsum : (∑' x : HexCoord,
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u) =
      ∑ x ∈ S, ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u :=
    tsum_eq_sum (fun x hx => hcellzero x hx)
  have hunitCell (x : HexCoord) :
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u =
        ∫ u in hmsosDiagonalOriginCell,
          F (coordinateChangeRescale (k : ℝ)
            (u + diagonalPointOfHexCoord x)) := by
    let d := diagonalPointOfHexCoord x
    let τ : DiagonalPoint ≃ᵐ DiagonalPoint := MeasurableEquiv.addLeft d
    have hτ : MeasurePreserving τ volume volume := measurePreserving_add_left volume d
    have hpre : τ ⁻¹' coordinateChangePhysicalUnitCell x = hmsosDiagonalOriginCell := by
      ext u
      rcases u with ⟨u₁, u₂⟩
      rcases x with ⟨x₁, x₂⟩
      change (diagonalPointOfHexCoord (x₁, x₂) + (u₁, u₂)) ∈
          coordinateChangePhysicalUnitCell (x₁, x₂) ↔
        (u₁, u₂) ∈ hmsosDiagonalOriginCell
      simp [d, coordinateChangePhysicalUnitCell, hmsosDiagonalOriginCell,
        diagonalPointOfHexCoord, Set.mem_prod, Set.mem_Ico, Prod.fst_add,
        Prod.snd_add]
    have hchange := hτ.setIntegral_preimage_emb τ.measurableEmbedding
      Fscaled (coordinateChangePhysicalUnitCell x)
    rw [hpre] at hchange
    simpa [Fscaled, d, τ, MeasurableEquiv.coe_addLeft, add_comm,
      coordinateChangeRescale] using hchange.symm
  have hsum : ∑ x ∈ S, ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u = 0 := by
    rw [← htsum, ← hpartition, hscaledZero]
  calc
    _ = ∑ x ∈ S, ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (hunitCell x).symm
    _ = 0 := hsum

/-- The finite `L²` sum has the frozen scalar `testPairing` as its pointwise representative.
This follows from the exact finite corner sum and lattice-centering identity, with no continuum
Bochner realization. -/
theorem hmsosDiagonalFrozenTestPairingL2_ae_eq_testPairing
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (k : ℕ+) (F : DiagonalPoint → ℝ) (R : ℕ)
    (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    hmsosDiagonalFrozenTestPairingL2 L k F R =ᵐ[L.measure]
      fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
        TiltedIsing.testPairing
          (L.measure.map TiltedIsing.Impl.Lozenge.matchingHeight) k
          (coordinateChangeProductTest F)
          (TiltedIsing.Impl.Lozenge.matchingHeight M) := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  have hcellzero := hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR
  have hcorner : ∀ M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching,
      TiltedIsing.testPairing
          (L.measure.map TiltedIsing.Impl.Lozenge.matchingHeight) k
          (coordinateChangeProductTest F)
          (TiltedIsing.Impl.Lozenge.matchingHeight M) =
        ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            ∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale (k : ℝ)
                (u + diagonalPointOfHexCoord x)) := by
    intro M
    exact hmsosDiagonalTestPairing_eq_corner_sum L M k F S hcellzero
  have hcoords : ∀ x ∈ S,
      coordinateChangeG_L2 L (diagonalPointOfHexCoord x) =ᵐ[L.measure]
        fun M => quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) := by
    intro x hx
    filter_upwards [coordinateChangeG_L2_lattice_centered L x] with M hM
    rw [hM, quantitativeCoordinateChangeG_lattice_centered]
  let SI : Type := {x : HexCoord // x ∈ S}
  letI : Fintype SI := Fintype.ofFinite SI
  have hcoordsSub : ∀ x : SI,
      coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) =ᵐ[L.measure]
        fun M => quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x.val) := by
    intro x
    exact hcoords x.val x.property
  have hcoordsAE : ∀ᵐ M ∂L.measure, ∀ x : SI,
      coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) M =
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x.val) :=
    ae_all_iff.mpr hcoordsSub
  let a : HexCoord → ℝ := fun x =>
    ∫ u in hmsosDiagonalOriginCell,
      F (coordinateChangeRescale (k : ℝ) (u + diagonalPointOfHexCoord x))
  have houter := Lp.coeFn_smul (((k : ℝ)⁻¹) ^ 2)
    (∑ x ∈ S, a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x))
  have hsum := Lp.coeFn_fun_finsetSum S
    (fun x => a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x))
  have hinner : ∀ x : SI,
      (a x.val • coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) :
          Lp ℝ 2 L.measure) =ᵐ[L.measure]
        fun M => a x.val * coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) M := by
    intro x
    filter_upwards [Lp.coeFn_smul (a x.val)
      (coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val))] with M hM
    simpa [smul_eq_mul] using hM
  have hinnerAE : ∀ᵐ M ∂L.measure, ∀ x : SI,
      (a x.val • coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) :
          Lp ℝ 2 L.measure) M =
        a x.val * coordinateChangeG_L2 L (diagonalPointOfHexCoord x.val) M :=
    ae_all_iff.mpr hinner
  have hcoe : (hmsosDiagonalFrozenTestPairingL2 L k F R :
      TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching → ℝ) =ᵐ[L.measure]
      fun M => ((k : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ S, a x * coordinateChangeG_L2 L (diagonalPointOfHexCoord x) M := by
    filter_upwards [houter, hsum, hinnerAE] with M houter hsum hinner
    change (((k : ℝ)⁻¹) ^ 2 •
      (∑ x ∈ S, a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x))) M = _
    calc
      (((k : ℝ)⁻¹) ^ 2 •
          (∑ x ∈ S, a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x))) M =
          ((k : ℝ)⁻¹) ^ 2 *
            (∑ x ∈ S, a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x)) M := by
        simpa [smul_eq_mul] using houter
      _ = ((k : ℝ)⁻¹) ^ 2 *
            ∑ x ∈ S, (a x • coordinateChangeG_L2 L (diagonalPointOfHexCoord x) :
              Lp ℝ 2 L.measure) M := by rw [hsum]
      _ = ((k : ℝ)⁻¹) ^ 2 *
            ∑ x ∈ S, a x * coordinateChangeG_L2 L (diagonalPointOfHexCoord x) M := by
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        exact hinner ⟨x, hx⟩
  filter_upwards [hcoordsAE, hcoe] with M hM hpair
  rw [hpair, hcorner M]
  change ((k : ℝ)⁻¹) ^ 2 *
      ∑ x ∈ S, a x * coordinateChangeG_L2 L (diagonalPointOfHexCoord x) M =
    ((k : ℝ)⁻¹) ^ 2 *
      ∑ x ∈ S, quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [hM ⟨x, hx⟩]
  simp only [a]
  ring

/-! ### Helper statement

`hmsosDiagonalFrozenTestPairingL2_ae_eq_testPairing` identifies the frozen pairing with a finite
sum of lattice `L²` coordinates. Its proof uses the finite scalar corner-sum identity and only
then takes the finite sum of the already defined lattice `L²` coordinates. It does not identify
the scalar interpolation residual with a Bochner integral. -/

end TiltedIsing.Impl.Transfer

end
