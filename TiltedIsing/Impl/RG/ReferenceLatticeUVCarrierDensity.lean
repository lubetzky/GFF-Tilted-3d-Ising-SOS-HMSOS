-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPositionDensity
import Mathlib.Tactic

/-! # Position probes and the carrier density -/

public section

open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann MeasureTheory Filter
open scoped Topology

/-- If the two raw Fourier phases multiply to the carrier difference phase,
then the product of the two finite position fields is the carrier density. -/
theorem referenceLatticeUV_probeProduct_eq_carrierDensity_of_phase
    (D : ReferenceLatticeCarrierDatum) (q : ℤ × ℤ → ℝ × ℝ)
    (ω : Bool) (x y : ℝ × ℝ)
    (hphase : ∀ a b : ℤ × ℤ,
      Complex.exp (referenceLatticeUVRawPhase q a x) *
        Complex.exp (referenceLatticeUVRawPhase q b (-x)) =
        D.phase y (a.1-b.1, a.2-b.2)) :
    (∑ i, referenceLatticeUVPositionProbe D q ω x i • psiB i) *
      (∑ j, referenceLatticeUVPositionProbe D q ω (-x) j • psiW j) =
      referenceLatticeCarrierDensity D ω y := by
  classical
  let S := referenceLatticeCarrierDifferenceSet D
  let dec := referenceLatticeCarrierDecode D
  let K := referenceLatticeCarrierDensityMatrix D ω
  let b := referenceLatticeUVPositionProbe D q ω x
  let w := referenceLatticeUVPositionProbe D q ω (-x)
  change (∑ i, b i • psiB i) * (∑ j, w j • psiW j) =
    ∑ p ∈ S, D.phase y p • bilinearForm _ (K p)
  rw [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_rhs => simp only [bilinearForm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (w j) (b i)]
  change (b i * w j) • pair i j =
    ∑ p ∈ S, (D.phase y p * K p i j) • pair i j
  let a := dec i
  let d := dec j
  let p := (a.2.1.1-d.2.1.1, a.2.1.2-d.2.1.2)
  have hp : p ∈ S := Finset.mem_image.mpr ⟨(a.2,d.2), Finset.mem_univ _, rfl⟩
  have hK (z : ℤ × ℤ) :
      K z i j = if a.1 = ω ∧ d.1 = ω ∧ p = z then D.densityNorm else 0 := rfl
  simp_rw [hK]
  rw [Finset.sum_eq_single_of_mem p hp]
  · by_cases ha : a.1 = ω <;> by_cases hd : d.1 = ω
    · have hbw : b i * w j = D.phase y p * D.densityNorm := by
        change ((if a.1 = ω then _ else 0) : ℂ) * (if d.1 = ω then _ else 0) = _
        rw [ite_eq_left ha, ite_eq_left hd, D.densityNorm_eq, ← hphase]
        ring
      rw [hbw]
      simp [ha, hd]
    · simp [b, w, referenceLatticeUVPositionProbe, show (dec i).1 = ω from ha,
        show (dec j).1 ≠ ω from hd, dec, ha, hd]
    · simp [b, w, referenceLatticeUVPositionProbe, show (dec i).1 ≠ ω from ha, dec, ha]
    · simp [b, w, referenceLatticeUVPositionProbe, show (dec i).1 ≠ ω from ha, dec, ha]
  · intro z _ hz
    simp [Ne.symm hz]

/-- The half-shifts cancel in a pair of position phases. -/
theorem referenceLatticeUV_rawPhase_pair
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℤ × ℤ) (x : ℝ × ℝ) :
    Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) a x) *
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) b (-x)) =
      referenceLatticeDifferencePhase B (-x) (a.1-b.1, a.2-b.2) := by
  rw [← Complex.exp_add]
  unfold referenceLatticeUVRawPhase referenceLatticeDifferencePhase referenceLatticeModeMomentum
    referenceLatticePeriodicMomentum referenceLatticeMatrixApply referenceDensityModeCoordinate
  congr 1
  simp only [Prod.smul_mk, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
  push_cast
  ring

/-- The position-field product represents the carrier density at the
reflected position in the Fourier convention of the UV probes. -/
theorem referenceLatticeUV_probeProduct_eq_carrierDensity
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    (∑ i, referenceLatticeUVPositionProbe D q ω x i • psiB i) *
      (∑ j, referenceLatticeUVPositionProbe D q ω (-x) j • psiW j) =
      referenceLatticeCarrierDensity D ω (-x) := by
  apply referenceLatticeUV_probeProduct_eq_carrierDensity_of_phase
  intro a b
  exact referenceLatticeUV_rawPhase_pair B a b x

/-- The lifted position-density probe is the actual carrier density,
with the position reflected by the Fourier convention. -/
theorem referenceLatticeUVPositionDensity_eq_carrierDensity
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeUVPositionDensity (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) ω x =
      referenceLatticeCarrierDensity (referenceLatticeDatum χ B hB N) ω (-x) := by
  rw [← referenceLatticeUV_probeProduct_eq_carrierDensity χ B hB N ω x]
  unfold referenceLatticeUVPositionDensity referenceUV_colourLinear
  simp only [Module.Basis.constr_apply_fintype, map_sum, map_smul]
  rfl

/-- A joint cumulant of products of position-density probes is exactly the
corresponding carrier-density cumulant. This allows each interaction vertex
to contain an arbitrary finite number of densities and preserves every
external Grassmann coefficient. -/
theorem referenceLatticeUV_densityProducts_cumulant_coord
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N d n : ℕ) (m : Fin n → ℕ)
    (ω : (i : Fin n) → Fin (m i) → Bool)
    (x : (i : Fin n) → Fin (m i) → ℝ × ℝ)
    (C : Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode
      (referenceLatticeDatum χ B hB N))))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode
        (referenceLatticeDatum χ B hB N)))) ℂ)
    (T : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode
      (referenceLatticeDatum χ B hB N))) →ₗ[ℂ] GaussianExternalAlgebra
        (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N))) d)
    (u : Finset (Fin (2*d))) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (fun i => T ((List.ofFn fun j => referenceLatticeUVPositionDensity D q (ω i j) (x i j)).prod))) =
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (fun i => T ((List.ofFn fun j => referenceLatticeCarrierDensity D (ω i j) (-(x i j))).prod))) := by
  dsimp only
  simp_rw [referenceLatticeUVPositionDensity_eq_carrierDensity]

/-- Densities of distinct chiralities have zero connected free covariance. -/
theorem referenceLatticeUV_carrierDensity_connected_distinct
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (H : ℤ) (ω ω' : Bool) (hω : ω ≠ ω')
    (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let C := referenceLatticeCarrierDiagonalCovariance D (referenceLatticeScalePropagator χ q H)
    let E := gaussianCovarianceFunctional C
    E (referenceLatticeCarrierDensity D ω (-x) * referenceLatticeCarrierDensity D ω' (-y)) -
      E (referenceLatticeCarrierDensity D ω (-x)) *
        E (referenceLatticeCarrierDensity D ω' (-y)) = 0 := by
  dsimp only
  rw [← referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω x,
    ← referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω' y]
  let D := referenceLatticeDatum χ B hB N
  let q := referenceLatticeModeMomentum B
  let C := referenceLatticeCarrierDiagonalCovariance D (referenceLatticeScalePropagator χ q H)
  let A := referenceLatticeUVPositionProbe D q
  let E := gaussianCovarianceFunctional C
  have hK (a b : Bool) (z z' : ℝ × ℝ) :
      (∑ i, ∑ j, A a z i * C i j * A b (-z') j) =
        if a = b then referenceLatticeUVSpatialBand D q
          (referenceLatticeScalePropagator χ q H) a (z-z') else 0 :=
    referenceLatticeUVPositionProbe_contract_chiral D q _ a b z z'
  have hsingle (a : Bool) (z : ℝ × ℝ) :
      E (referenceLatticeUVPositionDensity D q a z) =
        referenceLatticeUVSpatialBand D q (referenceLatticeScalePropagator χ q H) a (z-z) := by
    have h := referenceUV_wick_densityProbes C (fun _ : Fin 1 => A a z)
      (fun _ : Fin 1 => A a (-z))
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, hK, if_true, E,
      referenceLatticeUVPositionDensity] using h
  have htwo : E (referenceLatticeUVPositionDensity D q ω x *
      referenceLatticeUVPositionDensity D q ω' y) =
      referenceLatticeUVSpatialBand D q (referenceLatticeScalePropagator χ q H) ω (x-x) *
      referenceLatticeUVSpatialBand D q (referenceLatticeScalePropagator χ q H) ω' (y-y) := by
    have h := referenceUV_wick_densityProbes C (![A ω x, A ω' y]) (![A ω (-x), A ω' (-y)])
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hK, if_true, if_neg hω, if_neg (Ne.symm hω), mul_zero,
      sub_zero, E, referenceLatticeUVPositionDensity] using h
  change E (referenceLatticeUVPositionDensity D q ω x * referenceLatticeUVPositionDensity D q ω' y) -
    E (referenceLatticeUVPositionDensity D q ω x) * E (referenceLatticeUVPositionDensity D q ω' y) = 0
  rw [htwo, hsingle, hsingle, sub_self]

/-- The projected two-density cumulant on the carrier is the same-chirality
spatial propagator square, and vanishes for opposite chiralities. -/
theorem referenceLatticeUV_carrierDensityCumulant_scalar
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N d : ℕ) (H : ℤ) (ω ω' : Bool) (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q H
    let C := referenceLatticeCarrierDiagonalCovariance D m
    let X : Fin 2 → Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
      ![referenceLatticeCarrierDensity D ω (-x), referenceLatticeCarrierDensity D ω' (-y)]
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution (d := d) 0 (X i))) =
      if ω = ω' then (referenceLatticeUVSpatialBand D q m ω (x-y)) ^ 2 else 0 := by
  dsimp only
  rw [referenceUV_bareTwoSourceCumulant_scalar]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h : ω = ω'
  · subst ω'
    rw [if_pos rfl, ← referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω x,
      ← referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω y]
    exact referenceLatticeUV_connected_positionDensity χ B hB N H ω x y
  · rw [if_neg h]
    exact referenceLatticeUV_carrierDensity_connected_distinct χ B hB N H ω ω' h x y

/-- The integrated scalar cumulant of the actual carrier density is the
Gaussian cutoff-band-square readout. -/
theorem referenceLatticeUV_carrierDensityCumulant_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N d : ℕ) (ω : Bool) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      let D := referenceLatticeDatum χ B hB N
      let q := referenceLatticeModeMomentum B
      let m := referenceLatticeScalePropagator χ q N
      let C := referenceLatticeCarrierDiagonalCovariance D m
      let X : Fin 2 → Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
        ![referenceLatticeCarrierDensity D ω 0, referenceLatticeCarrierDensity D ω (-x)]
      (referenceLatticePeriodizedGaussian B x : ℂ) *
        (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
          (fun i => referenceUV_externalSubstitution (d := d) 0 (X i)))) =
      referenceLatticeGaussianCutoffBandSquare χ B hB ω N := by
  rw [← referenceLatticeUV_positionDensityCumulant_integral χ B hB N d ω]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  dsimp only
  rw [referenceLatticeUVPositionDensity_eq_carrierDensity,
      referenceLatticeUVPositionDensity_eq_carrierDensity]
  simp only [neg_zero]

/-- The Gaussian-weighted connected carrier-density readout at a cutoff. -/
@[expose] noncomputable def referenceLatticeUVCarrierDensityReadout
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (d : ℕ) (ω : Bool) (N : ℕ) : ℂ :=
  ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q N
    let C := referenceLatticeCarrierDiagonalCovariance D m
    let X : Fin 2 → Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
      ![referenceLatticeCarrierDensity D ω 0, referenceLatticeCarrierDensity D ω (-x)]
    (referenceLatticePeriodizedGaussian B x : ℂ) *
      (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution (d := d) 0 (X i)))

/-- An invertible carrier has a strictly negative empty lower cutoff. -/
theorem referenceLatticeUV_exists_negative_vanishing_scale
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ M : ℤ, M < 0 ∧ ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0 := by
  obtain ⟨M, hM, hz⟩ := referenceLattice_exists_vanishing_lower_scale χ B hB
  refine ⟨M - 1, by omega, ?_⟩
  intro k
  have hmono : referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) (M-1) k ≤
      referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k := by
    unfold referenceLatticeScaleCutoff
    apply χ.chi_antitone
    change momentumNorm ((2 : ℝ)^(-M) * (referenceLatticeModeMomentum B k).1,
      (2 : ℝ)^(-M) * (referenceLatticeModeMomentum B k).2) ≤
      momentumNorm ((2 : ℝ)^(-(M-1)) * (referenceLatticeModeMomentum B k).1,
      (2 : ℝ)^(-(M-1)) * (referenceLatticeModeMomentum B k).2)
    rw [momentumNorm_scale _ _ (by positivity), momentumNorm_scale _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (momentumNorm_nonneg _)
  exact le_antisymm (hmono.trans_eq (hz k)) (χ.chi_mem_unitInterval _).1

/-- The carrier readout has a cutoff limit, uniformly in compact shape
families and all dilations at least one. -/
theorem referenceLatticeUVCarrierDensityReadout_uniform_limit
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ (d : ℕ) (ω : Bool), ∃ z : ℂ,
        Tendsto (referenceLatticeUVCarrierDensityReadout χ (t • B) hB d ω) atTop (𝓝 z) ∧
        ‖z - referenceLatticeUVCarrierDensityReadout χ (t • B) hB d ω H‖ ≤ ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeGaussianCutoffBandSquare_uniform_limit χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB d ω
  obtain ⟨M, hM, hz⟩ := referenceLatticeUV_exists_negative_vanishing_scale χ (t • B) hB
  have heq : referenceLatticeUVCarrierDensityReadout χ (t • B) hB d ω =
      referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω := by
    funext N
    exact referenceLatticeUV_carrierDensityCumulant_integral χ (t • B) hB N d ω
  obtain ⟨z, hlim⟩ := referenceLatticeGaussianCutoffBandSquare_tendsto χ K hK hdet
    B hBK t ht hB M hM hz ω
  refine ⟨z, ?_, ?_⟩
  · simpa only [heq] using hlim
  · rw [heq]
    exact htail H hH B hBK t ht hB M hM hz ω z hlim

end TiltedIsing.Impl.RG
