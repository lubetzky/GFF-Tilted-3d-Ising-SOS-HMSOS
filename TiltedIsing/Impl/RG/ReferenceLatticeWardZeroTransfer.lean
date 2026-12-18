-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardNormalization
public import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianWidth
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardAssembly
import Mathlib.Tactic

/-! # Ward zero-transfer coefficients on a general lattice -/

public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The volume-normalized order-`r` coefficient of the connected Ward density series. -/
@[expose] noncomputable def referenceLatticeWardZeroTransferCoefficient
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (r : ℕ) : ℂ :=
  let D := referenceLatticeDatum χ B hB N
  let w := referenceLatticeCarrierWardTwoSourceSeries P D (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).ne'
    (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
    (referenceLatticeZeroTransferSources ω)
  D.volume * coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2)

/-- Finite-cutoff normalization of the Ward zero-transfer coefficient. -/
theorem referenceLatticeWardZeroTransferCoefficient_eq_polarized
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (r : ℕ) :
    referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r =
      (((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) ^ 2 *
        ((((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) ^ 2 *
          (P.wavefunction.val : ℂ) ^ 2) ^ r *
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ B hB N)
          (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) ω r := by
  unfold referenceLatticeWardZeroTransferCoefficient referenceLatticePolarizedZeroTransfer
  dsimp only
  rw [referenceLatticeCarrierWardConnectedSeries_coeff_of_volume P _ _ _ rfl]
  ring

/-- At the square carrier, the Ward two-source series is the existing square series. -/
theorem referenceLatticeCarrierWardTwoSourceSeries_square
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : Fin 2 → ReferenceDensityTorusSource) :
    referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeSquareDatum L hL N)
      (L ^ 2) (pow_ne_zero 2 hL.ne') (gmt20WardPotentialSample P L) J =
        gmt20WardTwoSourceSeries P L hL N J := by
  funext A
  unfold referenceLatticeCarrierWardTwoSourceSeries gmt20WardTwoSourceSeries
  congr 2

/-- The zero-transfer coefficient reduces to the previously defined square coefficient. -/
theorem referenceLatticeWardZeroTransferCoefficient_smul_one_eq
    (P : GMT20WardTorusParameters) {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (ω : Bool) (r : ℕ) :
    referenceLatticeWardZeroTransferCoefficient P referenceLatticeHoneycombProfile
      (L • 1) hB N ω r = gmt20WardTransferCoefficient P L hL N 0 ω r := by
  unfold referenceLatticeWardZeroTransferCoefficient gmt20WardTransferCoefficient
  dsimp only
  simp only [referenceLatticePeriodicMomentum_smul_one_eq_square hL.ne']
  have hv : (fun p => P.adaptedPotentialFourier (referenceLatticeSquarePeriodicMomentum L p)) =
      gmt20WardPotentialSample P L := rfl
  rw [hv, referenceLatticeDatum_smul_one_eq hL hB N]
  have hs := referenceLatticeCarrierWardTwoSourceSeries_square P L hL N
    (referenceLatticeZeroTransferSources ω)
  have hs' : referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeSquareDatum L hL N)
      (referenceLatticeVolume (L • 1)) (referenceLatticeVolume_pos (L • 1) hB).ne'
      (gmt20WardPotentialSample P L) (referenceLatticeZeroTransferSources ω) =
      gmt20WardTwoSourceSeries P L hL N (referenceLatticeZeroTransferSources ω) := by
    have heq {v v' : ℝ} (e : v = v') (h : v ≠ 0) (h' : v' ≠ 0) :
        referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeSquareDatum L hL N)
          v h (gmt20WardPotentialSample P L) (referenceLatticeZeroTransferSources ω) =
        referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeSquareDatum L hL N)
          v' h' (gmt20WardPotentialSample P L) (referenceLatticeZeroTransferSources ω) := by
      subst v'
      rfl
    exact (heq (referenceLatticeVolume_smul_one_eq L) _ _).trans hs
  rw [hs']
  rfl

/-- The Gaussian Ward coefficients have ultraviolet limits with a geometric
bound uniform over a compact family of unit-volume shapes and all areas at least one. -/
theorem referenceLatticeWardZeroTransferCoefficient_gaussianWidth_area_uniform
    (P : GMT20WardTorusParameters) {ρ : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (hρ : 0 < ρ)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (_hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  obtain ⟨C, c, hC, hc, h⟩ := referenceLatticePolarizedZeroTransfer_area_uniform χ K hK hdet hvol
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  let t : ℂ := lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2
  refine ⟨(‖lam ^ 2‖ + 1) * C, (‖t‖ + 1) * c, by positivity, by positivity, ?_⟩
  intro S hS hSdet V hV hB
  let B := Real.sqrt V • S
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  have hv0 : v 0 = 1 := by
    have p0 : referenceLatticePeriodicMomentum B 0 = 0 := by
      ext <;> simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply]
    change P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B 0) = 1
    rw [p0, P.adaptedPotentialFourier_zero]
  obtain ⟨b, hb, hbound⟩ := h S hS hSdet V hV hB v (hP.summable hρ B hB) hv0
  refine ⟨fun ω r => lam ^ 2 * t ^ r * b ω r, ?_, ?_⟩
  · intro ω r
    have ht := (hb ω r).const_mul (lam ^ 2 * t ^ r)
    apply ht.congr
    intro N
    rw [referenceLatticeWardZeroTransferCoefficient_eq_polarized]
  · intro ω r
    change ‖lam ^ 2 * t ^ r * b ω r‖ ≤ (‖lam ^ 2‖ + 1) * C * ((‖t‖ + 1) * c) ^ r
    calc
      ‖lam ^ 2 * t ^ r * b ω r‖ = ‖lam ^ 2‖ * ‖t‖ ^ r * ‖b ω r‖ := by
        simp only [norm_mul, norm_pow]
      _ ≤ (‖lam ^ 2‖ + 1) * (‖t‖ + 1) ^ r * (C * c ^ r) := by
        gcongr
        · linarith
        · linarith
        · exact hbound ω r
      _ = (‖lam ^ 2‖ + 1) * C * ((‖t‖ + 1) * c) ^ r := by rw [mul_pow]; ring

/-- The unit-width instance of the compact-shape zero-transfer bound. -/
theorem referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (_hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  exact referenceLatticeWardZeroTransferCoefficient_gaussianWidth_area_uniform P
    (referenceLatticeWardHasGaussianWidth_one P hP) zero_lt_one χ K hK hdet hvol

end TiltedIsing.Impl.RG

/-!
## Compact-shape Gaussian Ward zero transfer

```lean
theorem referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform
 (P: GMT20WardTorusParameters) (hP: P.adaptedPotential = gmt20GaussianPotential)
 (χ : ReferenceLatticeProfile)
 (K: Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK: IsCompact K)
 (hdet: ∀ B ∈ K, B.det ≠ 0) (hvol: ∀ B ∈ K, referenceLatticeVolume B = 1):
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (_hS: S.det ≠ 0)
 (V: ℝ), 1 ≤ V → ∀ (hB: (Real.sqrt V • S).det ≠ 0),
 ∃ b: Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
 referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
 atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r
```

- : `χ` is the shared admissible profile; `hP` selects the Gaussian potential.
- `K`, `hK`, `hdet`, `hvol` specify the compact admissible unit-volume shape family.
- `C`, `c` precede the shape and area quantifiers; they may depend on `P`, `χ`, and `K`.
- `V ≥ 1`, `B = √V • S`, and `N → ∞` give the area and ultraviolet quantifiers.
- The limits `b` exist at every order and chirality and obey the common geometric bound.
- The coefficient is the normalized connected Ward moment series; its square-instance equality
 with `gmt20WardTransferCoefficient` is proved above. Identification with the interacting
 generating functional on the general carrier remains separate.
-/
