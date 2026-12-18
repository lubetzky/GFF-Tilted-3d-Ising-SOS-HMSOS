-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusSetup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# GMT20's reference model on the dimer torus and the adapted lattice model

§5.4.1 [`sec:infrared-scales`]. The source writes `L₊(q) = ∇D(p⁺)·q`, puts
`Aq = (Re L₊(q), Im L₊(q))` (so `L₊(q) = (Aq)₁ + i(Aq)₂` and `L₋(q) = -conj L₊(q)`), assumes
`Δ = det A > 0` after exchanging flavor labels, and imports GMT20's reference model with the matrix
`𝓜` of GMT20 Eq. (4.1), which satisfies `|𝓜⁻¹q| = |Aq|/√Δ`; with the scalar profile
`χ̄(r) = χ(√Δ r/s₀)` the GMT20 cutoff is `χ̄_h(q) = χ(Aq/s_j)`, `h = -j`, `s_j = s₀2^{-j}`.

GMT20's coefficients are those of `L₊`: `ᾱ¹ = A₀₀`, `β̄¹ = A₀₁`, `ᾱ² = A₁₀`, `β̄² = A₁₁`; GMT20's
symbol is `D̄_ω(q) = ᾱ_ω q₁ + β̄_ω q₂` with `ᾱ_ω = ωᾱ¹ + iᾱ²`, `β̄_ω = ωβ̄¹ + iβ̄²`, so `D̄_ω = L_ω`
(`referenceLatticeGMT20Dispersion_true`, `_false`), and
`𝓜 = Δ^{-1/2} [[β̄¹, β̄²], [-ᾱ¹, -ᾱ²]]` (GMT20 (4.1), read).

This file proves:
* `det 𝓜 = 1`, `|𝓜⁻¹q| = |Aq|/√Δ` and `D̄_ω(q) = √Δ D_ω(𝓜⁻¹q)` (the `√Δ` normalization);
* the cutoff identity `χ̄_{-j}(q) = χ(Aq/s_j)` for every radial `χ` (the scale shift), and the
 transition radii `c₀/2`, `c₀ = 2s₀/√Δ`;
* GMT20's finite reference model on the dimer torus `ℝ²/Pℤ²` (`Γ = Pℤ²`) with the adapted cutoff
 `χ̄_{-j}` is a carrier datum (`referenceLatticeGMT20Datum`), and the reference model on the
 adapted torus `ℝ² / c A^{-T}Γ`, `c = s_j 2^{-N}`, EQUALS it after the explicit field
 normalization (`referenceLatticeDatum_adapted_eq_gmt20`): the same retained modes, the momenta
 `c⁻¹Aq`, the volume factor `c²/Δ`, the multiplier factor `c θ_ω` (`θ_± = ±i`, from
 `D̄_ω(q) = θ_ω D_ω(Aq)`), and the position change `x' = c⁻¹Aᵀx`;
* hence the two chiral determinant functionals agree with source normalization `θ_ω Δ / c`
 (`referenceLatticeTorusChiralPartition_adapted_eq_gmt20`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-! ### Rescaled carrier data -/

/-- Rescale a carrier datum: volume factor `a`, chiral multiplier factors `b ω`, and a linear change
of positions `T`; the modes are kept. -/
noncomputable def referenceLatticeCarrierRescale (D : ReferenceLatticeCarrierDatum) (a : ℂ)
    (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) :
    ReferenceLatticeCarrierDatum where
  modes := D.modes
  modes_finite := D.modes_finite
  volume := a * D.volume
  densityNorm := ((a * D.volume) ^ 2)⁻¹
  multiplier ω k := b ω * D.multiplier ω k
  phase x p := D.phase (T x) p
  volume_ne_zero := mul_ne_zero ha D.volume_ne_zero
  multiplier_ne_zero ω k := mul_ne_zero (hb ω) (D.multiplier_ne_zero ω k)
  densityNorm_eq := rfl

theorem referenceLatticeCarrierCovarianceMatrix_rescale (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (ω : Bool) :
    referenceLatticeCarrierCovarianceMatrix (referenceLatticeCarrierRescale D a b T ha hb) ω =
      (a * b ω) • referenceLatticeCarrierCovarianceMatrix D ω := by
  have hf : (fun i : Fin (Fintype.card (ReferenceLatticeCarrierMode D)) =>
      a * D.volume * (b ω * D.multiplier ω (referenceLatticeCarrierEnumeration D i))) =
      (a * b ω) • (fun i => D.volume * D.multiplier ω (referenceLatticeCarrierEnumeration D i)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  show Matrix.diagonal (fun i : Fin (Fintype.card (ReferenceLatticeCarrierMode D)) =>
      a * D.volume * (b ω * D.multiplier ω (referenceLatticeCarrierEnumeration D i))) =
    (a * b ω) • Matrix.diagonal
      (fun i => D.volume * D.multiplier ω (referenceLatticeCarrierEnumeration D i))
  rw [hf, Matrix.diagonal_smul]

theorem referenceLatticeCarrierMultiplicationMatrix_rescale (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0)
    (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierMultiplicationMatrix (referenceLatticeCarrierRescale D a b T ha hb)
        aHat =
      (a ^ 2)⁻¹ • referenceLatticeCarrierMultiplicationMatrix D aHat := by
  show (fun i j : Fin (Fintype.card (ReferenceLatticeCarrierMode D)) =>
      ((a * D.volume) ^ 2)⁻¹ * aHat ((referenceLatticeCarrierEnumeration D i).1 -
        (referenceLatticeCarrierEnumeration D j).1) :
      Matrix (Fin (Fintype.card (ReferenceLatticeCarrierMode D)))
        (Fin (Fintype.card (ReferenceLatticeCarrierMode D))) ℂ) =
    (a ^ 2)⁻¹ • referenceLatticeCarrierMultiplicationMatrix D aHat
  ext i j
  simp only [Matrix.smul_apply, referenceLatticeCarrierMultiplicationMatrix, smul_eq_mul]
  rw [D.densityNorm_eq, mul_pow, mul_inv]
  ring

theorem referenceLatticeCarrierMultiplicationMatrix_smul (D : ReferenceLatticeCarrierDatum)
    (c : ℂ) (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierMultiplicationMatrix D (c • aHat) =
      c • referenceLatticeCarrierMultiplicationMatrix D aHat := by
  ext i j
  simp only [referenceLatticeCarrierMultiplicationMatrix, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Rescaling the datum rescales the density source of the chiral determinant by `b ω / a`. -/
theorem referenceLatticeCarrierChiralPartition_rescale (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (ω : Bool)
    (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierChiralPartition (referenceLatticeCarrierRescale D a b T ha hb) ω aHat =
      referenceLatticeCarrierChiralPartition D ω ((b ω / a) • aHat) := by
  have h1 := referenceLatticeCarrierChiralPartition_eq_det
    (referenceLatticeCarrierRescale D a b T ha hb) ω aHat
  rw [referenceLatticeCarrierCovarianceMatrix_rescale,
    referenceLatticeCarrierMultiplicationMatrix_rescale] at h1
  rw [h1, referenceLatticeCarrierChiralPartition_eq_det,
    referenceLatticeCarrierMultiplicationMatrix_smul]
  have hc : (a * b ω) * (a ^ 2)⁻¹ = b ω / a := by
    field_simp
  have h2 : (a * b ω) • referenceLatticeCarrierCovarianceMatrix D ω *
      ((a ^ 2)⁻¹ • referenceLatticeCarrierMultiplicationMatrix D aHat) =
      referenceLatticeCarrierCovarianceMatrix D ω *
        ((b ω / a) • referenceLatticeCarrierMultiplicationMatrix D aHat) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hc]
  exact congrArg (fun M => Matrix.det (1 - M)) h2

/-! ### GMT20's matrix and symbol -/

/-- GMT20 Eq. (4.1): `𝓜 = Δ^{-1/2} [[β̄¹, β̄²], [-ᾱ¹, -ᾱ²]]`, with `ᾱ¹ = A₀₀`, `β̄¹ = A₀₁`,
`ᾱ² = A₁₀`, `β̄² = A₁₁` and `Δ = det A`. -/
noncomputable def referenceLatticeGMT20Matrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt A.det)⁻¹ • !![A 0 1, A 1 1; -A 0 0, -A 1 0]

/-- The complex coordinate `v₁ + i v₂` of a pair. -/
noncomputable def referenceLatticeComplex (v : ℝ × ℝ) : ℂ :=
  (v.1 : ℂ) + Complex.I * (v.2 : ℂ)

/-- GMT20's chiral symbol `D̄_ω(q) = ᾱ_ω q₁ + β̄_ω q₂`, `ᾱ_ω = ωᾱ¹ + iᾱ²`, `β̄_ω = ωβ̄¹ + iβ̄²`,
with `ω = true` the `+` flavor. -/
noncomputable def referenceLatticeGMT20Dispersion (A : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool)
    (q : ℝ × ℝ) : ℂ :=
  (((if ω then A 0 0 else -A 0 0 : ℝ) : ℂ) + Complex.I * (A 1 0 : ℂ)) * (q.1 : ℂ) +
    (((if ω then A 0 1 else -A 0 1 : ℝ) : ℂ) + Complex.I * (A 1 1 : ℂ)) * (q.2 : ℂ)

/-- The unit phase `θ_+ = i`, `θ_- = -i` relating GMT20's symbol to the isotropic one. -/
noncomputable def referenceLatticeGMT20ChiralPhase (ω : Bool) : ℂ :=
  if ω then Complex.I else -Complex.I

theorem referenceLatticeGMT20ChiralPhase_ne_zero (ω : Bool) : referenceLatticeGMT20ChiralPhase ω ≠ 0 := by
  cases ω <;> simp [referenceLatticeGMT20ChiralPhase]

/-- `det 𝓜 = 1` (GMT20 (4.1)). -/
theorem referenceLatticeGMT20Matrix_det {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det) :
    (referenceLatticeGMT20Matrix A).det = 1 := by
  have hs : Real.sqrt A.det ^ 2 = A.det := Real.sq_sqrt hA.le
  have hs0 : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  rw [referenceLatticeGMT20Matrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of,
    inv_pow, hs]
  rw [Matrix.det_fin_two] at hA ⊢
  field_simp
  ring

/-- The inverse of GMT20's matrix: `𝓜⁻¹ = Δ^{-1/2} [[-ᾱ², -β̄²], [ᾱ¹, β̄¹]]`. -/
theorem referenceLatticeGMT20Matrix_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det) :
    (referenceLatticeGMT20Matrix A)⁻¹ =
      (Real.sqrt A.det)⁻¹ • !![-A 1 0, -A 1 1; A 0 0, A 0 1] := by
  have hs : Real.sqrt A.det * Real.sqrt A.det = A.det := Real.mul_self_sqrt hA.le
  have hs0 : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hprod : !![-A 1 0, -A 1 1; A 0 0, A 0 1] * !![A 0 1, A 1 1; -A 0 0, -A 1 0] =
      A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, Matrix.det_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hc : (Real.sqrt A.det)⁻¹ * (Real.sqrt A.det)⁻¹ * A.det = 1 := by
    calc (Real.sqrt A.det)⁻¹ * (Real.sqrt A.det)⁻¹ * A.det =
        (Real.sqrt A.det)⁻¹ * (Real.sqrt A.det)⁻¹ * (Real.sqrt A.det * Real.sqrt A.det) := by
          rw [hs]
      _ = 1 := by field_simp
  apply Matrix.inv_eq_left_inv
  rw [referenceLatticeGMT20Matrix, smul_mul_smul_comm, hprod, smul_smul, hc, one_smul]

/-- The action of `𝓜⁻¹`: `𝓜⁻¹q = Δ^{-1/2}(-(Aq)₂, (Aq)₁)`. -/
theorem referenceLatticeGMT20Matrix_inv_apply {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (q : ℝ × ℝ) :
    referenceLatticeMatrixApply (referenceLatticeGMT20Matrix A)⁻¹ q =
      (Real.sqrt A.det)⁻¹ •
        (-(referenceLatticeMatrixApply A q).2, (referenceLatticeMatrixApply A q).1) := by
  rw [referenceLatticeGMT20Matrix_inv hA, referenceLatticeMatrixApply_smul_matrix]
  congr 1
  simp only [referenceLatticeMatrixApply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ext <;> ring

theorem referenceLattice_momentumNorm_smul {t : ℝ} (ht : 0 < t) (v : ℝ × ℝ) :
    momentumNorm (t • v) = t * momentumNorm v :=
  momentumNorm_scale v t ht

/-- **Source §5.4.1 [`sec:infrared-scales`]:** `|𝓜⁻¹q| = |Aq|/√Δ`. -/
theorem referenceLatticeGMT20Matrix_inv_norm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (q : ℝ × ℝ) :
    momentumNorm (referenceLatticeMatrixApply (referenceLatticeGMT20Matrix A)⁻¹ q) =
      momentumNorm (referenceLatticeMatrixApply A q) / Real.sqrt A.det := by
  rw [referenceLatticeGMT20Matrix_inv_apply hA,
    referenceLattice_momentumNorm_smul (inv_pos.mpr (Real.sqrt_pos.mpr hA)), div_eq_inv_mul]
  congr 1
  simp only [momentumNorm]
  congr 1
  ring

/-- **GMT20's symbol is isotropic in the `𝓜` frame (the `√Δ` normalization):**
`D̄_ω(q) = √Δ · D_ω(𝓜⁻¹q)`. -/
theorem referenceLatticeGMT20Dispersion_eq_sqrt_mul {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) (ω : Bool) (q : ℝ × ℝ) :
    referenceLatticeGMT20Dispersion A ω q =
      (Real.sqrt A.det : ℂ) * referenceDensityDiracDispersion ω
        (referenceLatticeComplex
          (referenceLatticeMatrixApply (referenceLatticeGMT20Matrix A)⁻¹ q)) := by
  have hs0 : (Real.sqrt A.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  rw [referenceLatticeGMT20Matrix_inv_apply hA]
  cases ω <;>
    simp [referenceLatticeGMT20Dispersion, referenceDensityDiracDispersion,
      referenceLatticeComplex, referenceLatticeMatrixApply, Complex.ext_iff] <;>
    constructor <;> field_simp <;> ring

/-- `D̄_+ = L_+`: GMT20's `+` symbol is `(Aq)₁ + i(Aq)₂` (source §5.4.1 [`sec:infrared-scales`]). -/
theorem referenceLatticeGMT20Dispersion_true (A : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) :
    referenceLatticeGMT20Dispersion A true q =
      referenceLatticeComplex (referenceLatticeMatrixApply A q) := by
  simp only [referenceLatticeGMT20Dispersion, referenceLatticeComplex, referenceLatticeMatrixApply,
    ite_true]
  push_cast
  ring

/-- `D̄_- = -conj D̄_+ = L_-` (source §5.4.1 [`sec:infrared-scales`]). -/
theorem referenceLatticeGMT20Dispersion_false (A : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) :
    referenceLatticeGMT20Dispersion A false q =
      -(starRingEnd ℂ) (referenceLatticeGMT20Dispersion A true q) := by
  apply Complex.ext <;>
    simp [referenceLatticeGMT20Dispersion] <;> ring

/-- GMT20's symbol and the isotropic symbol in the `A` frame differ by the unit phase:
`D̄_ω(q) = θ_ω D_ω(Aq)`. -/
theorem referenceLatticeGMT20Dispersion_eq_phase_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool)
    (q : ℝ × ℝ) :
    referenceLatticeGMT20Dispersion A ω q =
      referenceLatticeGMT20ChiralPhase ω *
        referenceDensityDiracDispersion ω
          (referenceLatticeComplex (referenceLatticeMatrixApply A q)) := by
  cases ω <;>
    apply Complex.ext <;>
    simp [referenceLatticeGMT20Dispersion, referenceLatticeGMT20ChiralPhase,
      referenceDensityDiracDispersion, referenceLatticeComplex, referenceLatticeMatrixApply] <;>
    ring

/-- GMT20's symbol vanishes only at `q = 0`. -/
theorem referenceLatticeGMT20Dispersion_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (ω : Bool) {q : ℝ × ℝ} (hq : q ≠ 0) : referenceLatticeGMT20Dispersion A ω q ≠ 0 := by
  intro h0
  rw [referenceLatticeGMT20Dispersion_eq_phase_mul] at h0
  have hD := (mul_eq_zero.mp h0).resolve_left (referenceLatticeGMT20ChiralPhase_ne_zero ω)
  have hre := congrArg Complex.re hD
  have him := congrArg Complex.im hD
  have h1 : (referenceLatticeMatrixApply A q).1 = 0 := by
    cases ω <;> simpa [referenceDensityDiracDispersion, referenceLatticeComplex] using him
  have h2 : (referenceLatticeMatrixApply A q).2 = 0 := by
    cases ω <;> simp [referenceDensityDiracDispersion, referenceLatticeComplex] at hre <;>
      linarith
  have hzero : referenceLatticeMatrixApply A q = 0 := Prod.ext h1 h2
  have hback := congrArg (referenceLatticeMatrixApply A⁻¹) hzero
  rw [referenceLatticeMatrixApply_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
    referenceLatticeMatrixApply_one] at hback
  apply hq
  rw [hback]
  simp [referenceLatticeMatrixApply]

/-! ### The adapted cutoff -/

/-- GMT20 (6.6): `χ̄_h(q) = χ̄₀(2^{-h}q)` with `χ̄₀(q) = χ̄(|𝓜⁻¹q|)`. -/
noncomputable def referenceLatticeGMT20Cutoff (A : Matrix (Fin 2) (Fin 2) ℝ) (χbar : ℝ → ℝ)
    (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  χbar (momentumNorm (referenceLatticeMatrixApply (referenceLatticeGMT20Matrix A)⁻¹
    ((2 : ℝ) ^ (-h) • q)))

/-- The source's scalar profile (§5.4.1 [`sec:infrared-scales`]): `χ̄(r) = χ(√Δ r / s₀)`. -/
noncomputable def referenceLatticeGMT20Profile (A : Matrix (Fin 2) (Fin 2) ℝ)
    (χ : ℝ × ℝ → ℝ) (s₀ : ℝ) (r : ℝ) : ℝ :=
  χ (Real.sqrt A.det * r / s₀, 0)

private theorem referenceLattice_momentumNorm_pair_zero (r : ℝ) : momentumNorm (r, 0) = |r| := by
  simp [momentumNorm, Real.sqrt_sq_eq_abs]

/-- **Source §5.4.1 [`sec:infrared-scales`] (the scale shift):** with `χ̄(r) = χ(√Δ r/s₀)` and a radial `χ`,
`χ̄_{-j}(q) = χ(Aq/s_j)`, `s_j = s₀ 2^{-j}`. -/
theorem referenceLatticeGMT20Cutoff_sourceProfile {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) (χ : ℝ × ℝ → ℝ)
    (hχ : ∀ q r, momentumNorm q = momentumNorm r → χ q = χ r) {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ)
    (q : ℝ × ℝ) :
    referenceLatticeGMT20Cutoff A (referenceLatticeGMT20Profile A χ s₀) (-j) q =
      χ ((s₀ * (2 : ℝ) ^ (-j))⁻¹ • referenceLatticeMatrixApply A q) := by
  have hsq : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hsj : 0 < (s₀ * (2 : ℝ) ^ (-j))⁻¹ := by positivity
  unfold referenceLatticeGMT20Cutoff referenceLatticeGMT20Profile
  apply hχ
  rw [referenceLattice_momentumNorm_pair_zero, neg_neg, referenceLatticeMatrixApply_smul,
    referenceLattice_momentumNorm_smul h2, referenceLatticeGMT20Matrix_inv_norm hA,
    referenceLattice_momentumNorm_smul hsj,
    abs_of_nonneg (div_nonneg (mul_nonneg hsq.le (mul_nonneg h2.le
      (div_nonneg (momentumNorm_nonneg _) hsq.le))) hs.le), zpow_neg, mul_inv, inv_inv]
  field_simp

/-- The source profile is one through the inner transition radius `c₀/2 = s₀/√Δ` (§5.4.1 [`sec:infrared-scales`]). -/
theorem referenceLatticeGMT20Profile_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (χ : ℝ × ℝ → ℝ) (hχ : ∀ q, momentumNorm q ≤ 1 → χ q = 1) {s₀ : ℝ} (hs : 0 < s₀) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ s₀ / Real.sqrt A.det) :
    referenceLatticeGMT20Profile A χ s₀ r = 1 := by
  have hsq : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA
  apply hχ
  rw [referenceLattice_momentumNorm_pair_zero,
    abs_of_nonneg (div_nonneg (mul_nonneg hsq.le hr) hs.le), div_le_one hs]
  rw [le_div_iff₀ hsq] at hr'
  linarith

/-- The source profile vanishes from the outer transition radius `c₀ = 2s₀/√Δ` on (§5.4.1 [`sec:infrared-scales`]). -/
theorem referenceLatticeGMT20Profile_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (χ : ℝ × ℝ → ℝ) (hχ : ∀ q, 2 ≤ momentumNorm q → χ q = 0) {s₀ : ℝ} (hs : 0 < s₀) {r : ℝ}
    (hr : 2 * s₀ / Real.sqrt A.det ≤ r) :
    referenceLatticeGMT20Profile A χ s₀ r = 0 := by
  have hsq : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA
  have hr0 : 0 ≤ r := le_trans (div_nonneg (by linarith) hsq.le) hr
  apply hχ
  rw [referenceLattice_momentumNorm_pair_zero,
    abs_of_nonneg (div_nonneg (mul_nonneg hsq.le hr0) hs.le), le_div_iff₀ hs]
  rw [div_le_iff₀ hsq] at hr
  linarith

/-! ### The adapted torus `ℝ² / c A^{-T}Γ` -/

/-- The adapted scale `c = s_j 2^{-N}`, `s_j = s₀ 2^{-j}`: at ultraviolet index `N` the radial
cutoff of the lattice model is the GMT20 cutoff `χ̄_{-j}` (the scale shift). -/
noncomputable def referenceLatticeAdaptedScale (s₀ : ℝ) (j : ℤ) (N : ℕ) : ℝ :=
  s₀ * (2 : ℝ) ^ (-j) / (2 : ℝ) ^ N

theorem referenceLatticeAdaptedScale_pos {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ) (N : ℕ) :
    0 < referenceLatticeAdaptedScale s₀ j N :=
  div_pos (mul_pos hs (zpow_pos (by norm_num) _)) (pow_pos (by norm_num) _)

/-- The period matrix `c A^{-T} P` of the adapted torus `ℝ² / c A^{-T}Γ`, `Γ = Pℤ²`. -/
noncomputable def referenceLatticeAdaptedPeriodMatrix (A P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  c • ((A⁻¹).transpose * P)

theorem referenceLatticeAdaptedPeriodMatrix_det {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (c : ℝ) :
    (referenceLatticeAdaptedPeriodMatrix A P c).det = c ^ 2 / A.det * P.det := by
  rw [referenceLatticeAdaptedPeriodMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp

theorem referenceLatticeAdaptedPeriodMatrix_det_ne_zero {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (referenceLatticeAdaptedPeriodMatrix A P c).det ≠ 0 := by
  rw [referenceLatticeAdaptedPeriodMatrix_det hA]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hc) hA) hP

/-- The area of the adapted torus: `|det(c A^{-T}P)| = (c²/Δ)|det P|`. -/
theorem referenceLatticeVolume_adapted {A P : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (c : ℝ) :
    referenceLatticeVolume (referenceLatticeAdaptedPeriodMatrix A P c) =
      c ^ 2 / A.det * referenceLatticeVolume P := by
  rw [referenceLatticeVolume, referenceLatticeAdaptedPeriodMatrix_det hA.ne', abs_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg c) hA.le), referenceLatticeVolume]

/-- The dual of the adapted period matrix: `(c A^{-T}P)^{-T} = c⁻¹ A P^{-T}`. -/
theorem referenceLatticeAdaptedPeriodMatrix_inv_transpose {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ((referenceLatticeAdaptedPeriodMatrix A P c)⁻¹).transpose = c⁻¹ • (A * (P⁻¹).transpose) := by
  have hinv : (referenceLatticeAdaptedPeriodMatrix A P c)⁻¹ = c⁻¹ • (P⁻¹ * A.transpose) := by
    apply Matrix.inv_eq_left_inv
    rw [referenceLatticeAdaptedPeriodMatrix, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
      referenceLattice_transpose_mul_inv_transpose A hA, Matrix.one_mul,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)]
  rw [hinv, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem referenceLatticeAdaptedPeriodMatrix_dual_apply {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (v : ℝ × ℝ) :
    referenceLatticeMatrixApply ((referenceLatticeAdaptedPeriodMatrix A P c)⁻¹).transpose v =
      c⁻¹ • referenceLatticeMatrixApply A (referenceLatticeMatrixApply (P⁻¹).transpose v) := by
  rw [referenceLatticeAdaptedPeriodMatrix_inv_transpose hA hP hc,
    referenceLatticeMatrixApply_smul_matrix, ← referenceLatticeMatrixApply_mul]

/-- The adapted torus momenta are the adapted images of the dimer torus momenta:
`q^{adapted}_k = c⁻¹ A q_k`. -/
theorem referenceLatticeModeMomentum_adapted {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (k : ℤ × ℤ) :
    referenceLatticeModeMomentum (referenceLatticeAdaptedPeriodMatrix A P c) k =
      c⁻¹ • referenceLatticeMatrixApply A (referenceLatticeModeMomentum P k) := by
  rw [referenceLatticeModeMomentum, referenceLatticeModeMomentum,
    referenceLatticeAdaptedPeriodMatrix_dual_apply hA hP hc, referenceLatticeMatrixApply_smul,
    smul_comm]

theorem referenceLatticePeriodicMomentum_adapted {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hP : P.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (p : ℤ × ℤ) :
    referenceLatticePeriodicMomentum (referenceLatticeAdaptedPeriodMatrix A P c) p =
      c⁻¹ • referenceLatticeMatrixApply A (referenceLatticePeriodicMomentum P p) := by
  rw [referenceLatticePeriodicMomentum, referenceLatticePeriodicMomentum,
    referenceLatticeAdaptedPeriodMatrix_dual_apply hA hP hc, referenceLatticeMatrixApply_smul,
    smul_comm]

theorem referenceLatticeModeMomentum_ne_zero {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0)
    (k : ℤ × ℤ) : referenceLatticeModeMomentum P k ≠ 0 := by
  intro h0
  apply referenceLatticeTorusMomentum_ne_zero P hP k
  rw [referenceLatticeTorusMomentum, h0]
  simp

/-! ### GMT20's reference model on the dimer torus -/

/-- The source's adapted cutoff at the dimer mode `k`: `χ̄_{-j}(q_k)` with `χ̄(r) = χ(√Δ r/s₀)` and
`χ` the admissible radial profile (the same `χ` as the reference model). -/
noncomputable def referenceLatticeGMT20ModeCutoff (χ : ReferenceLatticeProfile)
    (A P : Matrix (Fin 2) (Fin 2) ℝ) (s₀ : ℝ) (j : ℤ) (k : ℤ × ℤ) : ℝ :=
  referenceLatticeGMT20Cutoff A (referenceLatticeGMT20Profile A χ.chi s₀) (-j)
    (referenceLatticeModeMomentum P k)

/-- The dimer modes retained by the adapted cutoff. -/
def referenceLatticeGMT20ModeSet (χ : ReferenceLatticeProfile) (A P : Matrix (Fin 2) (Fin 2) ℝ)
    (s₀ : ℝ) (j : ℤ) : Set (ℤ × ℤ) :=
  {k | referenceLatticeGMT20ModeCutoff χ A P s₀ j k ≠ 0}

/-- **One and the same cutoff on the two sides (§5.4.1 [`sec:infrared-scales`]).** At `c = s_j 2^{-N}` the radial
cutoff of the reference model on the adapted torus is GMT20's adapted cutoff `χ̄_{-j}` at every
dimer mode. -/
theorem referenceLatticeCutoffMultiplier_adapted (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ) (N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ
        (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)) N k =
      referenceLatticeGMT20ModeCutoff χ A P s₀ j k := by
  have hc := referenceLatticeAdaptedScale_pos hs j N
  rw [referenceLatticeCutoffMultiplier, referenceLatticeModeMomentum_adapted hA.ne' hP hc.ne',
    referenceLatticeGMT20ModeCutoff,
    referenceLatticeGMT20Cutoff_sourceProfile hA χ.chi χ.chi_radial hs, smul_smul]
  congr 2
  simp only [referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
    referenceLatticeAdaptedScale]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-j) := zpow_pos (by norm_num) _
  field_simp

theorem referenceLatticeGMT20ModeSet_eq (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ) (N : ℕ) :
    referenceLatticeRetainedModeSet χ
        (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)) N =
      referenceLatticeGMT20ModeSet χ A P s₀ j := by
  ext k
  simp only [referenceLatticeRetainedModeSet, referenceLatticeGMT20ModeSet, Set.mem_ofPred_eq,
    referenceLatticeCutoffMultiplier_adapted χ hA hP hs j N k]

theorem referenceLatticeGMT20ModeSet_finite (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det)
    (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ) :
    (referenceLatticeGMT20ModeSet χ A P s₀ j).Finite := by
  rw [← referenceLatticeGMT20ModeSet_eq χ hA hP hs j 0]
  exact referenceLatticeRetainedModeSet_finite χ _
    (referenceLatticeAdaptedPeriodMatrix_det_ne_zero hA.ne' hP
      (referenceLatticeAdaptedScale_pos hs j 0).ne') 0

/-- GMT20's finite reference model on the dimer torus `ℝ² / Pℤ²` with the adapted cutoff
`χ̄_{-j}` and GMT20's symbol `D̄_ω`: Fourier-generator covariance `|det P| χ̄_{-j}(q_k)/D̄_ω(q_k)`
(GMT20 (4.7) with `Z = 1` and the cutoff of §5.4.1 [`sec:infrared-scales`]), density normalization `|det P|⁻²`, phases on
`ℝ² / Pℤ²`. -/
noncomputable def referenceLatticeGMT20Datum (χ : ReferenceLatticeProfile)
    (A P : Matrix (Fin 2) (Fin 2) ℝ) (hA : 0 < A.det)
    (hP : P.det ≠ 0) (s₀ : ℝ) (hs : 0 < s₀) (j : ℤ) : ReferenceLatticeCarrierDatum where
  modes := referenceLatticeGMT20ModeSet χ A P s₀ j
  modes_finite := referenceLatticeGMT20ModeSet_finite χ hA hP hs j
  volume := (referenceLatticeVolume P : ℂ)
  densityNorm := ((referenceLatticeVolume P : ℂ) ^ 2)⁻¹
  multiplier ω k := (referenceLatticeGMT20ModeCutoff χ A P s₀ j k.1 : ℂ) /
    referenceLatticeGMT20Dispersion A ω (referenceLatticeModeMomentum P k.1)
  phase := referenceLatticeDifferencePhase P
  volume_ne_zero := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos P hP).ne'
  multiplier_ne_zero ω k := div_ne_zero (Complex.ofReal_ne_zero.mpr k.2)
    (referenceLatticeGMT20Dispersion_ne_zero hA.ne' ω (referenceLatticeModeMomentum_ne_zero hP _))
  densityNorm_eq := rfl

/-- The isotropic symbol is real-homogeneous: `D_ω(r z) = r D_ω(z)` for real `r`. -/
theorem referenceDensityDiracDispersion_real_mul (ω : Bool) (r : ℝ) (z : ℂ) :
    referenceDensityDiracDispersion ω ((r : ℂ) * z) = r * referenceDensityDiracDispersion ω z := by
  cases ω <;> apply Complex.ext <;>
    simp [referenceDensityDiracDispersion]

theorem referenceLatticeComplex_smul (r : ℝ) (v : ℝ × ℝ) :
    referenceLatticeComplex (r • v) = (r : ℂ) * referenceLatticeComplex v := by
  simp only [referenceLatticeComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-! ### The bridge to the source's form (§5.4.1 [`sec:infrared-scales`])

Source, §5.4.1 [`sec:infrared-scales`]: "Take `Aq=(Re L_+(q), Im L_+(q))` … To identify this cutoff with [GMT20, Eq. (6.6)], label the zeros so that `Δ=det A>0`.
Their matrix then satisfies `|𝓜^{-1}q|=|Aq|/√Δ`, so we take their scalar profile to be `χ̄(r)=χ(√Δ r/s_0)`."

Lean statements (all `∀` over the displayed data, no existential constants):
* `referenceLatticeGMT20Matrix_det (hA: 0 < A.det): det 𝓜 = 1` (GMT20 (4.1)).
* `referenceLatticeGMT20Matrix_inv_norm (hA) (q): |𝓜⁻¹q| = |Aq| / √(det A)` (§5.4.1 [`sec:infrared-scales`]).
* `referenceLatticeGMT20Dispersion_eq_sqrt_mul (hA) (ω) (q): D̄_ω(q) = √Δ · D_ω(𝓜⁻¹q)`;
 `referenceLatticeGMT20Dispersion_eq_phase_mul: D̄_ω(q) = θ_ω D_ω(Aq)`.
* `referenceLatticeGMT20Cutoff_sourceProfile (hA) (χ) (hχ : radial) (hs: 0 < s₀) (j) (q):
 χ̄_{-j}(q) = χ((s₀ 2^{-j})⁻¹ • Aq)` with `χ̄ = referenceLatticeGMT20Profile A χ s₀`
 (§5.4.1 [`sec:infrared-scales`]; `s_j = s₀2^{-j}` as at §5.4.1 [`sec:infrared-scales`], `h = -j`).
* `referenceLatticeGMT20Profile_eq_one`, `_eq_zero`: radii `s₀/√Δ = c₀/2` and `2s₀/√Δ = c₀`
 (§5.4.1 [`sec:infrared-scales`]), from `χ = 1` on the unit ball and `χ = 0` outside radius two (§5.4.1 [`sec:infrared-scales`]).
* `referenceLatticeCutoffMultiplier_adapted (hA) (hP) (hs) (j) (N) (k)`: on the adapted torus
 `ℝ² / c A^{-T}Pℤ²`, `c = s_j 2^{-N}`, the radial cutoff at mode `k` and ultraviolet index `N`
 equals `χ̄_{-j}(q_k)`, `q_k = 2πP^{-T}(k+½)` the dimer-torus momentum (§5.4.1 [`sec:infrared-scales`]).
* `referenceLatticeDatum_adapted_eq_gmt20 (hA) (hP) (hs) (j) (N) (hB)`: the carrier datum of the
 adapted-torus model equals GMT20's dimer-torus datum rescaled by volume factor `c²/Δ`, chiral
 multiplier factor `c θ_ω`, position change `x' = c⁻¹Aᵀx`.
* `referenceLatticeTorusChiralPartition_adapted_eq_gmt20`: the chiral determinant functionals agree
 with density source factor `θ_ω Δ / c`.

Premises and where they are discharged. `0 < A.det` is the source's own normalization
("label the zeros so that `Δ=det A>0`", §5.4.1 [`sec:infrared-scales`]).
`P.det ≠ 0`: `Γ = Pℤ²` is the full-rank period lattice of the dimer torus `ℤ²/Γ` (for `Γ ≤ ℤ²` of
finite index, `P` has integer entries). `0 < s₀` is the source's initial scale. Radiality of `χ`
is the source's hypothesis on `χ` (§5.4.1 [`sec:infrared-scales`]). In the datum and the bridge, `χ` is ONE admissible
profile (`ReferenceLatticeProfile`), the same on both sides; no statement compares two
profiles. `hB` is a proof argument
for the adapted period matrix, discharged by `referenceLatticeAdaptedPeriodMatrix_det_ne_zero`.

Identification used (not a premise): GMT20's coefficients are those of `L₊`,
`ᾱ¹ = A₀₀, β̄¹ = A₀₁, ᾱ² = A₁₀, β̄² = A₁₁`; then `D̄₊ = L₊` and `D̄₋ = -conj L₊ = L₋`
(`referenceLatticeGMT20Dispersion_true`, `_false`), which is the reading under which the source's
`|𝓜^{-1}q| = |Aq|/√Δ` holds.

Normalizations: GMT20's datum has `Z = 1` and Fourier-generator normalization `|det P|`. The
adapted-torus model has isotropic symbol `D_ω(p) = -ip₁ + ωp₂` and radial cutoff at `2^N`; the
two models differ exactly by the constants above. NOT claimed here: the identity of the
interacting partition functionals (it needs a Grassmann field-scaling lemma).
-/

/-- **The bridge (§5.4.1 [`sec:infrared-scales`]).** The reference model on the adapted torus `ℝ² / c A^{-T}Γ`,
`c = s_j 2^{-N}`, at ultraviolet index `N` is GMT20's model on the dimer torus `ℝ² / Γ` with the
matrix `𝓜` and the adapted cutoff `χ̄_{-j} = χ(A·/s_j)`, after the explicit normalization: volume
factor `c²/Δ`, chiral multiplier factor `c θ_ω` (`D̄_ω(q) = θ_ω D_ω(Aq)`), positions
`x' = c⁻¹Aᵀx`. -/
theorem referenceLatticeDatum_adapted_eq_gmt20 (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀) (j : ℤ) (N : ℕ)
    (hB : (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)).det ≠ 0) :
    referenceLatticeDatum χ
        (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)) hB N =
      referenceLatticeCarrierRescale (referenceLatticeGMT20Datum χ A P hA hP s₀ hs j)
        (((referenceLatticeAdaptedScale s₀ j N ^ 2 / A.det : ℝ) : ℂ))
        (fun ω => (referenceLatticeAdaptedScale s₀ j N : ℂ) * referenceLatticeGMT20ChiralPhase ω)
        (fun x => (referenceLatticeAdaptedScale s₀ j N)⁻¹ •
          referenceLatticeMatrixApply A.transpose x)
        (Complex.ofReal_ne_zero.mpr (div_ne_zero
          (pow_ne_zero 2 (referenceLatticeAdaptedScale_pos hs j N).ne') hA.ne'))
        (fun ω => mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (referenceLatticeAdaptedScale_pos hs j N).ne')
          (referenceLatticeGMT20ChiralPhase_ne_zero ω)) := by
  set c := referenceLatticeAdaptedScale s₀ j N with hcdef
  have hc : 0 < c := referenceLatticeAdaptedScale_pos hs j N
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hvol : ((referenceLatticeVolume (referenceLatticeAdaptedPeriodMatrix A P c) : ℝ) : ℂ) =
      ((c ^ 2 / A.det : ℝ) : ℂ) * (referenceLatticeVolume P : ℂ) := by
    rw [referenceLatticeVolume_adapted hA, Complex.ofReal_mul]
  apply referenceLatticeCarrierDatum_ext
  · exact referenceLatticeGMT20ModeSet_eq χ hA hP hs j N
  · exact hvol
  · change ((((referenceLatticeVolume (referenceLatticeAdaptedPeriodMatrix A P c) : ℝ) : ℂ)) ^ 2)⁻¹ =
      ((((c ^ 2 / A.det : ℝ) : ℂ) * (referenceLatticeVolume P : ℂ)) ^ 2)⁻¹
    rw [hvol]
  · intro ω k h h'
    change
      (referenceLatticeCutoffMultiplier χ (referenceLatticeAdaptedPeriodMatrix A P c) N k : ℂ) /
        referenceDensityDiracDispersion ω
          (referenceLatticeTorusMomentum (referenceLatticeAdaptedPeriodMatrix A P c) k) =
      ((c : ℂ) * referenceLatticeGMT20ChiralPhase ω) *
        ((referenceLatticeGMT20ModeCutoff χ A P s₀ j k : ℂ) /
          referenceLatticeGMT20Dispersion A ω (referenceLatticeModeMomentum P k))
    have hX : referenceDensityDiracDispersion ω (referenceLatticeComplex
        (referenceLatticeMatrixApply A (referenceLatticeModeMomentum P k))) ≠ 0 := by
      intro hX
      apply referenceLatticeGMT20Dispersion_ne_zero hA.ne' ω
        (referenceLatticeModeMomentum_ne_zero hP k)
      rw [referenceLatticeGMT20Dispersion_eq_phase_mul, hX, mul_zero]
    have hθ := referenceLatticeGMT20ChiralPhase_ne_zero ω
    rw [referenceLatticeCutoffMultiplier_adapted χ hA hP hs j N k,
      referenceLatticeGMT20Dispersion_eq_phase_mul,
      show referenceLatticeTorusMomentum (referenceLatticeAdaptedPeriodMatrix A P c) k =
        referenceLatticeComplex (referenceLatticeModeMomentum
          (referenceLatticeAdaptedPeriodMatrix A P c) k) from rfl,
      referenceLatticeModeMomentum_adapted hA.ne' hP hc.ne', referenceLatticeComplex_smul,
      referenceDensityDiracDispersion_real_mul]
    push_cast
    field_simp
  · funext x p
    change referenceLatticeDifferencePhase (referenceLatticeAdaptedPeriodMatrix A P c) x p =
      referenceLatticeDifferencePhase P (c⁻¹ • referenceLatticeMatrixApply A.transpose x) p
    have key : (referenceLatticePeriodicMomentum (referenceLatticeAdaptedPeriodMatrix A P c) p).1 *
          x.1 + (referenceLatticePeriodicMomentum (referenceLatticeAdaptedPeriodMatrix A P c) p).2 *
          x.2 =
        (referenceLatticePeriodicMomentum P p).1 *
            (c⁻¹ • referenceLatticeMatrixApply A.transpose x).1 +
          (referenceLatticePeriodicMomentum P p).2 *
            (c⁻¹ • referenceLatticeMatrixApply A.transpose x).2 := by
      rw [referenceLatticePeriodicMomentum_adapted hA.ne' hP hc.ne']
      simp only [referenceLatticeMatrixApply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Matrix.transpose_apply]
      ring
    simp only [referenceLatticeDifferencePhase]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, key]

/-- **Corollary: the chiral determinant functionals agree.** The free chiral density generating
functional of the reference model on the adapted torus equals that of GMT20's model on the dimer
torus with the density source rescaled by `θ_ω Δ / c`. -/
theorem referenceLatticeTorusChiralPartition_adapted_eq_gmt20 (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det) (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀)
    (j : ℤ) (N : ℕ)
    (hB : (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)).det ≠ 0)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeTorusChiralPartition χ
        (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)) hB N ω
        aHat =
      referenceLatticeCarrierChiralPartition (referenceLatticeGMT20Datum χ A P hA hP s₀ hs j) ω
        ((((A.det / referenceLatticeAdaptedScale s₀ j N : ℝ) : ℂ) *
          referenceLatticeGMT20ChiralPhase ω) • aHat) := by
  have hc := referenceLatticeAdaptedScale_pos hs j N
  have hD := congrArg (fun D => referenceLatticeCarrierChiralPartition D ω aHat)
    (referenceLatticeDatum_adapted_eq_gmt20 χ hA hP hs j N hB)
  refine hD.trans ?_
  rw [referenceLatticeCarrierChiralPartition_rescale]
  congr 2
  have hcC : (referenceLatticeAdaptedScale s₀ j N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc.ne'
  have hAC : (A.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  push_cast
  field_simp

end TiltedIsing.Impl.RG
