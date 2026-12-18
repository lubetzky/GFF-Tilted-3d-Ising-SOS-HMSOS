-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
public import TiltedIsing.Impl.RG.ReferenceLatticeFieldScaling
import Mathlib.Tactic

/-!
# The interacting reference partition functional across the GMT20 bridge

`ReferenceLatticeGMT20Bridge.lean` identifies the carrier datum of the reference model on the
adapted torus `ℝ² / c A^{-T}Γ` (`c = s_j 2^{-N}`) with GMT20's datum on the dimer torus `ℝ²/Γ`,
rescaled by the volume factor `a = c²/Δ`, the chiral multiplier factors `b_ω = c θ_ω`
(`θ_± = ±i`) and the position change `x' = c⁻¹Aᵀx`. This file transports the INTERACTING partition
functional `Z(g, v̂, J) = ∫ P(dψ) e^{V_g + J}` across that identification.

The field-scaling lemma (`referenceLatticeGaussianExpectation_blackScaling`) shows that rescaling
the covariance of chirality `ω` by `a b_ω` is the same as multiplying every black generator of
chirality `ω` by `a b_ω`, which multiplies each density mode `ρ_ω(p)` by `a b_ω`. The rescaled
datum also has density normalization `(a|Λ|)⁻²` and Fourier-generator normalization `a|Λ|`, so
(`referenceLatticeCarrierPartition_rescale`)
`Z_{rescaled}(g, v̂, J) = Z(g · b₊b₋/a, v̂, (b_ω/a)·J)`.
At the bridge, `b₊b₋/a = Δ θ₊θ₋ = Δ` and `b_ω/a = θ_ω Δ/c`
(`referenceLatticeTorusPartition_adapted_eq_gmt20`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-! ### Rescaled sources -/

/-- Multiply the coefficient of a source term of chirality `ω` by `s ω`. -/
def referenceLatticeSourceTermScale (s : Bool → ℂ) (t : ReferenceDensityTorusSourceTerm) :
    ReferenceDensityTorusSourceTerm :=
  ⟨t.chirality, t.momentum, s t.chirality * t.coefficient⟩

theorem referenceLatticeSourceTermScale_injective {s : Bool → ℂ} (hs : ∀ ω, s ω ≠ 0) :
    Function.Injective (referenceLatticeSourceTermScale s) := by
  rintro ⟨ω, p, c⟩ ⟨ω', p', c'⟩ h
  simp only [referenceLatticeSourceTermScale, ReferenceDensityTorusSourceTerm.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [mul_right_inj' (hs ω)] at h
  rw [h]

/-- The source `J` with the coefficients of chirality `ω` multiplied by `s ω`. -/
noncomputable def referenceLatticeSourceScale (s : Bool → ℂ) (hs : ∀ ω, s ω ≠ 0)
    (J : ReferenceDensityTorusSource) : ReferenceDensityTorusSource :=
  J.map ⟨referenceLatticeSourceTermScale s, referenceLatticeSourceTermScale_injective hs⟩

theorem referenceLatticeSourceScale_congr {s s' : Bool → ℂ} (hs : ∀ ω, s ω ≠ 0)
    (hs' : ∀ ω, s' ω ≠ 0) (h : s = s') (J : ReferenceDensityTorusSource) :
    referenceLatticeSourceScale s hs J = referenceLatticeSourceScale s' hs' J := by
  subst h; rfl

theorem referenceLatticeCarrierSourceInsertion_sourceScale (D : ReferenceLatticeCarrierDatum)
    (s : Bool → ℂ) (hs : ∀ ω, s ω ≠ 0) (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierSourceInsertion D (referenceLatticeSourceScale s hs J) =
      ∑ t ∈ J, t.coefficient •
        (s t.chirality • referenceLatticeCarrierDensityFourier D t.chirality t.momentum) := by
  simp only [referenceLatticeCarrierSourceInsertion, referenceLatticeSourceScale, Finset.sum_map,
    Function.Embedding.coeFn_mk, referenceLatticeSourceTermScale, smul_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm (s t.chirality) t.coefficient]

/-! ### The insertion is a combination of pair words -/

theorem referenceLatticeCarrierDensityFourier_mem_pairSpan (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeCarrierDensityFourier D ω p ∈ referenceLatticePairSpan _ :=
  referenceLatticePairSpan_bilinearForm_mem _

theorem referenceLatticeCarrierInsertion_mem_pairSpan (D : ReferenceLatticeCarrierDatum)
    (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierInsertion D g vHat J ∈ referenceLatticePairSpan _ := by
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (referenceLatticePairSpan_mul_mem (referenceLatticeCarrierDensityFourier_mem_pairSpan D _ _)
        (referenceLatticeCarrierDensityFourier_mem_pairSpan D _ _))
  · exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (referenceLatticeCarrierDensityFourier_mem_pairSpan D _ _)

/-! ### Rescaling the carrier -/

/-- The covariance factor `a b_ω` of the rescaled datum at a field coordinate of chirality `ω`. -/
noncomputable def referenceLatticeCarrierRescaleWeight (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  a * b (referenceLatticeCarrierDecode D i).1

private theorem referenceLatticeCarrierFullKernel_inv (D : ReferenceLatticeCarrierDatum) :
    (referenceLatticeCarrierFullKernel D)⁻¹ = referenceLatticeCarrierFullCovariance D :=
  Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullCovariance_det_ne_zero D))

/-- The covariance of the rescaled datum is the original covariance times `diag(a b_ω)`. -/
theorem referenceLatticeCarrierFullKernel_rescale_inv (D : ReferenceLatticeCarrierDatum) (a : ℂ)
    (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) :
    (referenceLatticeCarrierFullKernel (referenceLatticeCarrierRescale D a b T ha hb))⁻¹ =
      (referenceLatticeCarrierFullKernel D)⁻¹ *
        Matrix.diagonal (referenceLatticeCarrierRescaleWeight D a b) := by
  rw [referenceLatticeCarrierFullKernel_inv, referenceLatticeCarrierFullKernel_inv]
  show Matrix.diagonal (fun i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)) =>
      a * D.volume * (b (referenceLatticeCarrierDecode D i).1 *
        D.multiplier (referenceLatticeCarrierDecode D i).1 (referenceLatticeCarrierDecode D i).2)) =
    Matrix.diagonal (fun i => D.volume *
        D.multiplier (referenceLatticeCarrierDecode D i).1 (referenceLatticeCarrierDecode D i).2) *
      Matrix.diagonal (referenceLatticeCarrierRescaleWeight D a b)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [referenceLatticeCarrierRescaleWeight]
  ring

theorem referenceLattice_bilinearForm_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n (c • M) = c • bilinearForm n M := by
  simp only [bilinearForm, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

/-- The density matrix of the rescaled datum carries the factor `a⁻²`. -/
theorem referenceLatticeCarrierDensityMatrix_rescale_apply (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (ω : Bool)
    (p : ℤ × ℤ) (i j : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeCarrierDensityMatrix (referenceLatticeCarrierRescale D a b T ha hb) ω p i j =
      (a ^ 2)⁻¹ * referenceLatticeCarrierDensityMatrix D ω p i j := by
  unfold referenceLatticeCarrierDensityMatrix
  dsimp only
  split_ifs with h₁ h₂ h₃
  · rw [show (referenceLatticeCarrierRescale D a b T ha hb).densityNorm =
      ((a * D.volume) ^ 2)⁻¹ from rfl, D.densityNorm_eq, mul_pow, mul_inv]
  · exact absurd h₁ h₂
  · exact absurd h₃ h₁
  · simp

/-- The density Fourier mode of the rescaled datum carries the factor `a⁻²`. -/
theorem referenceLatticeCarrierDensityFourier_rescale (D : ReferenceLatticeCarrierDatum) (a : ℂ)
    (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceLatticeCarrierDensityFourier (referenceLatticeCarrierRescale D a b T ha hb) ω p =
      (a ^ 2)⁻¹ • referenceLatticeCarrierDensityFourier D ω p := by
  unfold referenceLatticeCarrierDensityFourier
  rw [← referenceLattice_bilinearForm_smul]
  unfold bilinearForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· • pair i j)
    (referenceLatticeCarrierDensityMatrix_rescale_apply D a b T ha hb ω p i j)

/-- The black-field scaling by `a b_ω` multiplies a density mode of chirality `ω` by `a b_ω`. -/
theorem referenceLatticeBlackScaling_carrierDensityFourier (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeBlackScaling (referenceLatticeCarrierRescaleWeight D a b)
        (referenceLatticeCarrierDensityFourier D ω p) =
      (a * b ω) • referenceLatticeCarrierDensityFourier D ω p := by
  unfold referenceLatticeCarrierDensityFourier
  rw [referenceLatticeBlackScaling_bilinearForm, ← referenceLattice_bilinearForm_smul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, referenceLatticeCarrierRescaleWeight]
  unfold referenceLatticeCarrierDensityMatrix
  dsimp only
  split_ifs with h
  · rw [h.1]
  · simp

theorem referenceLatticeBlackScaling_carrierDensityFourier_rescale
    (D : ReferenceLatticeCarrierDatum) (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0)
    (hb : ∀ ω, b ω ≠ 0) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeBlackScaling (referenceLatticeCarrierRescaleWeight D a b)
        (referenceLatticeCarrierDensityFourier (referenceLatticeCarrierRescale D a b T ha hb) ω p) =
      (b ω / a) • referenceLatticeCarrierDensityFourier D ω p := by
  rw [referenceLatticeCarrierDensityFourier_rescale, map_smul,
    referenceLatticeBlackScaling_carrierDensityFourier, smul_smul]
  congr 1
  field_simp

/-- The black-field scaling sends the insertion of the rescaled datum to the insertion of the
original datum with coupling `g b₊b₋/a` and sources multiplied by `b_ω/a`. -/
theorem referenceLatticeBlackScaling_carrierInsertion_rescale (D : ReferenceLatticeCarrierDatum)
    (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeBlackScaling (referenceLatticeCarrierRescaleWeight D a b)
        (referenceLatticeCarrierInsertion (referenceLatticeCarrierRescale D a b T ha hb) g vHat J) =
      referenceLatticeCarrierInsertion D (g * (b true * b false / a)) vHat
        (referenceLatticeSourceScale (fun ω => b ω / a) (fun ω => div_ne_zero (hb ω) ha) J) := by
  unfold referenceLatticeCarrierInsertion
  erw [map_add]
  rw [referenceLatticeCarrierSourceInsertion_sourceScale]
  congr 1
  · unfold referenceLatticeCarrierInteraction
    erw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [map_smul, map_mul]
    rw [referenceLatticeBlackScaling_carrierDensityFourier_rescale,
      referenceLatticeBlackScaling_carrierDensityFourier_rescale, smul_mul_smul_comm, smul_smul]
    congr 1
    rw [show (referenceLatticeCarrierRescale D a b T ha hb).volume = a * D.volume from rfl]
    field_simp
  · unfold referenceLatticeCarrierSourceInsertion
    erw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    erw [map_smul]
    rw [referenceLatticeBlackScaling_carrierDensityFourier_rescale]

/-- **Rescaling the carrier rescales the coupling and the sources.** For a carrier datum `D`,
the partition functional of the datum rescaled by volume factor `a`, chiral multiplier factors
`b_ω` and any position change is the partition functional of `D` at coupling `g b₊b₋/a` with the
source of chirality `ω` multiplied by `b_ω/a`. -/
theorem referenceLatticeCarrierPartition_rescale (D : ReferenceLatticeCarrierDatum) (a : ℂ)
    (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ) (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierPartition (referenceLatticeCarrierRescale D a b T ha hb) g vHat J =
      referenceLatticeCarrierPartition D (g * (b true * b false / a)) vHat
        (referenceLatticeSourceScale (fun ω => b ω / a) (fun ω => div_ne_zero (hb ω) ha) J) := by
  unfold referenceLatticeCarrierPartition
  refine (referenceLatticeGaussianExpectation_blackScaling (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernel (referenceLatticeCarrierRescale D a b T ha hb))
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierFullKernelDet_ne_zero _)
    (referenceLatticeCarrierRescaleWeight D a b)
    (referenceLatticeCarrierFullKernel_rescale_inv D a b T ha hb)
    (referenceLatticePairSpan_grassmannExp_mem
      (referenceLatticeCarrierInsertion_mem_pairSpan (referenceLatticeCarrierRescale D a b T ha hb)
        g vHat J) _ _)).trans ?_
  exact congrArg _ (referenceLatticeBlackScaling_grassmannExp _ _ _
    (referenceLatticeCarrierInsertion_even_zeroScalar D _ vHat _).1
    (referenceLatticeCarrierInsertion_even_zeroScalar D _ vHat _).2
    (referenceLatticeBlackScaling_carrierInsertion_rescale D a b T ha hb g vHat J))

/-! ### The interacting bridge -/

theorem referenceLatticeGMT20ChiralPhase_mul : referenceLatticeGMT20ChiralPhase true *
    referenceLatticeGMT20ChiralPhase false = 1 := by
  simp [referenceLatticeGMT20ChiralPhase]

/-- The source factor `θ_ω Δ / c` of the bridge is nonzero. -/
theorem referenceLatticeBridgeSourceFactor_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) {c : ℝ} (hc : 0 < c) (ω : Bool) :
    ((A.det / c : ℝ) : ℂ) * referenceLatticeGMT20ChiralPhase ω ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hA.ne' hc.ne'))
    (referenceLatticeGMT20ChiralPhase_ne_zero ω)

/-! Statement — `referenceLatticeTorusPartition_adapted_eq_gmt20`

Source: §5.4.1 [`sec:infrared-scales`] (the reference model is GMT20's model with the matrix
`𝓜`, `|𝓜⁻¹q| = |Aq|/√Δ`, and the adapted cutoff `χ̄_h(q) = χ(Aq/s_j)` on the dimer torus, §5.4.1
[`sec:infrared-scales`]); GMT20 §4, Eqs. (4.1)–(4.9) for the model.

Lean statement: for every real `2×2` matrix `A` with `0 < det A`, every real `P` with
`det P ≠ 0`, every `s₀ > 0`, `j: ℤ`, `N: ℕ`, coupling `g: ℂ`, interaction sample `v̂` and finite
source `J`,
`Z^{adapted}_{N}(g, v̂, J) = Z^{GMT20}_{-j}(Δ g, v̂, (θ_ω Δ/c)·J)`,
where `Z^{adapted}_N` is the reference partition functional (`referenceLatticeTorusPartition`) on
`ℝ² / c A^{-T}Pℤ²` at ultraviolet index `N`, `c = s_j 2^{-N}`, `s_j = s₀2^{-j}`,
`Z^{GMT20}_{-j}` is the partition functional of GMT20's datum on `ℝ²/Pℤ²` (symbol `D̄_ω`, cutoff
`χ̄_{-j} = χ(A·/s_j)`, volume `|det P|`), `Δ = det A`, `θ_± = ±i`, and the source of chirality
`ω` is multiplied by `θ_ω Δ/c` (`referenceLatticeSourceScale`). No existential constants; the
quantifiers are all universal and the identity is exact at every finite cutoff.

Premises: `0 < det A` (§5.4.1 [`sec:infrared-scales`], the source's normalization), `det P ≠ 0` (`Γ = Pℤ²` is a
full-rank lattice), `0 < s₀` (the initial scale), `hB` (a proof argument, discharged by
`referenceLatticeAdaptedPeriodMatrix_det_ne_zero`). The cutoff profile is ONE admissible profile
`χ : ReferenceLatticeProfile`, the same on both sides.

Normalization dictionary: the coupling of GMT20's datum is `Δ g` (equivalently, adapted coupling
`g = u/Δ` for a GMT20 coupling `u`); the density sources pick up `θ_ω Δ / c`. The position change
`x' = c⁻¹Aᵀx` of the datum identity does not enter the partition functional (it acts only on the
position-space density field). -/

/-- **The interacting bridge (§5.4.1 [`sec:infrared-scales`]).** The interacting reference partition functional on
the adapted torus `ℝ² / c A^{-T}Γ`, `c = s_j 2^{-N}`, equals GMT20's interacting partition
functional on the dimer torus `ℝ²/Γ` with the adapted cutoff `χ(A·/s_j)`, at coupling `Δ g` and
with the source of chirality `ω` multiplied by `θ_ω Δ / c`. -/
theorem referenceLatticeTorusPartition_adapted_eq_gmt20 (χ : ReferenceLatticeProfile)
    {A P : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A.det) (hP : P.det ≠ 0) {s₀ : ℝ} (hs : 0 < s₀)
    (j : ℤ) (N : ℕ)
    (hB : (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)).det ≠ 0)
    (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeTorusPartition χ
        (referenceLatticeAdaptedPeriodMatrix A P (referenceLatticeAdaptedScale s₀ j N)) hB N g
        vHat J =
      referenceLatticeCarrierPartition (referenceLatticeGMT20Datum χ A P hA hP s₀ hs j)
        ((A.det : ℂ) * g) vHat
        (referenceLatticeSourceScale
          (fun ω => ((A.det / referenceLatticeAdaptedScale s₀ j N : ℝ) : ℂ) *
            referenceLatticeGMT20ChiralPhase ω)
          (referenceLatticeBridgeSourceFactor_ne_zero hA
            (referenceLatticeAdaptedScale_pos hs j N)) J) := by
  have hc := referenceLatticeAdaptedScale_pos hs j N
  have hcC : (referenceLatticeAdaptedScale s₀ j N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hAC : (A.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hD := congrArg (fun D => referenceLatticeCarrierPartition D g vHat J)
    (referenceLatticeDatum_adapted_eq_gmt20 χ hA hP hs j N hB)
  refine hD.trans ?_
  rw [referenceLatticeCarrierPartition_rescale]
  congr 1
  · have hθ := referenceLatticeGMT20ChiralPhase_mul
    push_cast
    field_simp
    linear_combination g * hθ
  · apply referenceLatticeSourceScale_congr
    funext ω
    push_cast
    field_simp

end TiltedIsing.Impl.RG
