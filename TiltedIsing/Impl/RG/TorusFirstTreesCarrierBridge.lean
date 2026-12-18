-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.Impl.RG.TorusFirstTreesPositiveNodeEnvelope
import Mathlib.Tactic

/-! # Spatial-to-Fourier coefficient norms on the torus

The normalized black Fourier coordinates have an ℓ¹ bound by the spatial kernel.  The actual
white coordinates are the dual transform and are unnormalized, so their ℓ¹ norm can carry a
quotient-volume factor.  The point-mass calculation below records this distinction explicitly:
the source's spatial rooted activity in the proof of Theorem 5.15 [`thm:torus-first-step`], cannot be compared
volume-uniformly to the unweighted coefficient 1-norm in the current all-mode carrier.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- The shifted-character coefficient of one spatial scalar coefficient, in the normalization
of `rgBerezinModeFourierBasis`. -/
@[expose] noncomputable def torusFirstTreesSpatialFourierCoefficient
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℂ :=
  ((Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ)⁻¹) *
    ∑ x, η x * f x

/-- Coordinates in the actual shifted-character basis are normalized finite Fourier sums.  The
factor is the reciprocal quotient cardinality because the basis vectors are the unnormalized
characters `η (-x)`. -/
theorem rgBerezinModeFourierBasis_repr_eq_spatialFourierCoefficient
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    ((rgBerezinModeFourierBasis (T := T)).repr f) η =
      torusFirstTreesSpatialFourierCoefficient f η := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let χ := AddChar Q ℂ
  let N : ℂ := (Fintype.card Q : ℂ)
  let c : χ → ℂ := fun θ => N⁻¹ * ∑ x : Q, θ x * f x
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos.ne'
  have hsumChar (x : Q) : ∑ θ : χ, θ x = if x = 0 then N else 0 := by
    rw [AddChar.sum_apply_eq_ite]
  have hexpand : (∑ θ : χ, c θ • rgBerezinModeFourierBasis (T := T) θ) = f := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rgBerezinModeFourierBasis_apply]
    calc
      (∑ θ : χ, c θ * θ (-q)) =
          N⁻¹ * ∑ θ : χ, ∑ x : Q, (θ x * f x) * θ (-q) := by
            calc
              _ = ∑ θ : χ, N⁻¹ * ∑ x : Q, (θ x * f x) * θ (-q) := by
                    apply Finset.sum_congr rfl
                    intro θ hθ
                    dsimp [c]
                    calc
                      (N⁻¹ * ∑ x : Q, θ x * f x) * θ (-q) =
                          N⁻¹ * ((∑ x : Q, θ x * f x) * θ (-q)) := by ring
                      _ = N⁻¹ * ∑ x : Q, (θ x * f x) * θ (-q) := by
                          rw [Finset.sum_mul]
              _ = _ := by rw [← Finset.mul_sum]
      _ = N⁻¹ * ∑ x : Q, f x * ∑ θ : χ, θ (x - q) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x hx
            calc
              (∑ θ : χ, (θ x * f x) * θ (-q)) =
                  f x * ∑ θ : χ, θ x * θ (-q) := by
                    calc
                      _ = ∑ θ : χ, f x * (θ x * θ (-q)) := by
                            apply Finset.sum_congr rfl
                            intro θ hθ
                            ring
                      _ = _ := by rw [Finset.mul_sum]
              _ = f x * ∑ θ : χ, θ (x - q) := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro θ hθ
                    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
      _ = f q := by
            have hsum (x : Q) : ∑ θ : χ, θ (x - q) =
                if x = q then N else 0 := by
              rw [AddChar.sum_apply_eq_ite]
              simp [N, sub_eq_zero]
            simp_rw [hsum]
            have hcollapse : ∑ x : Q, f x * (if x = q then N else 0) = f q * N := by
              rw [Finset.sum_eq_single q]
              · simp
              · intro x hx hxq
                simp [hxq]
              · simp
            rw [hcollapse]
            calc
              N⁻¹ * (f q * N) = f q * (N⁻¹ * N) := by ring
              _ = f q := by simp [hN]
  have hrepr := congrArg (rgBerezinModeFourierBasis (T := T)).repr hexpand
  have hrepr' : (∑ θ : χ, c θ • Finsupp.single θ 1) =
      (rgBerezinModeFourierBasis (T := T)).repr f := by
    simpa only [map_sum, map_smul,
      (rgBerezinModeFourierBasis (T := T)).repr_self] using hrepr
  have hcoord := congrArg (fun v : χ →₀ ℂ => v η) hrepr'
  have hcoord' : c η = ((rgBerezinModeFourierBasis (T := T)).repr f) η := by
    simpa [Finsupp.single_apply] using hcoord
  simpa [c, torusFirstTreesSpatialFourierCoefficient, Q, χ, N] using hcoord'.symm

/-- The actual white-coordinate transform is the dual Fourier transform. Unlike the black
coefficient map, it is the unnormalized finite exponential sum. The distinction follows from the
dual basis change in `torusFirstStepModeFourierDualEquiv`. -/
theorem torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepModeFourierDualEquiv T f η =
      ∑ x, η (-x) * f x := by
  classical
  simp [torusFirstStepModeFourierDualEquiv, torusFirstStepModeFourierEquiv,
    torusFirstStepFinsuppFunctionEquiv, dotProductEquiv]
  simp only [dotProduct, rgBerezinModeFourierBasis_apply]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- A single actual white Fourier coordinate is bounded by the spatial ℓ¹ mass, with no reciprocal
volume factor. Summing all quotient characters therefore costs the quotient cardinality; this is
the normalization that must be accounted for when converting a white-leg coefficient 1-norm. -/
theorem torusFirstTrees_dualSpatialFourierCoefficient_norm_le
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    ‖torusFirstStepModeFourierDualEquiv T f η‖ ≤ ∑ x, ‖f x‖ := by
  rw [torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
  calc
    ‖∑ x, η (-x) * f x‖ ≤ ∑ x, ‖η (-x) * f x‖ := norm_sum_le _ _
    _ = ∑ x, ‖f x‖ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp

/-- Summing the actual white dual Fourier coordinates over any selected mode set has an explicit
quotient-cardinality loss. The normalized black estimate above has no such loss. -/
theorem torusFirstTrees_dualSpatialFourierCoefficient_sum_le
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (S : Finset (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)) :
    ∑ η ∈ S, ‖torusFirstStepModeFourierDualEquiv T f η‖ ≤
      (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ) *
        ∑ x, ‖f x‖ := by
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S)
    (fun η hη hη' => norm_nonneg (torusFirstStepModeFourierDualEquiv T f η))
  calc
    ∑ η ∈ S, ‖torusFirstStepModeFourierDualEquiv T f η‖ ≤
        ∑ η : AddChar Q ℂ, ‖torusFirstStepModeFourierDualEquiv T f η‖ := by
          simpa using hsubset
    _ ≤ ∑ η : AddChar Q ℂ, ∑ x : Q, ‖f x‖ := by
          apply Finset.sum_le_sum
          intro η hη
          exact torusFirstTrees_dualSpatialFourierCoefficient_norm_le f η
    _ = (Fintype.card (AddChar Q ℂ) : ℝ) * ∑ x : Q, ‖f x‖ := by simp
    _ = (Fintype.card Q : ℝ) * ∑ x : Q, ‖f x‖ := by rw [AddChar.card_eq]

/-- Spatial point mass used to check the actual two-color Fourier normalization. -/
@[expose] noncomputable def torusFirstTreesSpatialPointMass
    {T : RGTorusShape}
    (x₀ : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ :=
  fun x => if x = x₀ then 1 else 0

/-- Every normalized black Fourier coefficient of a site point mass has modulus `1 / |Q|`. -/
theorem torusFirstTrees_spatialPointMass_fourier_norm
    {T : RGTorusShape}
    (x₀ : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    ‖torusFirstTreesSpatialFourierCoefficient
      (torusFirstTreesSpatialPointMass x₀) η‖ =
        (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ)⁻¹ := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  have hsum : (∑ x : Q, η x * torusFirstTreesSpatialPointMass x₀ x) = η x₀ := by
    calc
      _ = ∑ x : Q, if x = x₀ then η x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = x₀ <;> simp [torusFirstTreesSpatialPointMass, h]
      _ = η x₀ := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x hx hxne
          simp [hxne]
        · simp
  change ‖(Fintype.card Q : ℂ)⁻¹ *
      ∑ x : Q, η x * torusFirstTreesSpatialPointMass x₀ x‖ = _
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, η.norm_apply]
  simp [Q]

/-- Every actual white dual Fourier coefficient of a site point mass has modulus one. -/
theorem torusFirstTrees_spatialPointMass_dual_norm
    {T : RGTorusShape}
    (x₀ : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    ‖torusFirstStepModeFourierDualEquiv T
      (torusFirstTreesSpatialPointMass x₀) η‖ = 1 := by
  rw [torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  have hsum : (∑ x : Q, η (-x) * torusFirstTreesSpatialPointMass x₀ x) = η (-x₀) := by
    calc
      _ = ∑ x : Q, if x = x₀ then η (-x) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = x₀ <;> simp [torusFirstTreesSpatialPointMass, h]
      _ = η (-x₀) := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x hx hxne
          simp [hxne]
        · simp
  rw [hsum]
  simp [η.norm_apply]

/-- Counterexample to a volume-free two-color mode coefficient bound using the actual Grassmann
coordinate changes: the black point-mass coefficients are normalized, but the white dual
coefficients are not. Consequently the 1-norm of the pair coefficient array over all pairs of
characters is exactly the quotient volume, even though each spatial occurrence has ℓ¹ mass one.
This is the normalization obstruction to the proposed coefficient-norm-to-spatial-envelope
bridge for the current all-mode node carrier. -/
theorem torusFirstTrees_pointMass_pairCoefficientOneNorm_eq_volume
    {T : RGTorusShape}
    (xB xW : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      ∑ θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
        ‖torusFirstTreesSpatialFourierCoefficient
            (torusFirstTreesSpatialPointMass xB) η *
          torusFirstStepModeFourierDualEquiv T
            (torusFirstTreesSpatialPointMass xW) θ‖) =
      (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ) := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let N : ℝ := Fintype.card Q
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos.ne'
  have hpair (η θ : AddChar Q ℂ) :
      ‖torusFirstTreesSpatialFourierCoefficient
          (torusFirstTreesSpatialPointMass xB) η *
        torusFirstStepModeFourierDualEquiv T
          (torusFirstTreesSpatialPointMass xW) θ‖ = N⁻¹ := by
    rw [norm_mul, torusFirstTrees_spatialPointMass_fourier_norm,
      torusFirstTrees_spatialPointMass_dual_norm]
    simp [N, Q]
  have hinner (η : AddChar Q ℂ) :
      (∑ θ : AddChar Q ℂ,
        ‖torusFirstTreesSpatialFourierCoefficient
            (torusFirstTreesSpatialPointMass xB) η *
          torusFirstStepModeFourierDualEquiv T
            (torusFirstTreesSpatialPointMass xW) θ‖) = 1 := by
    calc
      _ = ∑ θ : AddChar Q ℂ, N⁻¹ := by
        apply Finset.sum_congr rfl
        intro θ hθ
        exact hpair η θ
      _ = (Fintype.card (AddChar Q ℂ) : ℝ) * N⁻¹ := by simp
      _ = 1 := by rw [AddChar.card_eq]; dsimp [N, Q]; field_simp [hN]
  calc
    _ = ∑ η : AddChar Q ℂ, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro η hη
      exact hinner η
    _ = (Fintype.card (AddChar Q ℂ) : ℝ) := by simp
    _ = (Fintype.card Q : ℝ) := by rw [AddChar.card_eq]
    _ = _ := by rfl

/-- The same normalization computation on arbitrary selected black and white mode sets. Its
`card S * card R / |Q|` value is the exact mode-count factor that remains when the point-mass
pair is restricted to retained slow modes. -/
theorem torusFirstTrees_pointMass_pairCoefficientOneNorm_eq_selectedCardProduct
    {T : RGTorusShape}
    (xB xW : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (g : ℂ) (hg : ‖g‖ = 1)
    (S R : Finset (AddChar
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)) :
    (∑ η ∈ S, ∑ θ ∈ R,
      ‖torusFirstTreesSpatialFourierCoefficient
          (torusFirstTreesSpatialPointMass xB) η *
        (g * torusFirstStepModeFourierDualEquiv T
          (torusFirstTreesSpatialPointMass xW) θ)‖) =
      (S.card : ℝ) * (R.card : ℝ) *
        (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ)⁻¹ := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let N : ℝ := Fintype.card Q
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos.ne'
  have hpair (η θ : AddChar Q ℂ) :
      ‖torusFirstTreesSpatialFourierCoefficient
          (torusFirstTreesSpatialPointMass xB) η *
        (g * torusFirstStepModeFourierDualEquiv T
          (torusFirstTreesSpatialPointMass xW) θ)‖ = N⁻¹ := by
    rw [norm_mul, norm_mul,
      torusFirstTrees_spatialPointMass_fourier_norm,
      hg, torusFirstTrees_spatialPointMass_dual_norm]
    simp [N, Q]
  calc
    _ = ∑ η ∈ S, ∑ θ ∈ R, N⁻¹ := by
      apply Finset.sum_congr rfl
      intro η hη
      apply Finset.sum_congr rfl
      intro θ hθ
      exact hpair η θ
    _ = (S.card : ℝ) * ((R.card : ℝ) * N⁻¹) := by simp
    _ = (S.card : ℝ) * (R.card : ℝ) *
          (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ)⁻¹ := by
        simp [N, Q, mul_assoc]

/-! ## Actual two-color Fourier normalization

Lean statement, verbatim: `torusFirstTrees_pointMass_pairCoefficientOneNorm_eq_volume`.

- Black occurrence: `xB` selects a spatial point mass; its actual Fourier coefficients have
  norm `1 / |Q|` by `torusFirstTrees_spatialPointMass_fourier_norm`.
- White occurrence: `xW` selects a spatial point mass; its actual dual Fourier coefficients
  have norm `1` by `torusFirstTrees_spatialPointMass_dual_norm`.
- Mode index: both sums range over every shifted quotient character.
- Conclusion: the pair coefficient 1-norm is exactly `|Q|`; the two spatial ℓ¹ costs are each
  one. This records the volume factor omitted by the requested coefficient-to-spatial-envelope
  inequality.
- Actual map: the preceding declarations
  `torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient` and
  `torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient` identify these as the black and
  white occurrence coefficients of the actual Grassmann Fourier change; the white gauge has
  unit norm.
- Source location: the proof of Theorem 5.15 [`thm:torus-first-step`]. This normalization discrepancy is in
  the proposed mode coefficient carrier; the source's node envelope uses spatial occurrences.

Lean statement, verbatim: `torusFirstTrees_pointMass_pairCoefficientOneNorm_eq_selectedCardProduct`.

- Mode sets: `S` and `R` are arbitrary retained black and white character subsets.
- Gauge: `g` is the actual unit-modulus white mode gauge.
- Conclusion: the exact pair coefficient 1-norm is `|S| |R| / |Q|`.
- Actual slow restriction: taking both sets to the positive-cutoff character set gives the mode
  count factor for the slow-slow degree-two coefficients before any fast contraction.
-/

/-- A single shifted Fourier coefficient is bounded by the normalized spatial ℓ¹ mass. -/
theorem torusFirstTrees_spatialFourierCoefficient_norm_le_average
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    ‖torusFirstTreesSpatialFourierCoefficient f η‖ ≤
      (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ)⁻¹ *
        ∑ x, ‖f x‖ := by
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  have hcard : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ‖∑ x : Q, η x * f x‖ ≤ ∑ x : Q, ‖f x‖ := by
    calc
      ‖∑ x : Q, η x * f x‖ ≤ ∑ x : Q, ‖η x * f x‖ := norm_sum_le _ _
      _ = ∑ x : Q, ‖f x‖ := by
        apply Finset.sum_congr rfl
        intro x hx
        simp
  unfold torusFirstTreesSpatialFourierCoefficient
  rw [norm_mul]
  have hnormCard : ‖((Fintype.card Q : ℂ)⁻¹)‖ =
      (Fintype.card Q : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnormCard]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)

/-- Summing normalized Fourier coefficients over any selected slow-mode set costs no more than
the spatial ℓ¹ mass.  The cancellation is exactly the equality between the number of quotient
characters and quotient sites; no volume factor remains. -/
theorem torusFirstTrees_spatialFourierCoefficient_sum_le
    {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (S : Finset (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)) :
    ∑ η ∈ S, ‖torusFirstTreesSpatialFourierCoefficient f η‖ ≤
      ∑ x, ‖f x‖ := by
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let N : ℝ := (Fintype.card Q : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S)
    (fun η hη hη' => norm_nonneg (torusFirstTreesSpatialFourierCoefficient f η))
  calc
    ∑ η ∈ S, ‖torusFirstTreesSpatialFourierCoefficient f η‖ ≤
        ∑ η : AddChar Q ℂ, ‖torusFirstTreesSpatialFourierCoefficient f η‖ := by
          simpa using hsubset
    _ ≤ ∑ η : AddChar Q ℂ, N⁻¹ * ∑ x : Q, ‖f x‖ := by
          apply Finset.sum_le_sum
          intro η hη
          simpa [N, Q] using torusFirstTrees_spatialFourierCoefficient_norm_le_average f η
    _ = (Fintype.card (AddChar Q ℂ) : ℝ) * (N⁻¹ * ∑ x : Q, ‖f x‖) := by
          simp
    _ = ∑ x : Q, ‖f x‖ := by
          rw [AddChar.card_eq]
          dsimp [N]
          field_simp [ne_of_gt hN]

/-- Coefficient 1-norm comparison for any finite family of slow exterior labels.  The hypothesis
`hcoeff` records that each mode coefficient is the actual normalized Fourier coefficient of its
spatial coefficient kernel; the conclusion is the corresponding positive spatial ℓ¹ envelope. -/
theorem torusFirstTrees_modeCoefficientOneNorm_le_spatialOneNorm
    {T : RGTorusShape} {ι : Type} [Fintype ι]
    (spatial : ι → (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (modes : ι → Finset (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ))
    (coefficient : ι → AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ → ℂ)
    (hcoeff : ∀ i η, coefficient i η =
      torusFirstTreesSpatialFourierCoefficient (spatial i) η) :
    ∑ i, ∑ η ∈ modes i, ‖coefficient i η‖ ≤
      ∑ i, ∑ x, ‖spatial i x‖ := by
  calc
    ∑ i, ∑ η ∈ modes i, ‖coefficient i η‖ ≤
        ∑ i, ∑ x, ‖spatial i x‖ := by
          apply Finset.sum_le_sum
          intro i hi
          simpa [hcoeff i] using
            torusFirstTrees_spatialFourierCoefficient_sum_le (spatial i) (modes i)

/-- Replacing every external-leg mode coefficient by its spatial ℓ¹ mass can only increase the
positive occurrence envelope.  The Gram costs stay at their original occurrence slots. -/
theorem torusFirstTrees_fourierOccurrenceEnvelope_le_spatial
    {T : RGTorusShape} {q : ℕ}
    (whiteSpatial blackSpatial : Fin q →
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (whiteModes blackModes : Fin q →
      Finset (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ))
    (whiteGram blackGram : Fin q → ℝ)
    (hwhiteGram : ∀ i, 0 ≤ whiteGram i) (hblackGram : ∀ i, 0 ≤ blackGram i) :
    firstNodeOccurrenceEnvelope
        (fun i => ∑ η ∈ whiteModes i,
          ‖torusFirstTreesSpatialFourierCoefficient (whiteSpatial i) η‖)
        whiteGram
        (fun i => ∑ η ∈ blackModes i,
          ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖)
        blackGram ≤
      firstNodeOccurrenceEnvelope
        (fun i => ∑ x, ‖whiteSpatial i x‖) whiteGram
        (fun i => ∑ x, ‖blackSpatial i x‖) blackGram := by
  have hwhiteCost (i : Fin q) :
      (∑ η ∈ whiteModes i,
        ‖torusFirstTreesSpatialFourierCoefficient (whiteSpatial i) η‖) + whiteGram i ≤
      (∑ x, ‖whiteSpatial i x‖) + whiteGram i := by
    linarith [torusFirstTrees_spatialFourierCoefficient_sum_le
      (whiteSpatial i) (whiteModes i)]
  have hblackCost (i : Fin q) :
      (∑ η ∈ blackModes i,
        ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖) + blackGram i ≤
      (∑ x, ‖blackSpatial i x‖) + blackGram i := by
    linarith [torusFirstTrees_spatialFourierCoefficient_sum_le
      (blackSpatial i) (blackModes i)]
  have hwhite :
      (∏ i, ((∑ η ∈ whiteModes i,
        ‖torusFirstTreesSpatialFourierCoefficient (whiteSpatial i) η‖) + whiteGram i)) ≤
      ∏ i, ((∑ x, ‖whiteSpatial i x‖) + whiteGram i) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact add_nonneg (Finset.sum_nonneg fun η hη => norm_nonneg _) (hwhiteGram i)
    · intro i hi
      exact hwhiteCost i
  have hblack :
      (∏ i, ((∑ η ∈ blackModes i,
        ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖) + blackGram i)) ≤
      ∏ i, ((∑ x, ‖blackSpatial i x‖) + blackGram i) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact add_nonneg (Finset.sum_nonneg fun η hη => norm_nonneg _) (hblackGram i)
    · intro i hi
      exact hblackCost i
  have hwhiteNonneg : 0 ≤ ∏ i, ((∑ x, ‖whiteSpatial i x‖) + whiteGram i) :=
    Finset.prod_nonneg fun i hi =>
      add_nonneg (Finset.sum_nonneg fun x hx => norm_nonneg _) (hwhiteGram i)
  have hblackNonneg : 0 ≤ ∏ i, ((∑ η ∈ blackModes i,
      ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖) + blackGram i) :=
    Finset.prod_nonneg fun i hi =>
      add_nonneg (Finset.sum_nonneg fun η hη => norm_nonneg _) (hblackGram i)
  unfold firstNodeOccurrenceEnvelope
  rw [firstNodeChoiceSum_eq, firstNodeChoiceSum_eq,
    firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
  exact mul_le_mul hwhite hblack hblackNonneg hwhiteNonneg

/-- The finite-torus partial-Wick contraction sum, when each retained scalar external-leg kernel
is charged by the ℓ¹ norm of its normalized slow Fourier coefficients, is bounded by the spatial
positive occurrence envelope. This is a conditional estimate for normalized coefficient data;
the actual white-coordinate transform is unnormalized and does not meet that normalization. -/
theorem torusFirstTrees_partialWick_le_spatialFourierOccurrenceEnvelope
    (D : FirstIntegrationCutoff)
    {T : RGTorusShape}
    [Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice T.basis)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    {q : ℕ} (black white : Fin q → ℤ × ℤ)
    (whiteSpatial blackSpatial : Fin q →
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (whiteModes blackModes : Fin q → Finset
      (AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)) :
    ∃ C : ℝ, 0 < C ∧
      torusFirstStepPartialWickContractionSum D (rgPeriodLattice T.basis) τ black white
        (fun i => ∑ η ∈ whiteModes i,
          ‖torusFirstTreesSpatialFourierCoefficient (whiteSpatial i) η‖)
        (fun i => ∑ η ∈ blackModes i,
          ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖) ≤
      torusFirstTreesPositiveOccurrenceEnvelope C
        (fun i => ∑ x, ‖whiteSpatial i x‖)
        (fun i => ∑ x, ‖blackSpatial i x‖) := by
  obtain ⟨C, hC, hwick⟩ := torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D
  refine ⟨C, hC, ?_⟩
  let whiteCost : Fin q → ℝ := fun i =>
    ∑ η ∈ whiteModes i,
      ‖torusFirstTreesSpatialFourierCoefficient (whiteSpatial i) η‖
  let blackCost : Fin q → ℝ := fun i =>
    ∑ η ∈ blackModes i,
      ‖torusFirstTreesSpatialFourierCoefficient (blackSpatial i) η‖
  have hwhite : ∀ i, 0 ≤ whiteCost i := by
    intro i
    exact Finset.sum_nonneg fun η hη => norm_nonneg _
  have hblack : ∀ i, 0 ≤ blackCost i := by
    intro i
    exact Finset.sum_nonneg fun η hη => norm_nonneg _
  have hbase := hwick (rgPeriodLattice T.basis) τ hτ black white whiteCost blackCost
    hwhite hblack
  have hcarrier := torusFirstTrees_fourierOccurrenceEnvelope_le_spatial
    whiteSpatial blackSpatial whiteModes blackModes
    (fun _ => Real.sqrt C) (fun _ => Real.sqrt C)
    (fun _ => Real.sqrt_nonneg C) (fun _ => Real.sqrt_nonneg C)
  change _ ≤ torusFirstTreesPositiveOccurrenceEnvelope C
    (fun i => ∑ x, ‖whiteSpatial i x‖)
    (fun i => ∑ x, ‖blackSpatial i x‖)
  calc
    torusFirstStepPartialWickContractionSum D (rgPeriodLattice T.basis) τ black white
      whiteCost blackCost ≤
        torusFirstTreesPositiveOccurrenceEnvelope C whiteCost blackCost := by
          simpa [whiteCost, blackCost] using hbase
    _ ≤ torusFirstTreesPositiveOccurrenceEnvelope C
        (fun i => ∑ x, ‖whiteSpatial i x‖)
        (fun i => ∑ x, ‖blackSpatial i x‖) := by
          simpa [torusFirstTreesPositiveOccurrenceEnvelope] using hcarrier

/-! ## Fourier coefficient carrier bridge

Lean statement, verbatim: `torusFirstTrees_modeCoefficientOneNorm_le_spatialOneNorm`.

- Spatial carrier: `spatial i x` is the spatial coefficient kernel at label `i` and quotient site
  `x`; the right side sums its absolute values.
- Fourier carrier: `modes i` is an arbitrary selected set of shifted quotient characters and
  `coefficient i η` is its mode coefficient.
- Representation clause: `hcoeff` identifies each mode coefficient with the normalized finite
  Fourier sum in `torusFirstTreesSpatialFourierCoefficient`.
- Normalization: the Fourier coefficient has factor `|Q|⁻¹`; the number of characters is exactly
  `|Q|`, so summing over the selected slow modes contributes at most the spatial ℓ¹ mass.
- Conclusion: the mode coefficient 1-norm is bounded by the positive spatial coefficient
  envelope, with no volume loss.
- Source carrier: the proof of Theorem 5.15 [`thm:torus-first-step`].
- Limitation: the current reduced-node definition is indexed by slow-mode monomials, whereas its
  coefficientwise identification with the spatial occurrence kernels is not part of this theorem,
  which supplies the finite Fourier norm step given that identity.

### Actual shifted-character basis formula

Lean statement, verbatim: `rgBerezinModeFourierBasis_repr_eq_spatialFourierCoefficient`.

- The basis in `TorusFirstStepSiteMode` is the actual quotient-character basis `η (-x)`.
- The coordinate formula is the normalized sum `|Q|⁻¹ ∑ₓ η(x) f(x)`.
- The proof uses finite-character orthogonality and basis-coordinate uniqueness; the character
  count cancels the reciprocal quotient cardinality in the one-norm estimate.

### White dual-coordinate normalization

Lean statement, verbatim: `torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum`.

- The actual white change of variables is `torusFirstStepModeFourierDualEquiv`, the dual of the
  normalized black basis representation.
- Its coefficient is the unnormalized sum `∑ₓ η(-x) f(x)`, so summing over any subset of modes
  costs at most `|Q|` times the spatial ℓ¹ mass.
- `torusFirstTrees_dualSpatialFourierCoefficient_sum_le` records this factor exactly. A later
  identification with the actual convolved-node coefficients must account for this dual scaling;
  the normalized scalar-kernel estimate alone does not supply it.

### Partial-Wick occurrence-carrier bridge

Lean statement, verbatim: `torusFirstTrees_partialWick_le_spatialFourierOccurrenceEnvelope`.

- `whiteSpatial` and `blackSpatial` are the spatial kernels for each original occurrence.
- `whiteModes` and `blackModes` are arbitrary retained character subsets.
- The inputs to the actual torus partial-Wick sum are sums of normalized Fourier coefficient
  magnitudes for each scalar external-leg kernel; the white generator's dual coordinate map has
  a separate unnormalized formula above.
- The conclusion bounds that finite partial-Wick sum by `torusFirstTreesPositiveOccurrenceEnvelope`
  computed from the spatial ℓ¹ masses, with the uniform Gram cost from the torus Gram theorem.
- The actual white-coordinate transform is unnormalized, so this normalized-cost lemma does not
  establish the required actual-node comparison. The point-mass theorem above gives a compiled
  counterexample to the missing volume-free comparison.
-/

end TiltedIsing.Impl.RG
