-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
public import TiltedIsing.Impl.RG.ReferenceLatticeInteractingBridge
import Mathlib.Tactic

/-! # Transport of the connected carrier density under the exact dimer rescaling -/

public section

open Classical TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- The connected two-density readout in the carrier's own position coordinates. -/
@[expose] noncomputable def referenceLatticeCarrierWardDensityCovariance
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : ℤ × ℤ → ℂ)
    (ω ν : Bool) (x y : ℝ × ℝ) : ℂ :=
  let W := referenceLatticeCarrierWardInsertion D g v
  let X := referenceLatticeCarrierDensity D ω x
  let Y := referenceLatticeCarrierDensity D ν y
  W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2

private theorem referenceLatticeCarrierDensity_mem_pairSpan
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeCarrierDensity D ω x ∈ referenceLatticePairSpan _ := by
  unfold referenceLatticeCarrierDensity
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (referenceLatticeCarrierDensityFourier_mem_pairSpan D _ _)

private theorem referenceLatticeBlackScaling_carrierDensity_rescale
    (D : ReferenceLatticeCarrierDatum) (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ)
    (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeBlackScaling (referenceLatticeCarrierRescaleWeight D a b)
      (referenceLatticeCarrierDensity (referenceLatticeCarrierRescale D a b T ha hb) ω x) =
      (b ω / a) • referenceLatticeCarrierDensity D ω (T x) := by
  unfold referenceLatticeCarrierDensity
  erw [map_sum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  erw [map_smul]
  rw [referenceLatticeBlackScaling_carrierDensityFourier_rescale, smul_comm]
  rfl

/-- Interacting insertions transport by the same pair scaling as the partition. -/
theorem referenceLatticeCarrierWardInsertion_rescale
    (D : ReferenceLatticeCarrierDatum) (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ)
    (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (g : ℂ) (v : ℤ × ℤ → ℂ)
    {Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))}
    (hY : Y ∈ referenceLatticePairSpan _) :
    referenceLatticeCarrierWardInsertion (referenceLatticeCarrierRescale D a b T ha hb) g v Y =
      referenceLatticeCarrierWardInsertion D (g * (b true * b false / a)) v
        (referenceLatticeBlackScaling (referenceLatticeCarrierRescaleWeight D a b) Y) := by
  let D' := referenceLatticeCarrierRescale D a b T ha hb
  let g' := g * (b true * b false / a)
  let μ := referenceLatticeCarrierRescaleWeight D a b
  have hI (E : ReferenceLatticeCarrierDatum) (t : ℂ) :
      referenceLatticeCarrierInsertion E t v ∅ = referenceLatticeCarrierInteraction E t v := by
    simp [referenceLatticeCarrierInsertion, referenceLatticeCarrierSourceInsertion]
  have hmap := referenceLatticeBlackScaling_carrierInsertion_rescale D a b T ha hb g v ∅
  rw [hI, referenceLatticeSourceScale, Finset.map_empty, hI] at hmap
  have hspan : referenceLatticeCarrierInteraction D' g v ∈ referenceLatticePairSpan _ :=
    hI D' g ▸ referenceLatticeCarrierInsertion_mem_pairSpan D' g v ∅
  unfold referenceLatticeCarrierWardInsertion
  erw [referenceLatticeGaussianExpectation_blackScaling (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernel D') (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D') μ
    (referenceLatticeCarrierFullKernel_rescale_inv D a b T ha hb)
    (referenceLatticePairSpan_mul_mem (referenceLatticePairSpan_grassmannExp_mem hspan _ _) hY),
    map_mul, referenceLatticeBlackScaling_grassmannExp μ _ _
      (referenceLatticeCarrierInteraction_even_zeroScalar D g' v).1
      (referenceLatticeCarrierInteraction_even_zeroScalar D g' v).2 hmap]

/-- The connected density product transports by one source factor per density. -/
theorem referenceLatticeCarrierWardDensityCovariance_rescale
    (D : ReferenceLatticeCarrierDatum) (a : ℂ) (b : Bool → ℂ) (T : ℝ × ℝ → ℝ × ℝ)
    (ha : a ≠ 0) (hb : ∀ ω, b ω ≠ 0) (g : ℂ) (v : ℤ × ℤ → ℂ)
    (ω ν : Bool) (x y : ℝ × ℝ) :
    referenceLatticeCarrierWardDensityCovariance (referenceLatticeCarrierRescale D a b T ha hb)
      g v ω ν x y =
      (b ω / a) * (b ν / a) *
        referenceLatticeCarrierWardDensityCovariance D (g * (b true * b false / a))
          v ω ν (T x) (T y) := by
  let D' := referenceLatticeCarrierRescale D a b T ha hb
  let μ := referenceLatticeCarrierRescaleWeight D a b
  let W := referenceLatticeCarrierWardInsertion D (g * (b true * b false / a)) v
  let W' := referenceLatticeCarrierWardInsertion D' g v
  let X' := referenceLatticeCarrierDensity D' ω x
  let Y' := referenceLatticeCarrierDensity D' ν y
  let X := referenceLatticeCarrierDensity D ω (T x)
  let Y := referenceLatticeCarrierDensity D ν (T y)
  let u := b ω / a
  let t := b ν / a
  have hw (Z : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (hZ : Z ∈ referenceLatticePairSpan _) : W' Z = W (referenceLatticeBlackScaling μ Z) :=
    referenceLatticeCarrierWardInsertion_rescale D a b T ha hb g v hZ
  have hsmul (c : ℂ) (Z : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
      W (c • Z) = c * W Z := by
    unfold W referenceLatticeCarrierWardInsertion
    rw [mul_smul_comm, ← gaussianExpectationLinearMap_apply, map_smul,
      gaussianExpectationLinearMap_apply, smul_eq_mul]
  have hX := referenceLatticeCarrierDensity_mem_pairSpan D' ω x
  have hY := referenceLatticeCarrierDensity_mem_pairSpan D' ν y
  have hμX : referenceLatticeBlackScaling μ X' = u • X :=
    referenceLatticeBlackScaling_carrierDensity_rescale D a b T ha hb ω x
  have hμY : referenceLatticeBlackScaling μ Y' = t • Y :=
    referenceLatticeBlackScaling_carrierDensity_rescale D a b T ha hb ν y
  have h1 : W' 1 = W 1 := by
    have h := hw (1 : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (referenceLatticePairSpan_one_mem _)
    erw [map_one] at h
    exact h
  have hleft : W' X' = u * W X := by rw [hw X' hX, hμX, hsmul]
  have hright : W' Y' = t * W Y := by rw [hw Y' hY, hμY, hsmul]
  have hprod : W' (X' * Y') = (u * t) * W (X * Y) := by
    erw [hw (X' * Y') (referenceLatticePairSpan_mul_mem hX hY), map_mul,
      hμX, hμY, smul_mul_smul_comm, hsmul]
  change W' (X' * Y') / W' 1 - W' X' * W' Y' / (W' 1) ^ 2 =
    u * t * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)
  rw [hprod, hleft, hright, h1]
  ring

/-- At unit wavefunction and discriminant, the Ward insertion is the carrier
insertion at the same bare coupling. -/
theorem referenceLatticeGMT20WardInsertion_eq_unit_normalization
    (P : GMT20WardTorusParameters) (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (Y : Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) :
    referenceLatticeGMT20WardInsertion P χ B hB N Y =
      referenceLatticeCarrierWardInsertion (referenceLatticeDatum χ B hB N) (P.bareQuartic : ℂ)
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) Y := by
  let D := referenceLatticeDatum χ B hB N
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let V := referenceLatticeVolume B
  let hV := (referenceLatticeVolume_pos B hB).ne'
  have hK : referenceLatticeCarrierGMT20WardGaussianKernel P D V = referenceLatticeCarrierFullKernel D := by
    have hi := referenceLatticeCarrierGMT20WardGaussianKernel_inv_of_volume P D hV rfl
    simp only [hZ, hΔ, Real.sqrt_one, mul_one, Complex.ofReal_one, inv_one, one_smul] at hi
    have he := congrArg Inv.inv hi
    rw [Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hV)),
      Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullKernelDet_ne_zero D))] at he
    exact he
  have hI : referenceLatticeCarrierGMT20WardInteraction P D (referenceLatticePeriodicMomentum B) =
      referenceLatticeCarrierInteraction D (P.bareQuartic : ℂ) v := by
    simp [referenceLatticeCarrierGMT20WardInteraction, hZ, v]
  unfold referenceLatticeGMT20WardInsertion referenceLatticeCarrierGMT20WardInsertion
    referenceLatticeCarrierWardInsertion
  dsimp only [D, V] at hK hI
  have hEq {K L : Matrix (Fin _) (Fin _) ℂ} (hK : K.det ≠ 0) (hL : L.det ≠ 0)
      (he : K = L) {I J : Algebra _} (he' : I = J)
      (hIe : GrassmannEven I) (hIs : grassmannScalarPart _ I = 0)
      (hJe : GrassmannEven J) (hJs : grassmannScalarPart _ J = 0) :
      gaussianExpectation K hK (grassmannExp I hIe hIs * Y) =
        gaussianExpectation L hL (grassmannExp J hJe hJs * Y) := by
    subst L J
    rfl
  exact hEq _ _ hK hI _ _ _ _

/-- The two signs from the ordered GMT20 density bilinears cancel in the covariance. -/
theorem referenceLatticeTwoEdgeCovariance_eq_unit_density
    (P : GMT20WardTorusParameters) (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (ω ν : Bool) (x : ℝ × ℝ) :
    referenceLatticeTwoEdgeCovariance P χ B hB N false ω ν (referenceLatticeWardDualPosition P x) =
      referenceLatticeCarrierWardDensityCovariance (referenceLatticeDatum χ B hB N)
        (P.bareQuartic : ℂ) (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        ω ν x 0 := by
  let D := referenceLatticeDatum χ B hB N
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let W := referenceLatticeCarrierWardInsertion D (P.bareQuartic : ℂ) v
  let W' := referenceLatticeGMT20WardInsertion P χ B hB N
  let X := referenceLatticeCarrierDensity D ω x
  let Y := referenceLatticeCarrierDensity D ν 0
  let X' := referenceLatticeTwoEdgeBilinear P χ B hB N false ω (referenceLatticeWardDualPosition P x)
  let Y' := referenceLatticeTwoEdgeBilinear P χ B hB N false ν 0
  have h0 : referenceLatticeWardDualPosition P 0 = 0 := by
    simp [referenceLatticeWardDualPosition, momentumPairing]
  have hx : X' = -X := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N ω x
  have hy : Y' = -Y := by
    have h := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N ν 0
    rw [h0] at h
    exact h
  have hw (Z : Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) :
      W' Z = W Z := referenceLatticeGMT20WardInsertion_eq_unit_normalization P hZ hΔ χ B hB N Z
  have hn (Z : Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) :
      W (-Z) = - W Z := by
    unfold W referenceLatticeCarrierWardInsertion
    erw [mul_neg, ← gaussianExpectationLinearMap_apply, map_neg, gaussianExpectationLinearMap_apply]
  have hxy : X' * Y' = X * Y := by
    rw [hx, hy]
    exact neg_mul_neg X Y
  have hleft : W' X' = -W X := (hw X').trans ((congrArg W hx).trans (hn X))
  have hright : W' Y' = -W Y := (hw Y').trans ((congrArg W hy).trans (hn Y))
  have hprod : W' (X' * Y') = W (X * Y) := (hw _).trans (congrArg W hxy)
  have h1 : W' 1 = W 1 := hw 1
  change W' (X' * Y') / W' 1 - W' X' * W' Y' / (W' 1) ^ 2 =
    W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2
  rw [hprod, h1, hleft, hright, neg_mul_neg]

end TiltedIsing.Impl.RG
