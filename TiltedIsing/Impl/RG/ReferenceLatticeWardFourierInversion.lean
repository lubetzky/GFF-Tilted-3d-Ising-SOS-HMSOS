-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteX
import TiltedIsing.Impl.RG.ReferenceLatticeUVCarrierDensity
import TiltedIsing.Impl.RG.SharpTwoEdgeWardOneDensity
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import Mathlib.Tactic

/-! # Finite Fourier inversion for the mixed Ward covariance -/

public section

open Classical TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- The dual position chart in GMT20 transfers the native plane wave to the physical
momentum–position pairing on the adapted torus. -/
@[expose] def referenceLatticeWardDualPosition (P : GMT20WardTorusParameters)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  (momentumPairing (P.momentumChart.symm (1, 0)) x,
    momentumPairing (P.momentumChart.symm (0, 1)) x)

private theorem referenceLatticeWardDualPosition_pairing (P : GMT20WardTorusParameters)
    (q x : ℝ × ℝ) :
    momentumPairing (P.momentumChart q) (referenceLatticeWardDualPosition P x) =
      momentumPairing q x := by
  let k := P.momentumChart q
  let M := P.momentumChart.symm.toContinuousLinearMap
  have h : k = k.1 • ((1, 0) : ℝ × ℝ) + k.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hm := congrArg M h
  simp only [map_add, map_smul] at hm
  have hMk : M k = q := P.momentumChart.symm_apply_apply q
  nth_rw 2 [← hMk]
  change momentumPairing k (referenceLatticeWardDualPosition P x) = momentumPairing (M k) x
  rw [hm]
  simp only [referenceLatticeWardDualPosition, momentumPairing, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hM (y : ℝ × ℝ) : M y = P.momentumChart.symm y := rfl
  rw [hM (1, 0), hM (0, 1)]
  ring

/-- At the dual chart position the native ordered density is the negative of the
carrier density. A connected pair therefore carries two cancelling signs. -/
theorem referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeTwoEdgeBilinear P χ B hB N false ω (referenceLatticeWardDualPosition P x) =
      -referenceLatticeCarrierDensity (referenceLatticeDatum χ B hB N) ω x := by
  let D := referenceLatticeDatum χ B hB N
  let q := referenceLatticeModeMomentum B
  let u := referenceUV_colourLinear blackVector (referenceLatticeUVPositionProbe D q ω (-x))
  let v := referenceUV_colourLinear whiteVector (referenceLatticeUVPositionProbe D q ω x)
  have hf (plus : Bool) :
      referenceLatticeGMT20WardField P χ B hB N plus ω (referenceLatticeWardDualPosition P x) =
        ExteriorAlgebra.ι ℂ (if plus then v else u) := by
    have hp (k : ℤ × ℤ) :
        (if plus then Complex.I else -Complex.I) *
            (momentumPairing (P.momentumChart (q k)) (referenceLatticeWardDualPosition P x) : ℂ) =
          referenceLatticeUVRawPhase q k (if plus then x else -x) := by
      rw [referenceLatticeWardDualPosition_pairing]
      cases plus <;> simp [referenceLatticeUVRawPhase, momentumPairing] <;> push_cast <;> ring
    cases plus <;>
      simp only [referenceLatticeGMT20WardField, referenceLatticeCarrierGMT20WardField,
        Bool.false_eq_true, ite_false, ite_true, u, v, referenceUV_colourLinear,
        Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply, map_sum,
        map_smul] <;>
      apply Finset.sum_congr rfl <;> intro i _
    · have hi := hp (referenceLatticeCarrierDecode D i).2.val
      simp only [Bool.false_eq_true, ite_false] at hi
      simp only [referenceLatticeUVPositionProbe, ← hi, psiB, blackVector, ite_smul, zero_smul, D, q]
      rfl
    · have hi := hp (referenceLatticeCarrierDecode D i).2.val
      simp only [ite_true] at hi
      simp only [referenceLatticeUVPositionProbe, ← hi, psiW, whiteVector, ite_smul, zero_smul, D, q]
      rfl
  rw [referenceLatticeTwoEdgeBilinear_density, hf true, hf false]
  have he := referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω (-x)
  rw [neg_neg] at he
  rw [← he]
  simp only [ite_true, Bool.false_eq_true, ite_false, referenceLatticeUVPositionDensity, neg_neg]
  exact generator_anticommute _ v u

/-- The carrier Ward insertion is linear in the inserted Grassmann polynomial. -/
noncomputable def referenceLatticeWardInsertionLinear
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) →ₗ[ℂ] ℂ :=
  (gaussianExpectationLinearMap (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
    (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)).comp
      (LinearMap.mulLeft ℂ (grassmannExp (referenceLatticeCarrierGMT20WardInteraction P D pm)
        (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).1
        (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).2))

private theorem referenceLatticeWardInsertionLinear_apply
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeWardInsertionLinear P D pm vol hvol Y =
      referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol Y := by
  simp only [referenceLatticeWardInsertionLinear, referenceLatticeCarrierGMT20WardInsertion,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, gaussianExpectationLinearMap_apply]

/-- Invariance of a finite Ward insertion under the translation character. -/
private theorem referenceLatticeWardInsertion_eq_zero_of_transfer
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    {m : ℕ} (F : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    (hF : F ∈ pairHomogeneous _ m) (k : ℤ × ℤ) (hk : k ≠ 0)
    (hchar : ∀ σ, grassmannPairScaling (referenceLatticeWardTranslationWeight D σ) F =
      referenceDensityMomentumCharacter σ k • F) :
    referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol F = 0 := by
  let σ : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))
  let t := referenceLatticeWardTranslationWeight D σ
  let K := referenceLatticeCarrierGMT20WardGaussianKernel P D vol
  let E := gaussianExpectationLinearMap K (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
  let I := referenceLatticeCarrierGMT20WardInteraction P D pm
  have hI : grassmannPairScaling t I = I := by
    unfold I referenceLatticeCarrierGMT20WardInteraction
    exact referenceLatticeWardTranslation_interaction D σ _ _
  have hIm : I ∈ pairHomogeneous _ 2 := by
    unfold I referenceLatticeCarrierGMT20WardInteraction
    exact referenceLatticeCarrierInteraction_mem D _ _
  let c := referenceLatticeCarrierGMT20WardModeCovariance P D vol ∘ referenceLatticeCarrierDecode D
  have hK : K⁻¹ = Matrix.diagonal c := by
    apply Matrix.inv_eq_left_inv
    unfold K referenceLatticeCarrierGMT20WardGaussianKernel
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact mul_inv_cancel₀ (referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol _)
  have ht (i) : t i ≠ 0 := by
    unfold t referenceLatticeWardTranslationWeight
    exact referenceDensityMomentumCharacter_ne_zero _ _
  have hpos : 0 < (k.1 : ℝ) * k.1 + (k.2 : ℝ) * k.2 := by
    by_cases h1 : k.1 = 0
    · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
      have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
      nlinarith [mul_self_pos.mpr h2r, mul_self_nonneg (k.1 : ℝ)]
    · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
      nlinarith [mul_self_pos.mpr h1r, mul_self_nonneg (k.2 : ℝ)]
  have hne : referenceDensityMomentumCharacter σ k ≠ 1 := by
    intro h1
    have hn := referenceDensityMomentumCharacter_norm σ k
    rw [h1, norm_one] at hn
    change 1 = Real.exp ((k.1 : ℝ) * k.1 + (k.2 : ℝ) * k.2) at hn
    exact (Real.one_lt_exp_iff.mpr hpos).ne' hn.symm
  have hpow (n : ℕ) : E (I ^ n * F) = 0 := by
    have h := gaussianExpectation_pairScaling K
      (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) c hK t ht
      (mul_mem_pairHomogeneous (pow_mem_pairHomogeneous hIm n) hF)
    rw [map_mul, map_pow, hI, hchar σ, mul_smul_comm,
      ← gaussianExpectationLinearMap_apply, map_smul, smul_eq_mul] at h
    simp only [← gaussianExpectationLinearMap_apply] at h
    change referenceDensityMomentumCharacter σ k * E (I ^ n * F) = E (I ^ n * F) at h
    have he : (referenceDensityMomentumCharacter σ k - 1) * E (I ^ n * F) = 0 := by
      rw [sub_mul, h, one_mul, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  unfold referenceLatticeCarrierGMT20WardInsertion grassmannExp finiteExp
  simp only [← gaussianExpectationLinearMap_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro n _
  change _ • E (I ^ n * F) = 0
  rw [hpow, smul_zero]

private theorem referenceLatticeWardTranslationCharacter_add
    (σ : ℝ × ℝ) (p q : ℤ × ℤ) :
    referenceDensityMomentumCharacter σ p * referenceDensityMomentumCharacter σ q =
      referenceDensityMomentumCharacter σ (p + q) := by
  unfold referenceDensityMomentumCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The connected pairing of two Fourier densities vanishes unless their transfers cancel. -/
theorem referenceLatticeWardConnected_densityFourier_eq_zero
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (a b : Bool) (p q : ℤ × ℤ) (hp : p + q ≠ 0) :
    let X := referenceLatticeCarrierDensityFourier D a p
    let Y := referenceLatticeCarrierDensityFourier D b q
    let W := referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
    W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2 = 0 := by
  intro X Y W
  have hx : X ∈ pairHomogeneous _ 1 := referenceLatticeCarrierDensityFourier_mem D _ _
  have hy : Y ∈ pairHomogeneous _ 1 := referenceLatticeCarrierDensityFourier_mem D _ _
  have hxy : W (X * Y) = 0 := by
    apply referenceLatticeWardInsertion_eq_zero_of_transfer P D pm vol hvol _ (mul_mem_pairHomogeneous hx hy) _ hp
    intro σ
    rw [map_mul, referenceLatticeWardTranslation_densityFourier, referenceLatticeWardTranslation_densityFourier,
      smul_mul_smul_comm, referenceLatticeWardTranslationCharacter_add]
  have hprod : W X * W Y = 0 := by
    by_cases h : p = 0
    · have hq : q ≠ 0 := by simpa [h] using hp
      have hY : W Y = 0 := referenceLatticeWardInsertion_eq_zero_of_transfer
        P D pm vol hvol _ hy _ hq (fun σ => referenceLatticeWardTranslation_densityFourier D σ b q)
      rw [hY, mul_zero]
    · have hX : W X = 0 := referenceLatticeWardInsertion_eq_zero_of_transfer
        P D pm vol hvol _ hx _ h (fun σ => referenceLatticeWardTranslation_densityFourier D σ a p)
      rw [hX, zero_mul]
  rw [hxy, hprod, zero_div, zero_div, sub_zero]

private noncomputable def referenceLatticeWardPairing {n : ℕ}
    (E : Algebra n →ₗ[ℂ] ℂ) (X Y : Algebra n) : ℂ :=
  E (X * Y) / E 1 - E X * E Y / (E 1) ^ 2

private theorem referenceLatticeWardPairing_sum_left {n : ℕ} {ι : Type*}
    (E : Algebra n →ₗ[ℂ] ℂ) (s : Finset ι) (c : ι → ℂ) (X : ι → Algebra n) (Y : Algebra n) :
    referenceLatticeWardPairing E (∑ i ∈ s, c i • X i) Y =
      ∑ i ∈ s, c i * referenceLatticeWardPairing E (X i) Y := by
  simp only [referenceLatticeWardPairing, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul, smul_eq_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem referenceLatticeWardPairing_sum_right {n : ℕ} {ι : Type*}
    (E : Algebra n →ₗ[ℂ] ℂ) (s : Finset ι) (c : ι → ℂ) (X : Algebra n) (Y : ι → Algebra n) :
    referenceLatticeWardPairing E X (∑ i ∈ s, c i • Y i) =
      ∑ i ∈ s, c i * referenceLatticeWardPairing E X (Y i) := by
  simp only [referenceLatticeWardPairing, Finset.mul_sum, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The finite mixed covariance in the dual chart is the Fourier sum of the
actual connected transfers with one inverse area.

Statement ([`sec:height-covariance`]).
Periods and the cutoff are fixed, both chiralities are allowed, and all periodic
transfers of retained modes enter, including zero. The Fourier phase is the
carrier phase on the adapted period torus and the covariance is the actual
GMT20-normalized connected two-density insertion. -/
theorem referenceLatticeTwoEdgeCovariance_mixed_eq_fourierSum
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
        (referenceLatticeWardDualPosition P x) =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        ∑ p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N),
          referenceLatticeDifferencePhase B x p * referenceLatticeWardCutoffTransfer P χ B hB N (-p) ω := by
  let D := referenceLatticeDatum χ B hB N
  let pm := referenceLatticePeriodicMomentum B
  let vol := referenceLatticeVolume B
  let hvol := (referenceLatticeVolume_pos B hB).ne'
  let E := referenceLatticeWardInsertionLinear P D pm vol hvol
  let A := fun p => referenceLatticeCarrierDensityFourier D (!ω) p
  let Y := fun p => referenceLatticeCarrierDensityFourier D ω p
  let S := referenceLatticeCarrierDifferenceSet D
  have he (F) : E F = referenceLatticeGMT20WardInsertion P χ B hB N F :=
    referenceLatticeWardInsertionLinear_apply P D pm vol hvol F
  have hleft : referenceLatticeCarrierDensity D (!ω) x =
      ∑ p ∈ S, referenceLatticeDifferencePhase B x p • A p := rfl
  have hright : referenceLatticeCarrierDensity D ω 0 = ∑ p ∈ S, (1 : ℂ) • Y p := by
    change (∑ p ∈ S, referenceLatticeDifferencePhase B 0 p • Y p) = _
    apply Finset.sum_congr rfl
    intro p _
    simp [referenceLatticeDifferencePhase]
  have hz : referenceLatticeWardDualPosition P 0 = 0 := by
    simp [referenceLatticeWardDualPosition, momentumPairing]
  have hc : referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
        (referenceLatticeWardDualPosition P x) =
      referenceLatticeWardPairing E (referenceLatticeCarrierDensity D (!ω) x)
        (referenceLatticeCarrierDensity D ω 0) := by
    let X := referenceLatticeTwoEdgeBilinear P χ B hB N false (!ω) (referenceLatticeWardDualPosition P x)
    let Z := referenceLatticeTwoEdgeBilinear P χ B hB N false ω 0
    have hPair : referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
          (referenceLatticeWardDualPosition P x) = referenceLatticeWardPairing E X Z := by
      simp only [referenceLatticeTwoEdgeCovariance, referenceLatticeCarrierTwoEdgeCovariance,
        referenceLatticeWardPairing, E, referenceLatticeWardInsertionLinear_apply, X, Z,
        referenceLatticeTwoEdgeBilinear, D, pm, vol, hvol]
    rw [hPair]
    have hX := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N (!ω) x
    have hY := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N ω (0 : ℝ × ℝ)
    rw [hz] at hY
    rw [show X = _ from hX, show Z = _ from hY]
    simp [referenceLatticeWardPairing, D]
  rw [hc, hleft, hright, referenceLatticeWardPairing_sum_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [referenceLatticeWardPairing_sum_right]
  simp only [one_mul]
  have hn : -p ∈ S := referenceLattice_neg_mem_differenceSet χ B hB N hp
  rw [Finset.sum_eq_single_of_mem (-p) hn]
  · have hT : referenceLatticeWardCutoffTransfer P χ B hB N (-p) ω =
        (vol : ℂ) * referenceLatticeWardPairing E (A p) (Y (-p)) := by
      unfold referenceLatticeWardCutoffTransfer
      dsimp only
      have h0 : referenceLatticeWardTransferSources (-p) ω 0 = {⟨!ω, -(-p), 1⟩} := by
        simp [referenceLatticeWardTransferSources]
      have h1 : referenceLatticeWardTransferSources (-p) ω 1 = {⟨ω, -p, 1⟩} := by
        simp [referenceLatticeWardTransferSources]
      rw [h0, h1]
      simp only [referenceLatticeWardPairing, he, referenceLatticeCarrierSourceInsertion,
        Finset.sum_singleton, one_smul, neg_neg, A, Y]
      rfl
    rw [hT]
    have hv : (vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol
    change _ = (vol : ℂ)⁻¹ * (_ * ((vol : ℂ) * _))
    field_simp
  · intro q _ hq
    unfold referenceLatticeWardPairing
    simp only [E, referenceLatticeWardInsertionLinear_apply]
    exact referenceLatticeWardConnected_densityFourier_eq_zero P D pm vol hvol (!ω) ω p q
      (fun h => hq (eq_neg_of_add_eq_zero_right h))

end TiltedIsing.Impl.RG
