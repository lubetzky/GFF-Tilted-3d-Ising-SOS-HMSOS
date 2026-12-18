-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodMixedLog
public import TiltedIsing.Impl.RG.NativeFixedPeriodAnnularWardReadout
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.RG.ReferenceLatticeNormalizationDictionary
import TiltedIsing.Impl.Reference.C3WardCarrierExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-! # The finite mixed logarithm on the honeycomb Ward carrier -/

public section

open scoped BigOperators FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Height

private theorem packet9_finiteAlgebraMixedLog
    {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Algebra ℚ B] [FiniteDimensional ℂ B]
    {m : ℕ} (hm : 0 < m) (E₀ : B →ₗ[ℂ] ℂ) (V : B) (A : Fin m → B)
    (hNil : ∀ t : Fin m → ℂ, IsNilpotent (V + ∑ i, t i • A i)) :
    let Z (t : Fin m → ℂ) := E₀ (IsNilpotent.exp (V + ∑ i, t i • A i))
    let W (S : Finset (Fin m)) := E₀ (IsNilpotent.exp V * ∏ i ∈ S, A i)
    Z 0 ≠ 0 →
      gmt20MixedDerivative (fun t => Complex.log (Z t / Z 0)) =
        referenceTorus_terminalCoefficient W (W ∅) := by
  classical
  intro Z W hZ
  let F₀ : (Fin m → ℂ) →ₗ[ℂ] B :=
    { toFun := fun t => ∑ i, t i • A i
      map_add' := fun x y => by
        change (∑ i, (x i + y i) • A i) = (∑ i, x i • A i) + ∑ i, y i • A i
        simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        change (∑ i, (c * x i) • A i) = c • (∑ i, x i • A i)
        rw [Finset.smul_sum]
        simp only [smul_smul] }
  let E : B →L[ℂ] ℂ := E₀.toContinuousLinearMap
  let F : (Fin m → ℂ) →L[ℂ] B := F₀.toContinuousLinearMap
  have hF (i : Fin m) : F (Pi.single i 1) = A i := by
    change (∑ j, (Pi.single i 1 : Fin m → ℂ) j • A j) = A i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hexp (x : B) (hx : IsNilpotent x) : NormedSpace.exp x = IsNilpotent.exp x := by
    obtain ⟨k, hk⟩ := hx
    rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
    refine tsum_eq_sum (s := Finset.range k) fun j hj => ?_
    have hkj : k ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hkj hk, smul_zero]
  have hpart (t : Fin m → ℂ) : Z t = E (NormedSpace.exp (V + F t)) :=
    congrArg E (hexp _ (hNil t)).symm
  have hvac : Z 0 = E (NormedSpace.exp V) := by simpa only [map_zero, add_zero] using hpart 0
  have hVexp := hexp V (by simpa using hNil 0)
  have hW (S : Finset (Fin m)) :
      W S = E (NormedSpace.exp V * ∏ i ∈ S, F (Pi.single i 1)) := by
    simp only [hF, hVexp]
    rfl
  have hW0 : W ∅ = E (NormedSpace.exp V) := by rw [hW, Finset.prod_empty, mul_one]
  unfold gmt20MixedDerivative
  rw [hvac]
  simp_rw [hpart]
  rw [hW0, funext hW]
  exact packet9_mixedAffineExpLog_eq_terminalCoefficient hm E V F (hvac ▸ hZ)

private theorem packet9_evenMixedLog
    {n m : ℕ} (hm : 0 < m) (E₀ : Algebra n →ₗ[ℂ] ℂ)
    (V : Algebra.even n) (A : Fin m → Algebra.even n)
    (hV : grassmannScalarPart n (V : Algebra n) = 0)
    (hA : ∀ i, grassmannScalarPart n (A i : Algebra n) = 0) :
    let Z (t : Fin m → ℂ) := E₀ (IsNilpotent.exp ((V : Algebra n) +
      ∑ i, t i • (A i : Algebra n)))
    let W (S : Finset (Fin m)) := E₀ (IsNilpotent.exp (V : Algebra n) *
      ((∏ i ∈ S, A i : Algebra.even n) : Algebra n))
    Z 0 ≠ 0 →
      gmt20MixedDerivative (fun t => Complex.log (Z t / Z 0)) =
        referenceTorus_terminalCoefficient W (W ∅) := by
  classical
  intro Z W hZ
  let B := ↥(Algebra.even n)
  letI : FiniteDimensional ℂ (Algebra n) := Module.Finite.of_basis (monomialBasis n)
  let E := (Algebra.even n).val
  letI finiteB : FiniteDimensional ℂ B :=
    FiniteDimensional.of_injective E.toLinearMap Subtype.val_injective
  have hnil (t : Fin m → ℂ) : IsNilpotent (V + ∑ i, t i • A i) := by
    have hX : IsNilpotent (E (V + ∑ i, t i • A i)) := by
      apply grassmannEven_zeroScalar_isNilpotent _ (V + ∑ i, t i • A i).property
      change grassmannScalarPart n (E (V + ∑ i, t i • A i)) = 0
      simp only [map_add, map_sum, map_smul, E, Subalgebra.val_apply, hV, hA,
        smul_zero, Finset.sum_const_zero, add_zero]
    obtain ⟨k, hk⟩ := hX
    exact ⟨k, Subtype.ext (by exact hk)⟩
  have hVnil : IsNilpotent V := by simpa using hnil 0
  have hpart (t : Fin m → ℂ) : Z t =
      (E₀.comp E.toLinearMap) (IsNilpotent.exp (V + ∑ i, t i • A i)) := by
    simp only [Z, LinearMap.comp_apply, AlgHom.toLinearMap_apply, (hnil t).map_exp E,
      map_add, map_sum, map_smul, E, Subalgebra.val_apply]
  have hW (S : Finset (Fin m)) : W S =
      (E₀.comp E.toLinearMap) (IsNilpotent.exp V * ∏ i ∈ S, A i) := by
    simp only [W, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hVnil.map_exp E,
      E, Subalgebra.val_apply]
  simp_rw [hpart]
  rw [funext hW]
  have hZ' : (E₀.comp E.toLinearMap) (IsNilpotent.exp (V + ∑ i, (0 : Fin m → ℂ) i • A i)) ≠ 0 := by
    rw [← hpart 0]
    exact hZ
  let nr : NormedCommRing B :=
    { firstSourceFiniteAlgebraNormedRing B with toCommRing := inferInstance }
  exact @packet9_finiteAlgebraMixedLog B nr (firstSourceFiniteAlgebraNormedAlgebra B)
    (firstSourceFiniteAlgebra_complete B) _ finiteB m hm (E₀.comp E.toLinearMap) V A hnil hZ'

/-- The mixed logarithm of the finite Ward generating function is the
terminal coefficient of its finite marked carrier moments. -/
theorem packet9_carrierMixedLog_eq_terminalCoefficient
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource) :
    let W S := (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D J S)).eval g
    let Z (t : Fin m → ℂ) :=
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
        (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v +
          ∑ i, t i • referenceLatticeCarrierSourceInsertion D (J i)))
    Z 0 ≠ 0 →
      gmt20MixedDerivative (fun t => Complex.log (Z t / Z 0)) =
        referenceTorus_terminalCoefficient W (W ∅) := by
  classical
  intro W Z hZ
  let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
  let E := gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
  let V : Algebra.even n := ⟨referenceLatticeCarrierInteraction D g v,
    (referenceLatticeCarrierInteraction_even_zeroScalar D g v).1⟩
  let A (i : Fin m) : Algebra.even n := ⟨referenceLatticeCarrierSourceInsertion D (J i),
    (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩
  have hM (S : Finset (Fin m)) : W S =
      E (IsNilpotent.exp (V : Algebra n) *
        ((∏ i ∈ S, A i : Algebra.even n) : Algebra n)) := by
    change (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D J S)).eval g = _
    rw [referenceLatticeCarrierInsertionPolynomial_eval]
    change referenceLatticeCarrierWardInsertion D g v
      (referenceLatticeCarrierHigherSourceProduct D J S) =
        gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
          (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) *
            referenceLatticeCarrierHigherSourceProduct D J S)
    rw [referenceLatticeCarrierWardInsertion, grassmannExp_eq_nilpotent_exp,
      ← referenceLatticeCarrierFullKernel_inv_transpose,
      gaussianCovarianceFunctional_eq_gaussianExpectation, gaussianExpectationLinearMap_apply]
  rw [funext hM]
  exact packet9_evenMixedLog hm E V A
    (referenceLatticeCarrierInteraction_even_zeroScalar D g v).2
    (fun i => (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).2) hZ

private theorem packet9_profileInsertion_add
    (P : GMT20Parameters) (L : ℝ) (N : ℤ) (J K : ℤˣ → ℝ × ℝ → ℂ) :
    gmt20NativeProfileInsertion P packet7C3UVProfile L N (fun w q => J w q + K w q) =
      gmt20NativeProfileInsertion P packet7C3UVProfile L N J +
      gmt20NativeProfileInsertion P packet7C3UVProfile L N K := by
  simp only [gmt20NativeProfileInsertion, add_smul, Finset.sum_add_distrib, smul_add]

private theorem packet9_profileInsertion_eq_sum_chirality
    (P : GMT20Parameters) (L : ℝ) (N : ℤ) (J : ℤˣ → ℝ × ℝ → ℂ) :
    gmt20NativeProfileInsertion P packet7C3UVProfile L N J =
      ∑ ω : Bool, gmt20NativeProfileInsertion P packet7C3UVProfile L N
        (fun w q => if w = packet9WardUnit ω then J w q else 0) := by
  rw [Fintype.sum_bool, ← packet9_profileInsertion_add]
  congr 1
  funext w q
  rcases Int.units_eq_one_or w with rfl | rfl <;> simp [packet9WardUnit]

/-- At each finite cutoff with nonzero vacuum, the native normalized
mixed logarithm equals the annular connected coefficient on the square
honeycomb carrier. Each source is transported in the original length
units, and the reference coupling is the native coupling divided by the
chart discriminant. -/
theorem packet9_nativeFiniteCumulant_eq_fullWardAnnularCutoff
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (u : ℝ) (c : Fin 3 → Bool → ℂ) {m : ℕ} (hm : 0 < m)
    (a : Fin m → EdgeSourceProfiles) (k : ℕ+)
    (hcomp : ∀ i ω, HasCompactSupport
      (𝓕 (packet9FullWardReferenceTest G u c (a i) k ω : ReferenceSamplingPlane → ℂ)))
    (hVac : packet9FinitePartition G u L (N : ℤ) ≠ 0) :
    packet9FiniteCumulant G u
        (fun i ω => packet9TransportedSourceR c (a i) k ω) L N =
      referenceLatticeHigherAnnularCutoff
        (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one)
        G.shell.referenceLatticeProfile (L • 1) hB
        (fun i ω => packet9FullWardReferenceTest G u c (a i) k ω) hcomp N
        ((u : ℂ) / ((packet7C3Parameters G).discriminant : ℂ)) := by
  classical
  let P₀ := packet7C3Parameters G
  let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
  let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
  let J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
    fun i ω => packet9TransportedSourceR c (a i) k ω
  let Jhat := packet9BareProfileFourier J (packet9InitialDensity G u)
  let A : Fin m → ReferenceDensityTorusSource := fun i =>
    referenceLatticeAnnularSource (L • 1) hB
      (fun ω => packet9FullWardReferenceTest G u c (a i) k ω) (hcomp i)
  let g : ℂ := (u : ℂ) / (P₀.discriminant : ℂ)
  let v := gmt20NativeUVTransfer packet7Gaussian L
  have htest (i : Fin m) :
      F (gmt20NativeProfileInsertion P₀ packet7C3UVProfile L N (Jhat i)) =
        referenceLatticeCarrierSourceInsertion D (A i) := by
    rw [packet9_profileInsertion_eq_sum_chirality]
    exact packet9_nativeChiralSources_eq_carrierAnnularInsertion
      G hχ L hL hB N u c (a i) k (hcomp i)
  let Z (t : Fin m → ℂ) :=
    gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
      (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v +
        ∑ i, t i • referenceLatticeCarrierSourceInsertion D (A i)))
  have hpart (t : Fin m → ℂ) :
      gmt20SignedFinitePartition P₀ packet7C3UVProfile packet7Gaussian (u : ℂ)
        Jhat L N t = Z t := by
    have hread := packet9_signedFinitePartition_eq_fullWard_of_profile
      G hχ L hL hB N (u : ℂ) Jhat t
    simpa only [P₀, D, F, g, v, Z, htest] using hread
  have hZ : Z 0 ≠ 0 := by
    rw [← hpart, gmt20SignedFinitePartition_zero]
    exact hVac
  have hv (p : ℤ × ℤ) :
      (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (L • 1) p) = v p := by
    rw [packet7C3WardGaussian_eq_native P 1 zero_lt_one L hL p]
    rfl
  unfold packet9FiniteCumulant gmt20FiniteCutoffCumulant
  change gmt20MixedDerivative (fun t =>
    Complex.log (gmt20SignedFinitePartition P₀ packet7C3UVProfile packet7Gaussian (u : ℂ)
      Jhat L N t / gmt20SignedFinitePartition P₀ packet7C3UVProfile packet7Gaussian (u : ℂ)
      Jhat L N 0)) = _
  simp_rw [hpart]
  rw [packet9_carrierMixedLog_eq_terminalCoefficient D g v hm A hZ]
  unfold referenceLatticeHigherAnnularCutoff
  simp_rw [hv]
  rfl

end TiltedIsing.Impl.RG.Weak51
