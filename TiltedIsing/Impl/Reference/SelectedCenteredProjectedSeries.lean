-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
public import TiltedIsing.Impl.Reference.ContinuumNativeBilinear
import all TiltedIsing.Impl.Reference.ReceivingSeries
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.ReceivingScalar
import Mathlib.Tactic

/-! # The signed projected series on the localized native input -/

public section

open Filter PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

noncomputable local instance projectedSeriesFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance projectedSeriesRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance projectedSeriesAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

/-- The ordinary incoming action after a single field division, with a
smooth position-space representative of the kinetic subtraction. -/
@[expose] noncomputable def nativeCenteredPositionInput (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let z := nativeStepRatio D g j
  rescaleEven (1+z)⁻¹
    (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L -
      nativeCenteredKinetic P c L j z)

private theorem nativeCenteredPositionInput_even (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    parityMap _ (nativeCenteredPositionInput D g L j) = nativeCenteredPositionInput D g L j := by
  unfold nativeCenteredPositionInput
  simp only [parityMap_rescaleEven, map_sub, parityMap_gmt20NativePotential, nativeCenteredKinetic,
    map_smul, map_sum, map_mul, parityMap_phiMode, neg_mul_neg]

/-- Each centered source uses the finite probe phase at the same
period as the root atom. -/
theorem nativeReceivingBilinear_centeredAtom_eq_sub_contact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hd : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let X := nativeReceivingBilinear D g w L j (MeasureTheory.VectorMeasure.dirac x 1)
    let p := adaptedMode L (0, 0)
    X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j =
      nativeReceivingBilinear D g w L j
        (MeasureTheory.VectorMeasure.dirac x 1 -
          MeasureTheory.VectorMeasure.dirac 0 (sourceBilinearPhase p p x)) := by
  intro X p
  rw [show nativeOutgoingProbe D g w L j X = sourceBilinearPhase p p x by
    rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn hd]
    simp only [MeasureTheory.VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, p]]
  exact (nativeReceivingBilinear_sub_contact D g w L j
    (MeasureTheory.VectorMeasure.dirac x 1) (sourceBilinearPhase p p x)).symm

private theorem nativeReceivingBilinear_even (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (μ : MeasureTheory.VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) :
    parityMap _ (nativeReceivingBilinear D g w L j μ) = nativeReceivingBilinear D g w L j μ := by
  unfold nativeReceivingBilinear
  simp only [map_smul, map_sum, map_mul, parityMap_phiMode, neg_mul_neg]

private theorem nativeReceivingLowModeProjection_scalarPart (c L : ℝ) (j : ℕ)
    (X : Alg (irDim c L)) : scalarPart (nativeReceivingLowModeProjection c L j X) = scalarPart X := by
  change (basis _).repr (torus _ X) ∅ = (basis _).repr X ∅
  rw [repr_torus, Finset.prod_empty, one_mul]

private theorem nativeReceivingLowModeProjection_logInsertion (c L : ℝ) (j : ℕ)
    (W J : Alg (irDim c L)) :
    let Q := nativeReceivingLowModeProjection c L j
    Q (gmt20NativeLogInsertion W J) = gmt20NativeLogInsertion (Q W) (Q J) := by
  intro Q
  have hS : ∀ Y, scalarPart (Q Y) = scalarPart Y :=
    nativeReceivingLowModeProjection_scalarPart c L j
  have hI : Q (inverseWeight W) = inverseWeight (Q W) := by
    simp only [inverseWeight, map_smul, map_sum, map_pow, map_sub, map_one, hS]
  change Q (inverseWeight W * J - algebraMap ℂ _ (scalarPart (inverseWeight W * J))) = _
  rw [map_sub, map_mul, hI, AlgHom.commutes, ← hS (inverseWeight W * J), map_mul, hI]
  rfl

/-- The rooted Gaussian coefficient of the centered atom on the localized
incoming action. The ordinary activity order counts the unmarked blocks. -/
@[expose] noncomputable def nativeCenteredProjectedCumulant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V : Alg (irDim (packet7InitialRadius D) L)) (r : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let X := splitAlg (substitute (nativeCenteredPositionInput D g L j))
  let J := splitAlg (substitute (rescaleEven (nativeDivisor D g j)⁻¹ V))
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
    (Fin.cons J (fun _ : Fin r => X)))

private theorem coeff_localizedMarkedSeries_eq_rootedCumulant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V : Alg (irDim (packet7InitialRadius D) L)) (hV : parityMap _ V = V) (r : ℕ) :
    coeff r (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
      (substitute (nativeCenteredPositionInput D g L j))
      (substitute (rescaleEven (nativeDivisor D g j)⁻¹ V))) =
        nativeCenteredProjectedCumulant D g L j V r := by
  let X := substitute (nativeCenteredPositionInput D g L j)
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
  let C := nativeReceivingCovariance D g L j
  have hX : parityMap _ (splitAlg X) = splitAlg X := by
    rw [show splitAlg X = ExteriorAlgebra.map _ (ExteriorAlgebra.map _
      (nativeCenteredPositionInput D g L j)) from rfl,
      parityMap_exteriorMap, parityMap_exteriorMap, nativeCenteredPositionInput_even]
  have hJ : parityMap _ (splitAlg J) = splitAlg J :=
    parityMap_split_substitute_rescaleEven _ hV
  let F : Fin (r+1) → GaussianExternalAlgebra _ _ :=
    Fin.cons (splitAlg J) (fun _ : Fin r => splitAlg X)
  have hcomm (i k : Fin (r+1)) : Commute (F i) (F k) := by
    apply gaussianExternal_commute_of_parity
    refine Fin.cases (motive := fun i => parityMap _ (F i) = F i) ?_ (fun i => ?_) i
    · exact hJ
    · exact hX
  have hlabels : Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X) = F ∘ finRotate (r+1) := by
    calc
      _ = Fin.snoc (fun _ : Fin r => splitAlg X) (splitAlg J) := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
      _ = _ := Fin.snoc_eq_cons_rotate _ _
  change coeff r (markedStepLogSeries (partialWick C) X J) = _
  rw [coeff_markedStepLogSeries_partialWick_eq_cumulant _ _ _ hX hJ, hlabels,
    referenceUV_gaussianCovarianceJointCumulant_equiv (Matrix.diagonal C) F hcomm]
  rfl

private theorem nativeReceivingLowModeProjection_weight_eq (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let F := partialWick (nativeReceivingCovariance D g L j)
    Q (F (expTrunc (substitute (nativeCenteredPositionInput D g L j)))) =
      Q (F (nativeReceivingWeight D g L j)) := by
  classical
  intro c Q F
  let P := packet7C3Parameters D
  let z := nativeStepRatio D g j
  let U := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
  have hrestrict : ∀ Y, Q (F (Q Y)) = Q (F Y) := by
    apply partialWick_lowModeProjection
    exact P.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j z
  have hInput : Q (gmt20NativeShellInput P c L z U) = Q (nativeCenteredPositionInput D g L j) := by
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    have hK : Q K = Q (nativeCenteredKinetic P c L j z) :=
      masked_localKinetic_eq P (packet7Radius_pos D) L j z
    have hR (Y : Alg (irDim c L)) : Q (rescaleEven (1+z)⁻¹ Y) =
        rescaleEven (1+z)⁻¹ (Q Y) :=
      torus_rescale (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) (1+z)⁻¹ Y
    change Q (rescaleEven (1+z)⁻¹ (U - K)) =
      Q (rescaleEven (1+z)⁻¹ (U - nativeCenteredKinetic P c L j z))
    simp only [hR, map_sub, hK]
  have hSub (Y : Alg (irDim c L)) : Q (substitute Y) = substitute (Q Y) :=
    torus_substitute_of_mode (fun a => if a ∈ lowShellModes c L j then 1 else 0) Y
  have hexp (Y : Alg (irDim c L)) : Q (expTrunc (substitute Y)) =
      expTrunc (substitute (Q Y)) := by
    simp only [expTrunc, map_sum, map_smul, map_pow, hSub]
  rw [← hrestrict, ← hrestrict (nativeReceivingWeight D g L j)]
  change Q (F (Q (expTrunc (substitute (nativeCenteredPositionInput D g L j))))) =
    Q (F (Q (expTrunc (substitute (gmt20NativeShellInput P c L z U)))))
  rw [hexp, hexp, hInput]

/-- Summing the positive ordinary orders of the rooted cumulant gives
every projected coordinate of the actual finite insertion. The
normalizing vacuum is the one on the native shell, and the zero
ordinary order is removed on the same field carrier. -/
theorem nativeInteractionInsertion_projected_hasSum_of_rootedCumulants
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V : Alg (irDim (packet7InitialRadius D) L)) (hV : parityMap _ V = V)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let A := nativeCenteredProjectedCumulant D g L j V
    (∀ u, Summable (fun r => ‖b.coord u (Q (A (r+1)))‖)) →
    ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      HasSum (fun r => b.coord u (Q (A (r+1))))
        (b.coord u (Q (nativeInteractionInsertion D g L j V))) := by
  classical
  intro c Q b A hs u hu
  let F := partialWick (nativeReceivingCovariance D g L j)
  let E := Q.toLinearMap.comp F
  let X := substitute (nativeCenteredPositionInput D g L j)
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
  let R := markedStepLogSeries F X J
  let S := markedStepLogSeries E X J
  have hX : scalarPart X = 0 := by
    have h' := scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV hIR
    simp only [X, scalarPart_substitute, nativeCenteredPositionInput, scalarPart_rescaleEven,
      map_sub, h', nativeCenteredKinetic, map_smul, map_sum, scalarPart_mul, scalarPart_phiMode,
      mul_zero, Finset.sum_const_zero, smul_zero, sub_zero]
  have hE : E 1 = 1 := by simp [E, F, partialWick_one]
  have hmap : ∀ r, coeff r S = Q (coeff r R) := by
    intro r
    let M := firstSourceExternalMomentSeries F X
    let H := markedStepMomentSeries F X J
    let q := PowerSeries.map Q.toRingHom
    have hM : firstSourceExternalMomentSeries E X = q M := by
      ext n
      simp [E, M, q, firstSourceExternalMomentSeries]
    have hH : markedStepMomentSeries E X J = q H := by
      ext n
      simp [E, H, q, markedStepMomentSeries, firstSourceExternalMomentSeries]
    have hZ : constantCoeff M = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [M, F, firstSourceExternalMomentSeries, partialWick_one]
    have hunit : IsUnit (q M) := by
      apply isUnit_iff_constantCoeff.mpr
      rw [← coeff_zero_eq_constantCoeff_apply]
      change IsUnit (coeff 0 (PowerSeries.map Q.toRingHom M))
      rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hZ, map_one]
      exact isUnit_one
    have he : S = q R := by
      apply hunit.mul_left_cancel
      rw [← hM, momentSeries_mul_markedStepLogSeries E hE, hH, hM, ← map_mul]
      exact congrArg q (momentSeries_mul_markedStepLogSeries F (partialWick_one _) X J).symm
    rw [he, coeff_map]
    rfl
  have hcoeff (r : ℕ) : coeff r S = Q (A r) := by
    rw [hmap]
    exact congrArg Q (coeff_localizedMarkedSeries_eq_rootedCumulant D g L j V hV r)
  have hsumCoord (v : Finset (Fin (4*irDim c L))) :
      Summable (fun r => ‖b.coord v (coeff r S)‖) :=
    (summable_nat_add_iff 1).mp (by simpa only [hcoeff] using hs v)
  have hsum : Summable (fun r => ‖coeff r S‖) := by
    refine (summable_sum (fun v (_ : v ∈ Finset.univ) => (hsumCoord v).mul_right ‖b v‖))
      |>.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro r
    conv_lhs => rw [← b.sum_repr (coeff r S)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => norm_smul_le _ _)
  have hWeight : Q (F (expTrunc X)) = Q (F (nativeReceivingWeight D g L j)) :=
    nativeReceivingLowModeProjection_weight_eq D g L j
  have hVac' : scalarPart (E (expTrunc X)) ≠ 0 := by
    change scalarPart (Q (F (expTrunc X))) ≠ 0
    rw [hWeight]
    exact (nativeReceivingLowModeProjection_scalarPart c L j (F (nativeReceivingWeight D g L j))).trans_ne hVac
  have hRead := markedStepLog_hasSum_of_summable E hE hX J hVac' hsum u
  have hTail := (hasSum_nat_add_iff' 1).mpr hRead
  simp only [Finset.sum_range_one, coeff_zero_markedStepLogSeries, map_sub,
    coord_algebraMap_of_nonempty hu, sub_zero] at hTail
  have hFree := logInsertion_mul_of_vacuum (W := (1 : Alg (irDim c L)))
    (by rw [scalarPart_one]; exact one_ne_zero) (E J)
  rw [one_mul] at hFree
  rw [← show b.coord u (gmt20NativeLogInsertion 1 (E J)) = b.coord u (E J) by
        rw [hFree, map_sub, coord_algebraMap_of_nonempty hu, sub_zero],
      ← map_sub, logInsertion_sub_free_eq E hE (expTrunc X) J hVac'] at hTail
  change HasSum (fun r => b.coord u (coeff (r+1) S)) _ at hTail
  simp_rw [hcoeff] at hTail
  have hout : Q (nativeInteractionInsertion D g L j V) =
      gmt20NativeLogInsertion (E (expTrunc X))
        (E ((expTrunc X - 1) * J) - E (expTrunc X - 1) * E J) := by
    change nativeReceivingLowModeProjection (packet7InitialRadius D) L j
      (nativeInteractionInsertion D g L j V) = _
    rw [nativeInteractionInsertion_lowModes_eq_localizedKinetic,
      nativeReceivingLowModeProjection_logInsertion]
    simp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_sub, map_mul, X, J, nativeCenteredPositionInput, F, Q]
    rfl
  rw [hout]
  exact hTail

/-- The rooted resummation specialized to the actual atom centered by
the incoming probe at the same finite period. -/
theorem nativeCenteredAtom_projected_hasSum_of_rootedCumulants
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let X := nativeReceivingBilinear D g w L j (MeasureTheory.VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let A := nativeCenteredProjectedCumulant D g L j V
    (∀ u, Summable (fun r => ‖b.coord u (Q (A (r+1)))‖)) →
    ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      HasSum (fun r => b.coord u (Q (A (r+1))))
        (b.coord u (Q (nativeInteractionInsertion D g L j V))) := by
  intro c Q b X V A
  have hV : parityMap _ V = V := by
    simp only [V, X, map_sub, map_smul, nativeReceivingBilinear_even, parityMap_nativeSourceUnit]
  exact nativeInteractionInsertion_projected_hasSum_of_rootedCumulants D g L j V hV hUV hIR hVac

end TiltedIsing.Impl.Reference.Packet7R1
