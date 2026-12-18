-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredResponse
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
public import TiltedIsing.Impl.RG.ReferenceUVContractionCumulant
import all TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Tactic

/-! # Connected coefficients of the selected centered readout

For the scalar pencil test, only the vacuum and the signed outgoing
pair are needed to identify the normalized logarithm.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem parityMap_stepLogCoefficient {m : ℕ} (C : Fin m → ℂ)
    {X : Alg m} (hX : parityMap _ X = X) (n : ℕ) :
    parityMap _ (stepLogCoefficient C X n) = stepLogCoefficient C X n := by
  rw [stepLogCoefficient]
  rw [firstSourceOrdinaryLogCoefficient_map_algHom]
  congr 1
  ext r
  rw [PowerSeries.coeff_map]
  simp [firstSourceExternalMomentSeries, parityMap_partialWick, hX]

private theorem coord_parityMap {m : ℕ} (S : Finset (Fin (4*m))) (X : Alg m) :
    (basis m).coord S (parityMap _ X) = (-1 : ℂ) ^ S.card * (basis m).coord S X := by
  change ((basis m).coord S ∘ₗ (parityMap _).toLinearMap) X =
    (((-1 : ℂ) ^ S.card) • (basis m).coord S) X
  apply DFunLike.congr_fun
  apply (basis m).ext
  intro T
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parityMap_basis, map_smul, coord_basis,
    smul_eq_mul, LinearMap.smul_apply]
  split_ifs with h <;> simp [h]

private theorem coord_eq_zero_of_parity_of_odd {m : ℕ}
    {S : Finset (Fin (4*m))} (hS : Odd S.card) {X : Alg m} (hX : parityMap _ X = X) :
    (basis m).coord S X = 0 := by
  have h := coord_parityMap S X
  rw [hX, hS.neg_one_pow, neg_one_mul] at h
  linear_combination h / 2

private theorem coord_keepPair {m : ℕ} (T S : Finset (Fin (4*m))) (X : Alg m) :
    (basis m).coord S (torus (fun i => if i ∈ T then 1 else 0) X) =
      if S ⊆ T then (basis m).coord S X else 0 := by
  classical
  let F := torus (fun i : Fin (4*m) => if i ∈ T then 1 else 0)
  let R := (basis m).coord S
  have h : R.comp F.toLinearMap = if S ⊆ T then R else 0 := by
    apply (basis m).ext
    intro V
    simp only [F, R, LinearMap.comp_apply, AlgHom.toLinearMap_apply, torus_basis, map_smul,
      smul_eq_mul, coord_basis]
    by_cases hV : V = S
    · subst V
      by_cases hS : S ⊆ T
      · simp [hS, prod_eq_one fun i hi => ite_eq_left (hS hi)]
      · obtain ⟨i, hi, hit⟩ := not_subset.mp hS
        have hz : (∏ i ∈ S, (if i ∈ T then 1 else 0 : ℂ)) = 0 :=
          prod_eq_zero hi (ite_eq_right hit)
        simp [hS, hz]
    · have hSV : S ≠ V := Ne.symm hV
      split_ifs <;> simp [hSV]
  have hX := DFunLike.congr_fun h X
  by_cases hST : S ⊆ T <;> simpa [R, F, hST] using hX

/-- Absolute summability of the vacuum and the specified pair suffices
for a finite normalized readout of an even exponent. Restricting to
these two external generators commutes with the connected logarithm.
All omitted exterior coordinates are killed by restriction or parity. -/
theorem stepLog_coord_pair_of_summable {m : ℕ} (C : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0) (hEven : parityMap _ X = X)
    (T : Finset (Fin (4*m))) (hT : T.card = 2)
    (hVac : Summable fun n => ‖scalarPart (stepLogCoefficient C X n)‖)
    (hPair : Summable fun n => ‖(basis m).coord T (stepLogCoefficient C X n)‖) :
    let W := partialWick C (expTrunc X)
    scalarPart W ≠ 0 ∧
      (basis m).coord T (logNormalized W) =
        ∑' n, (basis m).coord T (stepLogCoefficient C X n) := by
  classical
  intro W
  let R : Alg m →ₐ[ℂ] Alg m := torus (fun i => if i ∈ T then 1 else 0)
  let a := stepLogCoefficient C X
  have hR (S : Finset (Fin (4*m))) (Y : Alg m) :
      (basis m).coord S (R Y) = if S ⊆ T then (basis m).coord S Y else 0 :=
    coord_keepPair T S Y
  have hsum (S : Finset (Fin (4*m))) : Summable fun n => ‖(basis m).coord S (R (a n))‖ := by
    by_cases hST : S ⊆ T
    · simp only [hR, hST, ite_true]
      have hc : S.card ≤ 2 := (card_le_card hST).trans_eq hT
      rcases eq_or_ne S ∅ with rfl | hne
      · exact hVac
      rcases eq_or_ne S T with rfl | hneT
      · exact hPair
      have h₁ : S.card = 1 := by
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hneT⟩)
        have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        omega
      have hz (n : ℕ) : (basis m).coord S (a n) = 0 :=
        coord_eq_zero_of_parity_of_odd (by rw [h₁]; decide) (parityMap_stepLogCoefficient C hEven n)
      simp [hz]
    · simp [hR, hST]
  obtain ⟨hW, hlog⟩ := projectedWeight_logNormalized_of_summable R C hX hsum
  let A : Alg m := ∑ S : Finset (Fin (4*m)), (∑' n, (basis m).coord S (R (a n))) • basis m S
  change scalarPart (R W) = Complex.exp (scalarPart A) at hW
  change logNormalized (R W) = A - algebraMap ℂ (Alg m) (scalarPart A) at hlog
  have hScalar (Y : Alg m) : scalarPart (R Y) = scalarPart Y := by
    change (basis m).coord ∅ (R Y) = (basis m).coord ∅ Y
    simp [hR]
  have hRescale : R (logNormalized W) = logNormalized (R W) := by
    simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hScalar]
  have hneT : T.Nonempty := card_pos.mp (by omega)
  refine ⟨(hScalar W ▸ hW).trans_ne (Complex.exp_ne_zero _), ?_⟩
  calc
    _ = (basis m).coord T (R (logNormalized W)) := by simp [hR]
    _ = (basis m).coord T A := by
      rw [hRescale, hlog, map_sub, coord_algebraMap_of_nonempty hneT, sub_zero]
    _ = _ := by
      simp only [A, map_sum, map_smul, coord_basis, smul_eq_mul, mul_ite, mul_one,
        mul_zero, sum_ite_eq', mem_univ, ite_true, hR, subset_refl, a]

private theorem nativeCenteredExponent_even (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    parityMap _ X = X :=
  parityMap_nativeShellExponent (packet7C3Parameters D) (packet7InitialRadius D) L
    (nativeStepRatio D g j) (parityMap_gmt20NativePotential (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g j L)

/-- The ordinary connected coefficient of order `n` with the actual
incoming kinetic subtraction, field division and centered shell pencil. -/
@[expose] noncomputable def nativeCenteredLogCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
    (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
  let C := nativeReceivingCovariance D g L j
  let η := nativeCenteredCovarianceDirection D g w L j x
  stepLogCoefficient (fun a => C a * (1 + τ * η a)) X n

/-- The order contributing to the centered test is the ordinary
ordered cumulant with its original factorial. This identifies the signed
position integral once the paired incoming ordinary exponent is supplied
on the same exterior carrier. -/
theorem nativeCenteredLogCoefficient_pair_of_inputPairings
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ)
    {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, VectorMeasure (Y i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    {I : Type*} [Fintype I] :
    let c := packet7InitialRadius D
    let m := irDim c L
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let C := Matrix.diagonal (fun a => nativeReceivingCovariance D g L j a *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x a))
    ∀ (v : ∀ i, Y i → GaussianExternalAlgebra m m)
      (b : Module.Basis I ℂ (GaussianExternalAlgebra m m))
      (read : Alg m →ₗ[ℂ] ℂ),
      (∀ i a, (μ i).Integrable (fun y => b.coord a (v i y))) →
      (∀ i, (∑ a, (∫ᵛ y, b.coord a (v i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b a) =
        splitAlg X) →
      read (nativeCenteredLogCoefficient D g w L j x τ n) =
        (n.factorial : ℂ)⁻¹ * ∫ᵛ y, read (phiEmbed
          (gaussianCovarianceJointCumulant C (fun i => v i (y i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  intro c m P X C v b read hv hinput
  have hpair := referenceUV_coefficientProduct_pair_cumulant μ C v
    (read.comp (phiEmbed (m := m)).toLinearMap) b hv
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hinput] at hpair
  simp only [nativeCenteredLogCoefficient, stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) hpair.symm

/-- The signed pair series reconstructs the exact selected scalar test.
Summability of the vacuum series gives the perturbed-shell guard.
Only the two scalar series are required for the reconstruction. -/
theorem nativeCenteredOrdinaryReadout_of_connected_summable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g (j+1) ≠ 0)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) :
    let A := nativeCenteredLogCoefficient D g w L j x τ
    let read := nativeOutgoingProbe D g w L (j+1)
    Summable (fun n => ‖scalarPart (A n)‖) →
    Summable (fun n => ‖read (A n)‖) →
    scalarPart (nativeCenteredOrdinaryWeight D g w L j x τ) ≠ 0 ∧
      nativeCenteredOrdinaryReadout D g w L j x τ = ∑' n, read (A n) := by
  classical
  intro A read hVac hPair
  let c := packet7InitialRadius D
  let m := irDim c L
  let a : Fin m := irEquiv c L (⟨(0, 0), hn⟩, w)
  let T : Finset (Fin (4*m)) := {phiIdx a true, phiIdx a false}
  have ht : phiIdx a false < phiIdx a true := phiIdx_false_lt_true a
  have hT : T.card = 2 := by simp [T, ht.ne']
  let k : ℂ := (nativeDivisor D g (j+1))⁻¹ * ((L : ℂ)^2 * (-1))
  have hk : k ≠ 0 := mul_ne_zero (inv_ne_zero hdiv)
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hL.ne')) (neg_ne_zero.mpr one_ne_zero))
  have hread (Y : Alg m) : read Y = k * (basis m).coord T Y := by
    simp only [read, nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn, k,
      LinearMap.smul_apply, smul_eq_mul, a, c, T, mul_assoc, ite_eq_right (not_lt_of_ge ht.le)]
    rfl
  have hPair' : Summable fun n => ‖(basis m).coord T (A n)‖ := by
    simp only [hread, norm_mul] at hPair
    exact (summable_mul_left_iff (norm_ne_zero_iff.mpr hk)).mp hPair
  obtain ⟨hV, hlog⟩ := stepLog_coord_pair_of_summable _
    (scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR)
    (nativeCenteredExponent_even D g L j) T hT hVac hPair'
  change (basis m).coord T (logNormalized (nativeCenteredOrdinaryWeight D g w L j x τ)) =
    ∑' n, (basis m).coord T (A n) at hlog
  refine ⟨hV, ?_⟩
  change read (logNormalized (nativeCenteredOrdinaryWeight D g w L j x τ)) = _
  rw [hread, hlog, ← tsum_mul_left]
  exact tsum_congr fun n => (hread (A n)).symm

end TiltedIsing.Impl.Reference.Packet7R1
