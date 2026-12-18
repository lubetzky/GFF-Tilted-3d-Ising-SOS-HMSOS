-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # The signed one-mark series of the native Wick transfer -/

public section

open PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- The moment series with an extra insertion on the right. The ordinary
order counts only copies of `X`. -/
@[expose] noncomputable def markedStepMomentSeries {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (X J : Alg m) : PowerSeries (Alg n) :=
  firstSourceExternalMomentSeries (F.comp (LinearMap.mulRight ℂ J)) X

/-- The signed one-mark logarithmic series. The product with the ordinary
moment series restores the marked moments. -/
@[expose] noncomputable def markedStepLogSeries {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (X J : Alg m) : PowerSeries (Alg n) :=
  (firstSourceExternalMomentSeries F X).invOfUnit 1 * markedStepMomentSeries F X J

/-- The ordinary vacuum series times the signed one-mark series is the
unnormalized marked moment series, coefficient by coefficient. -/
theorem momentSeries_mul_markedStepLogSeries {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (hF : F 1 = 1) (X J : Alg m) :
    firstSourceExternalMomentSeries F X * markedStepLogSeries F X J =
      markedStepMomentSeries F X J := by
  have hzero : constantCoeff (firstSourceExternalMomentSeries F X) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [firstSourceExternalMomentSeries, hF]
  rw [markedStepLogSeries, ← mul_assoc, mul_invOfUnit _ _ (by simpa using hzero), one_mul]

/-- The zeroth ordinary order is the only free contribution to the
one-mark series. All higher orders contain ordinary interaction slots. -/
theorem coeff_zero_markedStepLogSeries {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (X J : Alg m) : coeff 0 (markedStepLogSeries F X J) = F J := by
  rw [coeff_zero_eq_constantCoeff_apply, markedStepLogSeries, map_mul, constantCoeff_invOfUnit]
  simp [markedStepMomentSeries, firstSourceExternalMomentSeries, ← coeff_zero_eq_constantCoeff_apply]

noncomputable local instance sourceFiniteDimensional (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance sourceNormedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance sourceNormedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance sourceCompleteSpace (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

private theorem momentSeries_summable {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    {X : Alg m} (hX : scalarPart X = 0) :
    Summable fun r => ‖coeff r (firstSourceExternalMomentSeries F X)‖ := by
  apply summable_of_ne_finset_zero (s := Finset.range (4 * m + 1))
  intro r hr
  have hr' : 4 * m + 1 ≤ r := le_of_not_gt (by simpa only [Finset.mem_range] using hr)
  simp [firstSourceExternalMomentSeries, pow_eq_zero_of_scalarPart_eq_zero_of_le hX hr']
  rfl

private theorem momentSeries_tsum {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    {X : Alg m} (hX : scalarPart X = 0) :
    (∑' r, coeff r (firstSourceExternalMomentSeries F X)) = F (expTrunc X) := by
  rw [tsum_eq_sum (s := Finset.range (4 * m + 2))]
  · simp [firstSourceExternalMomentSeries, expTrunc, map_sum]
  · intro r hr
    have hr' : 4 * m + 1 ≤ r := by
      simp only [Finset.mem_range, not_lt] at hr
      omega
    simp [firstSourceExternalMomentSeries, pow_eq_zero_of_scalarPart_eq_zero_of_le hX hr']

private theorem tsum_coeff_mul {A : Type*} [NormedRing A] [CompleteSpace A]
    (P Q : PowerSeries A) (hP : Summable fun r => ‖coeff r P‖)
    (hQ : Summable fun r => ‖coeff r Q‖) :
    ((∑' r, coeff r P) * ∑' r, coeff r Q) = ∑' r, coeff r (P * Q) := by
  simpa only [coeff_mul] using tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hQ

/-- Resumming the signed one-mark series gives the normalized logarithm
after the same Wick integration. The ordinary moments are finitely
supported. The connected series is the one whose absolute convergence
has to be paid for by the marked tree estimate. -/
theorem markedStepLog_hasSum_of_summable {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (hF : F 1 = 1) {X : Alg m} (hX : scalarPart X = 0) (J : Alg m)
    (hW : scalarPart (F (expTrunc X)) ≠ 0)
    (hs : Summable fun r => ‖coeff r (markedStepLogSeries F X J)‖) :
    ∀ S : Finset (Fin (4 * n)),
      HasSum (fun r => (basis n).coord S
        (coeff r (markedStepLogSeries F X J) -
          algebraMap ℂ (Alg n) (scalarPart (coeff r (markedStepLogSeries F X J)))))
        ((basis n).coord S (gmt20NativeLogInsertion (F (expTrunc X)) (F (expTrunc X * J)))) := by
  intro S
  let R := markedStepLogSeries F X J
  let L := ∑' r, coeff r R
  have hprod : F (expTrunc X) * L = F (expTrunc X * J) := by
    calc
      _ = (∑' r, coeff r (firstSourceExternalMomentSeries F X)) * ∑' r, coeff r R := by
        rw [momentSeries_tsum F hX]
      _ = ∑' r, coeff r (firstSourceExternalMomentSeries F X * R) := by
        exact tsum_coeff_mul _ _ (momentSeries_summable F hX) hs
      _ = _ := by
        rw [show firstSourceExternalMomentSeries F X * R = markedStepMomentSeries F X J
          from momentSeries_mul_markedStepLogSeries F hF X J,
          markedStepMomentSeries, momentSeries_tsum _ hX]
        rfl
  rw [← hprod, logInsertion_mul_of_vacuum hW]
  let proj := (basis n).coord S ∘ₗ (LinearMap.id - (Algebra.linearMap ℂ (Alg n)).comp scalarPart)
  let sourceTopologicalAddGroup : IsTopologicalAddGroup (Alg n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let sourceBoundedSMul : IsBoundedSMul ℂ (Alg n) :=
    IsBoundedSMul.of_norm_smul_le (sourceNormedAlgebra n).norm_smul_le
  let sourceContinuousSMul : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  exact hs.of_norm.hasSum.map proj proj.continuous_of_finiteDimensional

/-- The actual interacting shell insertion is the positive ordinary-order
tail of the signed series. The zeroth order is removed with the same
free Wick transfer and the same field divisor. -/
theorem nativeInteractionInsertion_hasSum_of_summable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V : Alg (irDim (packet7InitialRadius D) L))
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let A := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
    let F := partialWick (nativeReceivingCovariance D g L j)
    let R := markedStepLogSeries F A J
    scalarPart A = 0 →
    Summable (fun r => ‖coeff r R‖) →
    ∀ S : Finset (Fin (4 * irDim c L)),
      HasSum (fun r => (basis _).coord S
        (coeff (r + 1) R - algebraMap ℂ _ (scalarPart (coeff (r + 1) R))))
        ((basis _).coord S (nativeInteractionInsertion D g L j V)) := by
  intro c P A J F R hA hs S
  have hF : F 1 = 1 := partialWick_one _
  have h := markedStepLog_hasSum_of_summable F hF hA J
    (show scalarPart (F (expTrunc A)) ≠ 0 from hW) hs S
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, coeff_zero_markedStepLogSeries] at ht
  have hfree := logInsertion_mul_of_vacuum (W := (1 : Alg (irDim c L)))
    (by rw [scalarPart_one]; exact one_ne_zero) (F J)
  rw [one_mul] at hfree
  rw [← hfree, ← map_sub, logInsertion_sub_free_eq F hF (expTrunc A) J
    (show scalarPart (F (expTrunc A)) ≠ 0 from hW)] at ht
  exact ht

end TiltedIsing.Impl.Reference.Packet7R1
