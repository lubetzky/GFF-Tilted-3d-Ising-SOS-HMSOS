-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferMixedColumns
public import TiltedIsing.Impl.RG.DensityTransferSampling
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import all TiltedIsing.Impl.RG.DensityWardReceivingHistory

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At a momentum sampled on the periodic grid, the signed Ward shell
uses the calibrated local births of the first label at negative transfer
and the actual history of the second label at positive transfer. Every output has the same area factor. -/
theorem wardSampledShell_eq_areaNormalizedCalibratedColumns
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (j : ℕ) (p : ℝ × ℝ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let A (m : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a m) (a (-m))
    let X₀ (m : ℤ × ℤ) := (A m 0).1
    let H₀ (m : ℤ × ℤ) := (A m 0).2.2
    let Y (m : ℤ × ℤ) (t : ℕ) := (A m t).2.1
    let n := -packet8RoundedTransfer L p
    let T (t : ℕ) : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ((ℤ × ℤ) → E × E) :=
      LinearMap.pi fun m => (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
    let read (t : ℕ) := ((nativeOutgoingProbe D g w₁ L t).comp
      (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w₁ L t m, (0 : E))
    let R := trimSourceTransfer T read unit
    let emit := ((L : ℂ)^2)⁻¹ •
      ((scalarPart.comp (nativeReceivingMixed D g L j (Y n j))).comp (LinearMap.proj n))
    let q := nativeFiniteDensity D g w₁ L
    X₀ 0 = nativeCalibratedInsertion D g w₁ L 0 →
    ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w₁ w₂ (a n) (a (-n)) j =
      emit (sourceRemainderEvolution R 0 j (fun m => (X₀ m, H₀ m) - q 0 • unit 0 m)) +
        ∑ t ∈ Finset.range (j + 1), q t * emit (if t = j then unit j else
          sourceRemainderEvolution R (t + 1) j (R t (unit t))) := by
  intro E a A X₀ H₀ Y n T read unit R emit q hSeed
  let row (t : ℕ) (m : ℤ × ℤ) := nativeReceivingPairHistory D g L (Y m) (X₀ m) (H₀ m) t
  let raw : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ℂ :=
    (scalarPart.comp (nativeReceivingMixed D g L j (Y n j))).comp (LinearMap.proj n)
  have hHistory : row j n = ((A n j).1, (A n j).2.2) :=
    nativeReceivingPairHistory_eq_wardAbsorbedMarks D g L w₁ w₂ (a n) (a (-n)) j
  have hScalar : packet7C3WardTestedShellScalar D g L w₁ w₂ (a n) (a (-n)) j = raw (row j) := by
    change scalarPart (packet7C3WardAbsorbedWeight D g L j (A n j)).mixedLog = _
    rw [show A n j = ((A n j).1, (A n j).2.1, (A n j).2.2) from rfl,
      wardAbsorbedWeight_eq_nativeReceivingMarkedWeight]
    change _ = scalarPart (nativeReceivingMixed D g L j (Y n j) (row j n))
    rw [hHistory, nativeReceivingMixed_eq_markedWeightMixedLog]
  have hColumns : raw (row j) =
      raw (sourceRemainderEvolution R 0 j (fun m => (X₀ m, H₀ m) - q 0 • unit 0 m)) +
        ∑ t ∈ Finset.range (j + 1), q t * raw (if t = j then unit j else
          sourceRemainderEvolution R (t + 1) j (R t (unit t))) :=
    nativeReceivingMixed_scalar_eq_calibratedColumns_of_transferFamily D g w₁ L Y X₀ H₀ hSeed j n
  rw [hScalar, hColumns, mul_add, Finset.mul_sum]
  change _ = _ + _
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [emit, raw, LinearMap.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

private theorem wardAbsorbedWeight_right_eq_nativeTransfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L) ×
      Alg (irDim (packet7InitialRadius D) L)) :
    (packet7C3WardAbsorbedWeight D g L j A).normalizedMarks.2.1 =
      nativeReceivingTransfer D g L j A.2.1 := by
  rw [show A = (A.1, A.2.1, A.2.2) from rfl, wardAbsorbedWeight_eq_nativeReceivingMarkedWeight]
  simp only [nativeReceivingTransfer, nativeSourceTransfer, nativeReceivingMarkedWeight,
    Packet7C3MarkedWeight.normalizedMarks, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, logInsertionLinear_apply, nativeReceivingCovariance,
    nativeReceivingWeight, nativeDivisor, nativeStepRatio]

/-- The Ward second label evolves by the full one-source receiving
transfer from its own initial mark. -/
theorem wardAbsorbedMarks_right_eq_nativeReceivingEvolution
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    (A j).2.1 = sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).2.1 := by
  intro A
  induction j with
  | zero => rw [sourceRemainderEvolution, LinearMap.id_apply]
  | succ j ih =>
    rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le j), LinearMap.comp_apply, ← ih]
    simpa only [A, packet7C3WardAbsorbedMarks] using
      wardAbsorbedWeight_right_eq_nativeTransfer D g L j (A j)

end TiltedIsing.Impl.Reference.Packet7R1
