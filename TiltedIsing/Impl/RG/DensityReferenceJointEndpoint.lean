-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityReferenceMixedColumns

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The first-label projection of the trimmed mixed transfer is exactly
the trimmed one-source transfer, even with a nonzero joint endpoint. -/
theorem nativeReceivingPairTrim_fst
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L)) (j : ℕ)
    (X : Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L)) :
    (trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0)) j X).1 =
      nativeReceivingRemainder D g w L j X.1 := by
  rfl

/-- A change of the joint initial endpoint propagates by the ordinary
one-source transfer on that endpoint. The local subtraction for the first
label contributes zero throughout this variation. -/
theorem nativeReceivingPairTrim_evolution_joint
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L)) (k j : ℕ)
    (H : Alg (irDim (packet7InitialRadius D) L)) :
    sourceRemainderEvolution
      (trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
        (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
        (fun t => (nativeSourceUnit D g w L t, 0))) k j (0, H) =
      (0, sourceRemainderEvolution (nativeReceivingTransfer D g L) k j H) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : k ≤ j
    · simp only [sourceRemainderEvolution, ite_eq_left hj, LinearMap.comp_apply, ih,
        trimSourceTransfer, LinearMap.sub_apply, nativeReceivingPairStep_joint,
        LinearMap.fst_apply, map_zero, LinearMap.smulRight_apply, zero_smul, sub_zero]
    · simp [sourceRemainderEvolution, hj]

/-- The calibrated mixed initial column changes by the normalized Wick
scalar of the propagated joint endpoint. The remaining initial-column
terms involve the first-label remainder and the actual second label. -/
theorem nativeReceivingMixed_initial_sub_of_jointEndpoints
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L)) (j : ℕ)
    (H H' : Alg (irDim (packet7InitialRadius D) L)) (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let R := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let initial (J : Alg (irDim (packet7InitialRadius D) L)) :=
      (nativeCalibratedInsertion D g w L 0, J) -
        nativeFiniteDensity D g w L 0 • (nativeSourceUnit D g w L 0, 0)
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    let joint := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (H - H')
    emit (sourceRemainderEvolution R 0 j (initial H)) -
      emit (sourceRemainderEvolution R 0 j (initial H')) =
        scalarPart (partialWick (nativeReceivingCovariance D g L j)
          (nativeReceivingWeight D g L j * substitute (rescaleEven (nativeDivisor D g j)⁻¹ joint))) /
            nativeReceivingVacuum D g L j := by
  intro R initial emit joint
  rw [← map_sub, ← map_sub]
  have hInitial : initial H - initial H' = (0, H - H') := by
    simp [initial, Prod.sub_def]
  rw [hInitial, nativeReceivingPairTrim_evolution_joint]
  exact scalarPart_nativeReceivingMixed_joint_of_vacuum D g L j (Y j) joint hW

end TiltedIsing.Impl.Reference.Packet7R1
