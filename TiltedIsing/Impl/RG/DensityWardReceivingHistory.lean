-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferMixedMarkedWeight
public import TiltedIsing.Impl.Reference.C3WardAbsorbed

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardAbsorbedWeight_eq_nativeReceivingMarkedWeight
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L)) :
    packet7C3WardAbsorbedWeight D g L j (X, Y, H) =
      nativeReceivingMarkedWeight D g L j X Y H := by
  unfold packet7C3WardAbsorbedWeight packet7C3IntegrateMarks nativeReceivingMarkedWeight
    nativeReceivingCovariance nativeReceivingWeight nativeDivisor nativeStepRatio
  dsimp only
  rw [add_comm (substitute _)]

private theorem mixedLogInsertionLinear_eq_markedWeightMixedLog {m : ℕ}
    (F : Alg m →ₗ[ℂ] Alg m) (U X Y H : Alg m) :
    mixedLogInsertionLinear F U Y (X, H) =
      (⟨F U, F (U * X), F (U * Y), F (U * (X * Y + H))⟩ : Packet7C3MarkedWeight m).mixedLog := by
  simp only [mixedLogInsertionLinear, normalizedWeightInsertion, Packet7C3MarkedWeight.mixedLog,
    LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, mul_add, map_add, inverseWeight]
  abel

private theorem nativeReceivingMixed_eq_markedWeightMixedLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L)) :
    nativeReceivingMixed D g L j Y (X, H) =
      (nativeReceivingMarkedWeight D g L j X Y H).mixedLog := by
  simp only [nativeReceivingMixed, nativeReceivingMarkedWeight, LinearMap.comp_apply,
    LinearMap.prodMap_apply, AlgHom.toLinearMap_apply, mixedLogInsertionLinear_eq_markedWeightMixedLog]

private theorem nativeReceivingTransfer_eq_markedWeightLeft
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L)) :
    nativeReceivingTransfer D g L j X =
      (nativeReceivingMarkedWeight D g L j X Y H).normalizedMarks.1 := by
  simp only [nativeReceivingTransfer, nativeSourceTransfer, nativeReceivingMarkedWeight,
    Packet7C3MarkedWeight.normalizedMarks, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, logInsertionLinear_apply, nativeReceivingCovariance,
    nativeReceivingWeight, nativeDivisor, nativeStepRatio]

private theorem nativeReceivingPairStep_eq_wardNormalizedMarks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L)) :
    let A := (packet7C3WardAbsorbedWeight D g L j (X, Y, H)).normalizedMarks
    nativeReceivingPairStep D g L j Y (X, H) = (A.1, A.2.2) := by
  dsimp only
  rw [wardAbsorbedWeight_eq_nativeReceivingMarkedWeight]
  apply Prod.ext
  · simpa only [nativeReceivingPairStep, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
      LinearMap.fst_apply] using nativeReceivingTransfer_eq_markedWeightLeft D g L j X Y H
  · simp only [nativeReceivingPairStep, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, Algebra.linearMap_apply,
      nativeReceivingMixed_eq_markedWeightMixedLog, Packet7C3MarkedWeight.normalizedMarks]

/-- With the actual second label held fixed, the absorbed Ward history
carries the first label and joint endpoint by the centered receiving transfer. -/
theorem nativeReceivingPairHistory_eq_wardAbsorbedMarks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    nativeReceivingPairHistory D g L (fun t => (A t).2.1) (A 0).1 (A 0).2.2 j =
      ((A j).1, (A j).2.2) := by
  intro A
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nativeReceivingPairHistory, ih]
    change nativeReceivingPairStep D g L j (A j).2.1 ((A j).1, (A j).2.2) =
      ((packet7C3WardAbsorbedWeight D g L j (A j)).normalizedMarks.1,
        (packet7C3WardAbsorbedWeight D g L j (A j)).normalizedMarks.2.2)
    exact nativeReceivingPairStep_eq_wardNormalizedMarks D g L j (A j).1 (A j).2.1 (A j).2.2

/-- The joint Ward mark is the sum of its propagated UV mark and the
mixed insertions born at each earlier shell. The first-source word in a
birth is the full absorbed singleton at that shell. -/
theorem wardAbsorbedMarks_joint_eq_signedBirthSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    let R := nativeReceivingTransfer D g L
    let birth t := (nativeReceivingPairStep D g L t (A t).2.1 ((A t).1, 0)).2
    (A j).2.2 = sourceRemainderEvolution R 0 j (A 0).2.2 +
      ∑ t ∈ Finset.range j, sourceRemainderEvolution R (t+1) j (birth t) := by
  intro A R birth
  have hStep (t : ℕ) : (A (t+1)).2.2 = R t (A t).2.2 + birth t := by
    have h := congrArg Prod.snd (nativeReceivingPairStep_eq_wardNormalizedMarks
      D g L t (A t).1 (A t).2.1 (A t).2.2)
    change (nativeReceivingPairStep D g L t (A t).2.1 ((A t).1, (A t).2.2)).2 = (A (t+1)).2.2 at h
    rw [show ((A t).1, (A t).2.2) = (0, (A t).2.2) + ((A t).1, 0) by
      ext <;> simp, map_add, nativeReceivingPairStep_joint] at h
    exact h.symm
  simpa only [one_smul] using source_remainder_eq_signed_birth_sum R birth
    (fun t => (A t).2.2) (fun _ => 1) (fun t => by rw [one_smul]; exact hStep t) j

/-- The signed columns of the native receiving history read the actual
tested Ward shell when initialized with its cutoff-limit marks. -/
theorem wardTestedShellScalar_eq_receivingColumns
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ)
    (probe : ℕ → Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    (unit : ℕ → Alg (irDim (packet7InitialRadius D) L)) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    let T t := nativeReceivingPairStep D g L t (A t).2.1
    let read t := (probe t).comp (LinearMap.fst ℂ _ _)
    let u t := (unit t, (0 : Alg (irDim (packet7InitialRadius D) L)))
    let q t := probe t (A t).1
    let R := trimSourceTransfer T read u
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (A j).2.1)
    packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j =
      emit (sourceRemainderEvolution R 0 j (((A 0).1, (A 0).2.2) - q 0 • u 0)) +
        ∑ t ∈ Finset.range (j + 1), q t * emit (if t = j then u j else
          sourceRemainderEvolution R (t + 1) j (R t (u t))) := by
  intro A T read u q R emit
  have hHistory t : nativeReceivingPairHistory D g L (fun t => (A t).2.1)
      (A 0).1 (A 0).2.2 t = ((A t).1, (A t).2.2) :=
    nativeReceivingPairHistory_eq_wardAbsorbedMarks D g L w₁ w₂ a₁ a₂ t
  have h := nativeReceivingMixed_scalar_eq_signed_columns D g L (fun t => (A t).2.1)
    (A 0).1 (A 0).2.2 probe unit j
  dsimp only at h
  simp only [hHistory] at h
  convert h using 1
  unfold packet7C3WardTestedShellScalar
  rw [show packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂ j =
    ((A j).1, (A j).2.1, (A j).2.2) from rfl,
    wardAbsorbedWeight_eq_nativeReceivingMarkedWeight]
  simp only [emit, LinearMap.comp_apply, nativeReceivingMixed_eq_markedWeightMixedLog]

end TiltedIsing.Impl.Reference.Packet7R1
