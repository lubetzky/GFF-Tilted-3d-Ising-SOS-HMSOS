-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingEvolution
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.ReceivingInteraction

/-! # Receiving-mask transport of the centered joint seed -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Agreement on the incoming receiving mask suffices for agreement
after the signed transfer on the next receiving mask. -/
theorem nativeReceivingTransfer_succMask_eq_of_inputMask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    nativeReceivingLowModeProjection c L j X = nativeReceivingLowModeProjection c L j Y →
    nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j X) =
      nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j Y) := by
  intro c hXY
  let Q := nativeReceivingLowModeProjection c L j
  let C := nativeReceivingCovariance D g L j
  let d := (nativeDivisor D g j)⁻¹
  let J Z := substitute (rescaleEven (m := irDim c L) d Z)
  have hQJ (Z : Alg (irDim c L)) : Q (J Z) = J (Q Z) := by
    let a : Fin (irDim c L) → ℂ := fun i => if i ∈ lowShellModes c L j then 1 else 0
    have hQ : Q = torus (a ∘ blockMode) := nativeReceivingLowModeProjection_eq c L j
    dsimp only [J]
    rw [hQ, torus_substitute_of_mode a, torus_rescale]
  have hW (Z : Alg (irDim c L)) : Q (partialWick C (Q Z)) = Q (partialWick C Z) :=
    partialWick_lowModeProjection c L j C
      ((packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
        (packet7InitialRadius_pos D) L j (nativeStepRatio D g j)) Z
  have hMark (W : Alg (irDim c L)) :
      Q (partialWick C (W * J X)) = Q (partialWick C (W * J Y)) := by
    have hProd : Q (W * J X) = Q (W * J Y) := by
      have hm (Z : Alg (irDim c L)) : Q (W * J Z) = Q W * Q (J Z) := map_mul Q W (J Z)
      rw [hm, hm, hQJ, hQJ]
      exact congrArg (fun Z => Q W * J Z) hXY
    exact (hW _).symm.trans ((congrArg (fun Z => Q (partialWick C Z)) hProd).trans (hW _))
  have hStep : Q (nativeReceivingTransfer D g L j X) =
      Q (nativeReceivingTransfer D g L j Y) := by
    rw [nativeReceivingTransfer_apply D g L j X, nativeReceivingTransfer_apply D g L j Y]
    have hLog (W Z : Alg (irDim c L)) :
        Q (gmt20NativeLogInsertion W Z) = gmt20NativeLogInsertion (Q W) (Q Z) :=
      nativeReceivingLowModeProjection_logInsertion c L j W Z
    rw [hLog, hLog, hMark]
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  have hAbsorb (Z : Alg (irDim c L)) : Q' (Q Z) = Q' Z :=
    nativeReceivingLowModeProjection_succ_apply c L (packet7InitialRadius_pos D) j Z
  exact (hAbsorb _).symm.trans ((congrArg (fun Z => Q' Z) hStep).trans (hAbsorb _))

private theorem maskedEvolution_hasSum {I A E : Type*} [Fintype A] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis A ℂ E) (Q T : ℕ → E →ₗ[ℂ] E) (k : ℕ) (row : I → E) (H : E)
    (hStep : ∀ j Z, Q (j+1) (T j (Q j Z)) = Q (j+1) (T j Z))
    (hSeed : ∀ u, HasSum (fun l => b.coord u (Q k (row l))) (b.coord u (Q k H))) :
    ∀ j, k ≤ j → ∀ u, HasSum (fun l => b.coord u (Q j (sourceRemainderEvolution T k j (row l))))
      (b.coord u (Q j (sourceRemainderEvolution T k j H))) := by
  classical
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simpa only [sourceRemainderEvolution_self, LinearMap.id_apply] using hSeed
  | succ j hj ih =>
    intro u
    let read := (b.coord u).comp ((Q (j+1)).comp (T j))
    have hExpand (Z : E) : read Z = ∑ v, b.coord v (Q j Z) * read (b v) := by
      have he : read Z = read (Q j Z) :=
        congrArg (fun Y => b.coord u Y) (hStep j Z).symm
      rw [he]
      conv_lhs => rw [← b.sum_repr (Q j Z)]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have h := hasSum_sum (s := Finset.univ)
      (fun v _ => (ih v).mul_right (read (b v)))
    simp_rw [← hExpand] at h
    simpa only [sourceRemainderEvolution, if_pos hj,
      LinearMap.comp_apply, read] using h

/-- Each torus word of a joint seed can be propagated from its birth
through the signed transfer before taking the receiving coordinate sum. -/
theorem nativeReceivingJointSeed_evolution_masked_hasSum
    {I : Type*} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (k : ℕ)
    (row : I → Alg (irDim (packet7InitialRadius D) L))
    (H : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let b := basis (irDim c L)
    let Q (j : ℕ) := (nativeReceivingLowModeProjection c L j).toLinearMap
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) k
    (∀ u, HasSum (fun l => b.coord u (Q k (row l))) (b.coord u (Q k H))) →
    ∀ j, k ≤ j → ∀ u, HasSum (fun l => b.coord u (Q j (J j (row l)))) (b.coord u (Q j (J j H))) := by
  intro c b Q J hSeed
  have hStep (j : ℕ) (Z : Alg (irDim c L)) :
      Q (j+1) (nativeReceivingTransfer D g L j (Q j Z)) =
        Q (j+1) (nativeReceivingTransfer D g L j Z) := by
    simp only [Q, AlgHom.toLinearMap_apply]
    apply nativeReceivingTransfer_succMask_eq_of_inputMask
    rw [nativeReceivingLowModeProjection_eq]
    exact torus_apply_idempotent _ (fun i => by split_ifs <;> simp) Z
  exact maskedEvolution_hasSum b Q (nativeReceivingTransfer D g L) k row H hStep hSeed

/-- The normalized receiving transfer kills a scalar insertion as soon
as its incoming vacuum is nonzero. -/
theorem nativeReceivingTransfer_scalar_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (k : ℕ)
    (hVac : nativeReceivingVacuum D g L k ≠ 0) (a : ℂ) :
    nativeReceivingTransfer D g L k (algebraMap ℂ _ a) = 0 := by
  let c := packet7InitialRadius D
  let W := partialWick (nativeReceivingCovariance D g L k) (nativeReceivingWeight D g L k)
  have hW : scalarPart W ≠ 0 := hVac
  have hScale : rescaleEven (m := irDim c L) (nativeDivisor D g k)⁻¹ 1 = 1 := by
    rw [← basis_empty, rescaleEven, Module.Basis.constr_basis]
    simp
  have hOne : nativeReceivingTransfer D g L k 1 = 0 := by
    rw [nativeReceivingTransfer_apply, hScale, map_one, mul_one]
    change gmt20NativeLogInsertion W W = 0
    simpa only [mul_one, scalarPart_one, map_one, sub_self] using
      logInsertion_mul_of_vacuum hW (1 : Alg (irDim c L))
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hOne, smul_zero]

/-- Once a seed passes through its first shell, its evolution is
unchanged by dropping its scalar part before propagation. -/
theorem nativeReceivingEvolution_sub_scalar_eq_of_lt
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) {k j : ℕ}
    (hkj : k < j) (hVac : nativeReceivingVacuum D g L k ≠ 0)
    (H : Alg (irDim (packet7InitialRadius D) L)) :
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) k j
    J (H - algebraMap ℂ _ (scalarPart H)) = J H := by
  intro J
  suffices h : J (algebraMap ℂ _ (scalarPart H)) = 0 by rw [map_sub, h, sub_zero]
  dsimp only [J]
  induction j, hkj using Nat.le_induction with
  | base =>
    rw [sourceRemainderEvolution, ite_eq_left (Nat.le_refl _), LinearMap.comp_apply,
      sourceRemainderEvolution_self, LinearMap.id_apply]
    exact nativeReceivingTransfer_scalar_eq_zero D g L k hVac _
  | succ j hj ih =>
    rw [sourceRemainderEvolution, ite_eq_left (Nat.le_of_lt hj), LinearMap.comp_apply, ih, map_zero]

end TiltedIsing.Impl.Reference.Packet7R1
