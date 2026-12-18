-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferAreaJoinRate
public import TiltedIsing.Impl.RG.DensityTransferJointSeedPropagation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.RG.WardMixedMaskedRows

/-! # The earlier-join read on the creation mask -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Only the incoming receiving mask contributes to the terminal scalar
of an already joined insertion. -/
theorem nativeReceivingJointTerminalScalar_eq_of_mask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y X Z : Alg (irDim (packet7InitialRadius D) L))
    (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    Q X = Q Z →
    scalarPart (nativeReceivingMixed D g L j Y (0, X)) =
      scalarPart (nativeReceivingMixed D g L j Y (0, Z)) := by
  intro c Q hXZ
  let C := nativeReceivingCovariance D g L j
  let d := (nativeDivisor D g j)⁻¹
  let W := nativeReceivingWeight D g L j
  let J Z := substitute (rescaleEven (m := irDim c L) d Z)
  have hPrep (U : Alg (irDim c L)) : Q (J U) = J (Q U) := by
    let a : Fin (irDim c L) → ℂ := fun i => if i ∈ lowShellModes c L j then 1 else 0
    have hQ : Q = torus (a ∘ blockMode) := nativeReceivingLowModeProjection_eq c L j
    dsimp only [J]
    rw [hQ, torus_substitute_of_mode a, torus_rescale]
  have hW (U : Alg (irDim c L)) : Q (partialWick C (Q U)) = Q (partialWick C U) :=
    partialWick_lowModeProjection c L j C
      ((packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
        (packet7InitialRadius_pos D) L j (nativeStepRatio D g j)) U
  have hS (U : Alg (irDim c L)) : scalarPart (Q (partialWick C (Q U))) =
      scalarPart (partialWick C U) :=
    (congrArg (fun Z : Alg (irDim c L) => scalarPart Z) (hW U)).trans
      (nativeReceivingLowModeProjection_scalarPart c L j _)
  have hProd : Q (W * J X) = Q (W * J Z) := by
    have hm (U : Alg (irDim c L)) : Q (W * J U) = Q W * Q (J U) := map_mul Q W (J U)
    rw [hm, hm, hPrep, hPrep, hXZ]
  rw [scalarPart_nativeReceivingMixed_joint_of_vacuum D g L j Y X hv,
    scalarPart_nativeReceivingMixed_joint_of_vacuum D g L j Y Z hv]
  change scalarPart (partialWick C (W * J X)) / _ = scalarPart (partialWick C (W * J Z)) / _
  rw [← hS (W * J X), ← hS (W * J Z), hProd]

/-- The area read for an earlier join can be applied on the creation
mask, including the removal of its scalar before later propagation. -/
theorem nativeReceivingEarlierJoin_read_eq_of_creationMask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) {t j : ℕ} (htj : t+1 ≤ j)
    (Yj : Alg (irDim (packet7InitialRadius D) L)) (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L
    let transfer := sourceRemainderEvolution (nativeReceivingTransfer D g L) (t+1) j
    let emit := ((L : ℂ)^2)⁻¹ • (scalarPart.comp (nativeReceivingMixed D g L j Yj))
    let read := (emit.comp (LinearMap.inr ℂ (Alg (irDim c L)) (Alg (irDim c L)))).comp
      (transfer.comp (LinearMap.id - (Algebra.linearMap ℂ _).comp scalarPart))
    ∀ Z, read (Q t Z) = read Z := by
  intro c Q transfer emit read Z
  let center := (LinearMap.id - (Algebra.linearMap ℂ _).comp scalarPart :
    Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L))
  have hScalar : scalarPart (Q t Z) = scalarPart Z :=
    nativeReceivingLowModeProjection_scalarPart c L t Z
  have hComm : center (Q t Z) = Q t (center Z) := by
    simp only [center, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Algebra.linearMap_apply, map_sub, AlgHom.commutes, hScalar]
  have hBase : Q (t+1) (center (Q t Z)) = Q (t+1) (center Z) := by
    rw [hComm]
    exact nativeReceivingLowModeProjection_succ_apply c L (packet7InitialRadius_pos D) t _
  let T := nativeReceivingTransfer D g L
  let E := sourceRemainderEvolution T (t+1)
  have hStep (s : ℕ) (hs : t+1 ≤ s) :
      Q s (E s (center (Q t Z))) = Q s (E s (center Z)) := by
    induction s, hs using Nat.le_induction with
    | base => simpa only [E, sourceRemainderEvolution_self, LinearMap.id_apply] using hBase
    | succ s hs ih =>
      simp only [E, sourceRemainderEvolution, ite_eq_left hs, LinearMap.comp_apply]
      exact nativeReceivingTransfer_succMask_eq_of_inputMask D g L s _ _ ih
  have h := nativeReceivingJointTerminalScalar_eq_of_mask D g L j Yj
    (transfer (center (Q t Z))) (transfer (center Z)) hVac (hStep j htj)
  exact congrArg (fun z : ℂ => ((L : ℂ)^2)⁻¹ * z) h

/-- Each signed creation order in the earlier-join bound can be
expanded on its own masked incoming words before pricing the later
transport and terminal read. -/
theorem nativeReceivingEarlierJoin_creationOrder_hasSum_of_maskedRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) {t j : ℕ} (htj : t+1 ≤ j)
    (Yj : Alg (irDim (packet7InitialRadius D) L)) (hVac : nativeReceivingVacuum D g L j ≠ 0)
    (r : ℕ) {I : Fin (r+2) → Type}
    (V : Fin (r+2) → Alg (irDim (packet7InitialRadius D) L))
    (row : ∀ i, I i → Alg (irDim (packet7InitialRadius D) L))
    (hV : ∀ i, parityMap _ (V i) = V i) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L t
    let C := nativeReceivingCovariance D g L t
    let transfer := sourceRemainderEvolution (nativeReceivingTransfer D g L) (t+1) j
    let emit := ((L : ℂ)^2)⁻¹ • (scalarPart.comp (nativeReceivingMixed D g L j Yj))
    let read := (emit.comp (LinearMap.inr ℂ (Alg (irDim c L)) (Alg (irDim c L)))).comp
      (transfer.comp (LinearMap.id - (Algebra.linearMap ℂ _).comp scalarPart))
    (∀ i u, HasSum (fun l => (basis _).coord u (Q (row i l))) ((basis _).coord u (Q (V i)))) →
    HasSum (fun p : ∀ i, I i => (r.factorial : ℂ)⁻¹ *
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (row i (p i)))))))
      (p8Graph c L C r (n := r+1) V read) := by
  intro c Q C transfer emit read hRows
  have hRead : ∀ Z, read (Q Z) = read Z :=
    nativeReceivingEarlierJoin_read_eq_of_creationMask D g L htj Yj hVac
  have h := TiltedIsing.Impl.RG.Weak51.WardMerger.wardMaskedCumulant_hasSum_of_slotRows
    D g L t row V read hRead (fun i u => (hRows i u).summable.norm) hRows
  rw [← p8Graph_eq c L C r V hV read]
  simpa only [map_smul, smul_eq_mul] using h.mul_left ((r.factorial : ℂ)⁻¹)

end TiltedIsing.Impl.Reference.Packet7R1
