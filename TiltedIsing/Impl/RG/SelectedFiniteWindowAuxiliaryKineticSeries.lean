-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Signed order series on the auxiliary period -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

open Filter
open scoped Topology ENNReal

private theorem auxiliaryCumulant_projected_eq_of_mask
    {V : Type*} [Fintype V] [LinearOrder V] (D : AdaptedInfraredCutoffData) (B : ℝ) (j : ℕ) (z : ℂ) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c B j
    let C := (packet7C3Parameters D).shellCovariance c B j z
    ∀ X Y : V → Alg (irDim c B), (∀ i, Q (X i) = Q (Y i)) →
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X i)))) =
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (Y i)))) := by
  classical
  intro c Q C X Y hXY
  have hrestrict (Z : Alg (irDim c B)) :
      Q (partialWick C (Q Z)) = Q (partialWick C Z) := by
    apply partialWick_lowModeProjection
    exact (packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
      (packet7Radius_pos D) B j z
  have hprod (s : List V) : Q (s.map X).prod = Q (s.map Y).prod := by
    simp only [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun f => s.map f) (funext hXY))
  let C' := Matrix.diagonal C
  have hMoment (S : Finset V) :
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose)
        (fun i => gaussianOccurrenceLift (splitAlg (X i))) S)) =
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose)
        (fun i => gaussianOccurrenceLift (splitAlg (Y i))) S)) := by
    rw [gaussianOccurrenceLift_jointMoment, gaussianOccurrenceLift_jointMoment]
    simp only [show (fun i => splitAlg (X i)) = splitAlg ∘ X from rfl,
      show (fun i => splitAlg (Y i)) = splitAlg ∘ Y from rfl,
      ← List.map_map, ← map_list_prod splitAlg]
    have hW (Z : Alg (irDim c B)) :
        phiEmbed (externalCovarianceFunctional C' (splitAlg Z)) = partialWick C Z :=
      (LinearMap.congr_fun (partialWick_eq_external C) Z).symm
    simp only [hW]
    exact (hrestrict _).symm.trans ((congrArg (Q ∘ partialWick C) (hprod _)).trans (hrestrict _))
  change Q (phiEmbed (gaussianCovarianceJointCumulant C' _)) =
    Q (phiEmbed (gaussianCovarianceJointCumulant C' _))
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl (fun r _ => congrArg (_ • ·) ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Function.Surjective f
  · simp only [ite_eq_left hf, map_list_prod, List.map_ofFn]
    exact congrArg (fun z : Fin r → Alg (irDim c B) => (List.ofFn z).prod)
      (funext fun i => hMoment (Finset.univ.filter fun k => f k = i))
  · simp [hf]

/-- The covariance is evaluated at auxiliary period `B` with the ratio
prescribed by the fixed physical window. Masked word sums reconstruct
the signed cumulant in these auxiliary units. -/
theorem auxiliaryCumulant_hasSum_of_maskedRows
    {k : ℕ} {I : Fin k → Type} (D : AdaptedInfraredCutoffData) (B : ℝ) (j : ℕ) (z : ℂ) :
    let c := packet7InitialRadius D
    let b := basis (irDim c B)
    let Q := nativeReceivingLowModeProjection c B j
    let C := (packet7C3Parameters D).shellCovariance c B j z
    ∀ (Y : ∀ i, I i → Alg (irDim c B)) (X : Fin k → Alg (irDim c B)),
      (∀ i u, Summable (fun a => ‖b.coord u (Q (Y i a))‖)) →
      (∀ i u, HasSum (fun a => b.coord u (Q (Y i a))) (b.coord u (Q (X i)))) →
      ∀ read : Alg (irDim c B) →ₗ[ℂ] ℂ, (∀ A, read (Q A) = read A) →
        HasSum (fun p : ∀ i, I i => read (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal C) (fun i => splitAlg (substitute (Y i (p i)))))))
          (read (phiEmbed (gaussianCovarianceJointCumulant
            (Matrix.diagonal C) (fun i => splitAlg (substitute (X i)))))) := by
  intro c b Q C Y X hs hx read hr
  let F := centeredCumulantTest (Matrix.diagonal C) (n := k) read
  have hId (A : Alg (irDim c B)) : Q (Q A) = Q A := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  have hSub (A : Alg (irDim c B)) : Q (substitute A) = substitute (Q A) :=
    torus_substitute_of_mode (fun l => if l ∈ lowShellModes c B j then 1 else 0) A
  have hF (A : Fin k → Alg (irDim c B)) : F (Q ∘ A) = F A := by
    have hc := auxiliaryCumulant_projected_eq_of_mask D B j z
      (fun i => substitute (Q (A i))) (fun i => substitute (A i))
      (fun i => by rw [hSub, hSub, hId])
    have hread := congrArg read hc
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (Q (A i))))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (A i)))))) at hread
    rw [hr, hr] at hread
    simpa only [F, centeredCumulantTest_apply, Function.comp_apply] using hread
  have hsum := hasSum_basis_multilinear_of_slotCoordinates b F
    (fun i a => Q (Y i a)) (Q ∘ X) hs hx
  rw [hF X] at hsum
  have hRows (p : ∀ i, I i) : F (fun i => Q (Y i (p i))) = F (fun i => Y i (p i)) :=
    hF _
  simp only [hRows, F, centeredCumulantTest_apply] at hsum
  exact hsum

/-- Each positive order of the auxiliary kinetic test is reconstructed by
the signed cumulant of the prepared incoming rows. The kinetic probe uses
the raw, undivided outgoing fields. -/
theorem finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryMaskedRows
    {I : Type} (w : Window) (g B : ℝ) (j : ℕ) (hB : 0 < B)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ B)
    (hScalar : scalarPart (ordinary w g j B) = 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let A := gmt20NativeShellInput P c B z (ordinary w g j B)
    let K := nativeKineticTestTwo c B
    ∀ (Y : I → Alg (irDim c B)),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      Summable (fun r => ‖scalarPart (stepLogCoefficient C (substitute A) r)‖) →
      HasSum (fun r : ℕ => ∑' p : Fin (r+1) → I, ((r+1).factorial : ℂ)⁻¹ *
        K (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (Y (p i)))))))
        (K (ordinary w g (j+1) B)) := by
  intro c P z Q b C A K Y hs hy hv
  obtain ⟨_, hsum⟩ := finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog w g B j hScalar hv
  refine hsum.congr_fun fun r => ?_
  have ht := (auxiliaryCumulant_hasSum_of_maskedRows (k := r+1) (I := fun _ => I)
    w.D B j z (fun _ => Y) (fun _ => A) (fun _ => hs) (fun _ => hy)
    K (nativeKineticTestTwo_lowModeProjection_of_size w.D hB j hSize)).mul_left
      (((r+1).factorial : ℂ)⁻¹)
  rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
  exact ht.tsum_eq

/-- A common absolute envelope for the tuple reads gives the auxiliary
kinetic limit and bounds it by the mass of the envelope. The inner tuple
index retains the signed terms of each order. -/
theorem finiteWindowOrdinary_kinetic_tendsto_of_auxiliaryTupleEnvelope
    {I : Type} (w : Window) (g : ℝ) (j : ℕ)
    (Y : (B : ℝ) → I → Alg (irDim (packet7InitialRadius w.D) B))
    (v : (Σ r : ℕ, Fin (r+1) → I) → ℂ)
    (E : (Σ r : ℕ, Fin (r+1) → I) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C (B : ℝ) := P.shellCovariance c B j z
    let A (B : ℝ) := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q (B : ℝ) := nativeReceivingLowModeProjection c B j
    let b (B : ℝ) := basis (irDim c B)
    let K (B : ℝ) := nativeKineticTestTwo c B
    let row (B : ℝ) (p : Σ r : ℕ, Fin (r+1) → I) := ((p.1+1).factorial : ℂ)⁻¹ *
      K B (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (C B))
        (fun i => splitAlg (substitute (Y B (p.2 i))))))
    (∀ᶠ B in atTop, scalarPart (ordinary w g j B) = 0 ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (C B) (substitute (A B)) r)‖) ∧
      (∀ u, Summable (fun i => ‖(b B).coord u (Q B (Y B i))‖)) ∧
      (∀ u, HasSum (fun i => (b B).coord u (Q B (Y B i))) ((b B).coord u (Q B (A B))))) →
    (∀ᶠ B in atTop, ∀ p, ‖row B p‖ₑ ≤ E p) →
    (∀ p, Tendsto (fun B => row B p) atTop (𝓝 (v p))) →
    Tendsto (fun B => K B (ordinary w g (j+1) B)) atTop (𝓝 (∑' p, v p)) ∧
      ‖∑' p, v p‖ₑ ≤ ∑' p, E p := by
  intro c P z C A Q b K row hRows hBound hLim
  have hEq : (fun B => ∑' p, row B p) =ᶠ[atTop] fun B => K B (ordinary w g (j+1) B) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((2 * Real.pi / c) * 2^j),
      hRows, hBound] with B hB hSize hBRows hBnd
    obtain ⟨hScalar, hVac, hs, hy⟩ := hBRows
    have hsum := finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryMaskedRows w g B j hB hSize
      hScalar (Y B) hs hy hVac
    have hAbs : Summable (fun p => row B p) :=
      Summable.of_norm_bounded (ENNReal.summable_toReal hE) (fun p => by
        simpa only [toReal_enorm] using
          ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hE p) (hBnd p))
    rw [hAbs.tsum_sigma' (fun r => hAbs.sigma_factor r)]
    exact hsum.tsum_eq
  refine ⟨(tendsto_tsum_of_enorm_le_envelope row v E hE hBound hLim).congr' hEq, ?_⟩
  have hz (p : Σ r : ℕ, Fin (r+1) → I) : ‖v p‖ₑ ≤ E p :=
    le_of_tendsto ((hLim p).enorm) (hBound.mono fun B h => h p)
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hz)

/-- A bound on the limit of the undivided kinetic test also gives
the outgoing guard at the closed radius. -/
theorem finiteWindow_zAt_succ_guard_of_kinetic_limit
    (w : Window) (g : ℝ) (j : ℕ) {h : ℂ}
    (hh : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 h))
    (hb : ‖h‖ ≤ (packet7C3Parameters w.D).sqrtDisc / 201) :
    ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  have hp := (packet7C3Parameters w.D).sqrtDisc_pos
  have hz : ‖zAt w g (j+1)‖ ≤ 1/201 := by
    rw [finiteWindow_zAt_succ_eq_of_tendsto_kinetic w g j hh, norm_div, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hb
  exact ⟨hz, norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
