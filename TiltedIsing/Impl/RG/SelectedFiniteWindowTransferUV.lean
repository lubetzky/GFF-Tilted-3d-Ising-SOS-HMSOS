-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedTransfer
public import TiltedIsing.Impl.RG.SelectedUVReceivingFiniteTaylor
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.RG.UVPhysicalTaylor
import all TiltedIsing.Impl.Reference.ReceivingContractions
public import TiltedIsing.Impl.RG.UVWardLabelCalibration
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-! # Transfer-filtered finite-cutoff coefficients of the UV receiving word -/

public section

open scoped FourierTransform SchwartzMap NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock FiniteWindow Packet7R1
open Metric

/-- The periodized Fourier datum of a filtered profile can be arbitrary. -/
private theorem transferUVProfileInsertion_eq_sum_ward
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    {m : ℕ} (F : Fourier m) (i : Fin m) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (fun w p => (packet9InitialDensity D g w)⁻¹ * F i w p) =
    ∑ w : ℤˣ, packet7C3WardTestedDensity D (g : ℂ) L N w
      (packet7C3WardPeriodizedFourier D L (F i w)) := by
  classical
  simp_rw [packet7C3WardTestedDensity_eq_normalizedProfileInsertion D (g : ℂ) L hL N,
    packet7C3WardInitialDensity_real]
  unfold gmt20NativeProfileInsertion
  simp only [Finset.smul_sum, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp [packet9InitialDensity]
    congr 1
    ring
  · intro ω _ hω
    simp [Ne.symm hω]

/-- At each finite cutoff the physical signed Taylor coefficient sums
the ordered Ward chirality assignments. The source factorial converts
the Taylor normalization to the mixed derivative used in the recursion. -/
private theorem transferUVWardOrder_eq_physicalTaylor
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    {m : ℕ} (F : Fourier m) (r : ℕ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let raw (u : ℂ) (t : Fin m → ℂ) := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian u
        (fun i w p => (packet9InitialDensity D g w)⁻¹ * F i w p) L N t))
    (∑ ω : Fin m → ℤˣ, packet7C3WardUVOrder D (g : ℂ) L N r ω
      (fun i => packet7C3WardPeriodizedFourier D L (F i (ω i))) S) =
      (m.factorial : ℂ) * (g : ℂ)^r * taylorV2 r raw := by
  classical
  intro c P raw
  let b := gmt20NativeUVRadius N
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let B (i : Fin m) (w : ℤˣ) :=
    packet7C3WardTestedDensity D (g : ℂ) L N w (packet7C3WardPeriodizedFourier D L (F i w))
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let R := ((basis _).coord S).comp ((gmt20NativeRestrictModes b c L).comp phiEmbed).toLinearMap
  let M := R.compMultilinearMap
    ((firstSourceCumulantMultilinear (V := Fin (r+m)) (externalCovarianceFunctional C)).compLinearMap
      (fun _ => (splitAlg.comp substitute).toLinearMap))
  let M' := (M.domDomCongr finSumFinEquiv.symm).currySum
  have hM (q : ℂ) (X : Fin m → Alg (irDim b L)) :
      M' (fun _ => q • A) X = (basis _).coord S
        (gmt20NativeRestrictModes b c L (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (Fin.addCases (fun _ : Fin r => q • A) X i)))))) := by
    have hInputs : (fun i : Fin (r+m) =>
        Sum.elim (fun _ : Fin r => q • A) X (finSumFinEquiv.symm i)) =
        Fin.addCases (fun _ : Fin r => q • A) X := by
      funext i
      rcases finSumFinEquiv.surjective i with ⟨i, rfl⟩
      rcases i with i | i <;> simp
    change M (fun i => Sum.elim (fun _ : Fin r => q • A) X (finSumFinEquiv.symm i)) = _
    rw [hInputs]
    simp only [M, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      firstSourceCumulantMultilinear_gaussian, R, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  have hVertex : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N =
      (g : ℂ) • A := by
    simp [A, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul]
  have hWard (ω : Fin m → ℤˣ) : packet7C3WardUVOrder D (g : ℂ) L N r ω
      (fun i => packet7C3WardPeriodizedFourier D L (F i (ω i))) S =
      (r.factorial : ℂ)⁻¹ * M' (fun _ => (g : ℂ) • A) (fun i => B i (ω i)) := by
    rw [hM]
    simp only [packet7C3WardUVOrder, B, C, b, c, P, AlgHom.comp_apply]
    rw [show gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
      packet7Gaussian (g : ℂ) L N = (g : ℂ) • A from hVertex]
  have hPhysical : taylorV2 r raw =
      ((r.factorial : ℂ) * m.factorial)⁻¹ * M' (fun _ => A) (fun i => ∑ w, B i w) := by
    have hh := hM 1 (fun i => ∑ w, B i w)
    simp only [one_smul] at hh
    rw [hh]
    let J' : Fourier m := fun i w p => (packet9InitialDensity D g w)⁻¹ * F i w p
    let X (i : Fin (m+r)) := splitAlg (substitute
      (if hi : i.val < r then A else
        gmt20NativeProfileInsertion P packet7C3UVProfile L N (J' ⟨i.val-r, by omega⟩)))
    have h : taylorV2 r raw = ((r.factorial : ℂ)*m.factorial)⁻¹ *
        (basis _).coord S (gmt20NativeRestrictModes b c L
          (phiEmbed (gaussianCovarianceJointCumulant C X))) :=
      packet9UV_physicalTaylor_eq_nativeCumulant D hL N hN J' r hS
    have hCast {l k : ℕ} (e : l = k)
        (Y : Fin k → GaussianExternalAlgebra (irDim b L) (irDim b L)) :
        gaussianCovarianceJointCumulant C (Y ∘ finCongr e) =
          gaussianCovarianceJointCumulant C Y := by subst k; rfl
    let e := finCongr (Nat.add_comm r m)
    rw [← hCast (Nat.add_comm r m) X] at h
    have hInputs : X ∘ e = fun i : Fin (r+m) =>
        splitAlg (substitute (Fin.addCases (fun _ : Fin r => A) (fun j => ∑ w, B j w) i)) := by
      funext i
      by_cases hi : i.val < r
      · have hi' : i = Fin.castAdd m (⟨i.val, hi⟩ : Fin r) := by ext; rfl
        rw [show Fin.addCases (fun _ : Fin r => A) (fun j => ∑ w, B j w) i = A by
          rw [hi', Fin.addCases_left]]
        simp [X, e, hi]
      · let j : Fin m := ⟨i.val-r, by omega⟩
        have hi' : i = Fin.natAdd r j := by ext; simp [j]; omega
        rw [show Fin.addCases (fun _ : Fin r => A) (fun j => ∑ w, B j w) i = ∑ w, B j w by
          rw [hi', Fin.addCases_right]]
        simpa [X, e, hi, j, P, B, J'] using congrArg (fun x => splitAlg (substitute x))
          (transferUVProfileInsertion_eq_sum_ward D g hL N F j)
    rw [show X ∘ finCongr (Nat.add_comm r m) = X ∘ e from rfl, hInputs] at h
    exact h
  simp_rw [hWard]
  rw [← Finset.mul_sum, ← (M' (fun _ => (g : ℂ) • A)).map_sum B,
    MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_apply, smul_eq_mul, hPhysical]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  field_simp

/-- At depth zero the calibrated transfer-filtered history has a
convergent signed Ward series in every positive-field coordinate.
Each order keeps its finite cutoff and both independent source phases. -/
theorem finiteWindowTransferUV_logCoord_hasSum
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty) :
    let P := packet7C3Parameters w.D
    let F (i : Fin m) (χ : ℤˣ) (k : ℝ × ℝ) :=
      M i χ k * packet9BareProfileFourier J (fun _ => 1) i χ k
    let V (t : Fin m → ℂ) :=
      packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0
    let read (t : Fin m → ℂ) := (basis _).coord S (logNormalized (V t))
    AnalyticAt ℂ read 0 ∧
      HasSum (fun r : ℕ => ∑ ω : Fin m → ℤˣ,
        packet7C3WardUVOrder w.D (g : ℂ) w.L w.M r ω
          (fun i => packet7C3WardPeriodizedFourier w.D w.L (F i (ω i))) S)
        (gmt20MixedDerivative read) := by
  intro P F V read
  let Q : Fourier m := fun i χ k => (packet9InitialDensity w.D g χ)⁻¹ * F i χ k
  have hQ (i : Fin m) (χ : ℤˣ) (k : ℝ × ℝ) :
      Q i χ k = M i χ k * packet9BareProfileFourier J (packet9InitialDensity w.D g) i χ k := by
    simp only [Q, F, packet9BareProfileFourier, inv_one, one_mul]
    ring
  have heq (t : Fin m → ℂ) : V t = W w g Q 0 t := by
    have h := packet8PilotAmplitudeHistory_eq_W_of_transferMultiplier w g J M t 0
    dsimp only at h
    rw [show (fun i χ k => M i χ k *
      packet9BareProfileFourier J (packet9InitialDensity w.D g) i χ k) = Q from
      funext fun i => funext fun χ => funext fun k => (hQ i χ k).symm] at h
    exact h
  have hRead (t : Fin m → ℂ) := packet9UVPositiveField_projectedCoord_eq
    w.D (g : ℂ) Q w.L w.M t hS.ne_empty
  have hs := packet8_receivingFiniteMixedTaylor_hasSum w.D w.L w.M Q hR hg hVac hS
  have hfun : (fun t => coordV2 S (gmt20NativeRestrictModes (packet7InitialRadius w.D)
      (packet7InitialRadius w.D) w.L (gmt20SignedUVWeight P packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian (g : ℂ) Q w.L w.M t))) = read := by
    funext t
    rw [hRead t]
    change (basis _).repr (logNormalized (W w g Q 0 t)) S =
      (basis _).repr (logNormalized (V t)) S
    rw [heq t]
  dsimp only at hs
  rw [hfun] at hs
  exact ⟨hs.1, hs.2.congr_fun fun r =>
    transferUVWardOrder_eq_physicalTaylor w.D g w.pos w.M hN F r hS⟩

/-- The marked UV Ward series reads the actual prepared coordinate
on the receiving mask. The scale-zero kinetic subtraction is constant
in the marked amplitudes, and the field divisor is the actual `zAt`. -/
theorem finiteWindowTransferUV_preparedMarkedCoord_hasSum
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty)
    (hMask : ∀ Y, (basis _).coord S (nativeReceivingLowModeProjection
      (packet7InitialRadius w.D) w.L 0 Y) = (basis _).coord S Y) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let F (i : Fin m) (χ : ℤˣ) (k : ℝ × ℝ) :=
      M i χ k * packet9BareProfileFourier J (fun _ => 1) i χ k
    let V (t : Fin m → ℂ) :=
      packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0
    let z := zAt w g 0
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
      packet7C3WardUVOrder w.D (g : ℂ) w.L w.M r ω
        (fun i => packet7C3WardPeriodizedFourier w.D w.L (F i (ω i))) S)
      (gmt20MixedDerivative (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L z (logNormalized (V t)))))) := by
  intro P c F V z
  let read (t : Fin m → ℂ) := (basis _).coord S (logNormalized (V t))
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let scale := (1+z)⁻¹ ^ (S.card/2)
  obtain ⟨ha, hs⟩ := finiteWindowTransferUV_logCoord_hasSum w g J M hR hg hN hVac hS
  change AnalyticAt ℂ read 0 at ha
  have hEq (t : Fin m → ℂ) :
      (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L z (logNormalized (V t)))) =
      scale * (read t - (basis _).coord S K) := by
    rw [hMask, gmt20NativeShellInput]
    rw [Packet7R1.coord_rescaleEven, map_sub]
  simp_rw [hEq]
  have hConst : iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => (basis _).coord S K) 0 = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [iteratedFDeriv_succ_const, Pi.zero_apply]
  have hDiff : ContDiffAt ℂ m (fun t => read t - (basis _).coord S K) 0 :=
    ha.contDiffAt.sub contDiffAt_const
  have hDer : gmt20MixedDerivative (fun t => scale * (read t - (basis _).coord S K)) =
      scale * gmt20MixedDerivative read := by
    unfold gmt20MixedDerivative
    rw [show (fun t => scale * (read t - (basis _).coord S K)) =
        fun t => scale • (read t - (basis _).coord S K) from rfl,
      iteratedFDeriv_const_smul_apply' hDiff,
      show (fun t => read t - (basis _).coord S K) = read - (fun _ => (basis _).coord S K) from rfl,
      iteratedFDeriv_sub_apply ha.contDiffAt contDiffAt_const, hConst]
    simp only [zero_apply, sub_zero]
    rfl
  rw [hDer]
  exact hs.mul_left scale

end TiltedIsing.Impl.RG.Weak51
