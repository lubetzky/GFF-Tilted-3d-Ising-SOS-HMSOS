-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalTaylor
public import TiltedIsing.Impl.RG.UVWardLabelCalibration
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-! # Signed finite-cutoff coefficients of the UV receiving word -/

public section

open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Split the physical profile insertion over both chiralities, with one
inverse initial density for each selected chirality. -/
theorem packet8_receivingProfileInsertion_eq_sum_ward
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m) :
    let F := packet9BareProfileFourier J (fun _ => 1)
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet9BareProfileFourier J (packet9InitialDensity D g) i) =
    ∑ w : ℤˣ, packet7C3WardTestedDensity D (g : ℂ) L N w
      (packet7C3WardPeriodizedFourier D L (F i w)) := by
  classical
  intro F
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
  · simp [F, packet9BareProfileFourier, packet9InitialDensity]
    congr 1
    ring
  · intro ω _ hω
    simp [Ne.symm hω]

/-- At each finite cutoff the physical signed Taylor coefficient sums
the ordered Ward chirality assignments. The source factorial converts
the Taylor normalization to the mixed derivative used in the recursion. -/
theorem packet8_receivingWardOrder_eq_physicalTaylor
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℕ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J (fun _ => 1)
    let raw (u : ℂ) (t : Fin m → ℂ) := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian u
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L N t))
    (∑ ω : Fin m → ℤˣ, packet7C3WardUVOrder D (g : ℂ) L N r ω
      (fun i => packet7C3WardPeriodizedFourier D L (F i (ω i))) S) =
      (m.factorial : ℂ) * (g : ℂ)^r * taylorV2 r raw := by
  classical
  intro c P F raw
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
    let J' := packet9BareProfileFourier J (packet9InitialDensity D g)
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
        simpa [X, e, hi, j, P, B, F, J'] using congrArg (fun x => splitAlg (substitute x))
          (packet8_receivingProfileInsertion_eq_sum_ward D g hL N J j)
    rw [show X ∘ finCongr (Nat.add_comm r m) = X ∘ e from rfl, hInputs] at h
    exact h
  simp_rw [hWard]
  rw [← Finset.mul_sum, ← (M' (fun _ => (g : ℂ) • A)).map_sum B,
    MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_apply, smul_eq_mul, hPhysical]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  field_simp

end TiltedIsing.Impl.RG.Weak51
