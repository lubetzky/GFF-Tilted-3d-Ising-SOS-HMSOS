-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import TiltedIsing.Impl.RG.RouteBReferenceUVFiniteSeries

import TiltedIsing.Impl.RG.RouteBReferenceUVSeriesNorm
import TiltedIsing.Impl.RG.SelectedUVReceivingWardOrder
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-! # Ward coupling orders of the finite-cutoff scalar -/

public section

open scoped SchwartzMap NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- At fixed period and cutoff, the scalar Ward orders include all
ordered chirality choices. A norm-summable connected vacuum diagonal
therefore resums to the actual mixed derivative on the coupling ball. -/
theorem packet9UVScalarDFAt_hasSum_wardOrders_of_vacuumSeries
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    {R : ℝ≥0} (hg : ‖(g : ℂ)‖₊ < R) (δ : ℝ) (hδ : 0 < δ)
    (p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ)
    (hSum : Summable (fun n => ‖p n‖ * (R : ℝ)^n)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    (∀ n (z : ℂ × (Fin m → ℂ)), p n (fun _ => z) = (basis _).coord ∅
      (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (stepLogCoefficient C
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N F ((δ : ℂ) • z.2))) n))) →
    HasSum (fun r => ∑ ω : Fin m → ℤˣ, packet7C3WardUVOrder D (g : ℂ) L N r ω
      (fun i => packet7C3WardPeriodizedFourier D L (packet9BareProfileFourier J (fun _ => 1) i (ω i))) ∅)
      (packet9UVScalarDFAt D g J L N) := by
  classical
  intro P c F C hp
  let E := ℂ × (Fin m → ℂ)
  let T : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod
    ((δ : ℂ) • ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ))
  obtain ⟨q, hDiag, hSym, hRead⟩ := packet9UV_exists_projectedSeries_with_labelledCumulant D L N F ∅
  let q' : FormalMultilinearSeries ℂ E ℂ := fun n => (q n).compContinuousLinearMap (fun _ => T)
  have hn n : ‖q' n‖ ≤ ‖p n‖ :=
    packet9UV_projectedScalarSeries_norm_le_of_diagonal D L N F p δ hp q hDiag hSym n
  have hSum' := hSum.of_nonneg_of_le (g := fun n => ‖q' n‖ * (R : ℝ)^n)
    (fun _ => by positivity) (fun n => mul_le_mul_of_nonneg_right (hn n) (by positivity))
  have hSumActual := packet9UVScalarDFAt_hasSum_of_symmetricVacuumSeries D g L N hm J hg δ hδ q' hSum'
    (fun n z σ => hSym n (T ∘ z) σ) (fun n z => hDiag n (T z))
  refine hSumActual.congr_fun fun r => ?_
  let e : Fin r ⊕ Fin m ≃ Fin (m+r) := finSumFinEquiv.trans (finCongr (Nat.add_comm r m))
  let w : Fin (m+r) → E := Sum.elim (fun _ => (1, 0)) (fun j => (0, Pi.single j 1)) ∘ e.symm
  let a : Fin (m+r) → ℂ := Sum.elim (fun _ => (g : ℂ)) (fun _ => 1) ∘ e.symm
  let b := gmt20NativeUVRadius N
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let U i := gmt20NativeProfileInsertion P packet7C3UVProfile L N (F i)
  let B (i : Fin m) (v : ℤˣ) := packet7C3WardTestedDensity D (g : ℂ) L N v
    (packet7C3WardPeriodizedFourier D L (packet9BareProfileFourier J (fun _ => 1) i v))
  let R₀ := ((basis _).coord ∅).comp ((gmt20NativeRestrictModes b c L).comp phiEmbed).toLinearMap
  let M := R₀.compMultilinearMap
    ((firstSourceCumulantMultilinear (V := Fin (m+r)) (externalCovarianceFunctional (Matrix.diagonal C))).compLinearMap
      (fun _ => (splitAlg.comp substitute).toLinearMap))
  let M' := (M.domDomCongr e.symm).currySum
  have hM (u : ℂ) (Z : Fin m → Alg (irDim b L)) :
      M' (fun _ => u • A) Z =
        R₀ (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (Sum.elim (fun _ => u • A) Z (e.symm i))))) := by
    change M (Sum.elim (fun _ => u • A) Z ∘ e.symm) = _
    simp only [M, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      Function.comp_apply, firstSourceCumulantMultilinear_gaussian, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply]
  have hVertex : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N =
      (g : ℂ) • A := by simp [A, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul]
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hScaled i :
      T (Sum.elim (fun _ => ((g : ℂ), 0)) (fun j => (0, (δ : ℂ)⁻¹ • Pi.single j 1)) (e.symm i)) =
        a i • w i := by
    cases hi : e.symm i with
    | inl j =>
      simp only [a, w, Function.comp_apply, hi, Sum.elim_inl]
      change ((g : ℂ), (δ : ℂ) • (0 : Fin m → ℂ)) = (g : ℂ) • ((1 : ℂ), 0)
      simp
    | inr j =>
      simp only [a, w, Function.comp_apply, hi, Sum.elim_inr, one_smul]
      change ((0 : ℂ), (δ : ℂ) • ((δ : ℂ)⁻¹ • Pi.single j 1)) = (0, Pi.single j 1)
      rw [smul_smul, mul_inv_cancel₀ hδ', one_smul]
  have ha : (∏ i, a i) = (g : ℂ)^r := by
    unfold a
    rw [← e.prod_comp]
    simp [Fintype.prod_sum_type]
  have hInput {V : Type} (a₀ : V) (a₁ : Fin m → V) (i : Fin (m+r)) :
      Sum.elim (fun _ => a₀) a₁ (e.symm i) =
        if hi : i.val < r then a₀ else a₁ ⟨i.val-r, by omega⟩ := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with i | j
    · simp [e, i.isLt]
    · simp [e]
  have hQ : q (m+r) w = (Nat.factorial (m+r) : ℂ)⁻¹ * M' (fun _ => A) U := by
    have he := hRead m r id
    dsimp only at he
    have hWord : w = (fun i : Fin (m+r) =>
        if hi : i.val < r then ((1 : ℂ), 0) else (0, Pi.single ⟨i.val-r, by omega⟩ 1)) :=
      funext (hInput (V := E) (1, 0) (fun j => (0, Pi.single j 1)))
    have hRows : Sum.elim (fun _ => A) U ∘ e.symm =
        (fun i : Fin (m+r) => if hi : i.val < r then A else U ⟨i.val-r, by omega⟩) :=
      funext (hInput A U)
    have hAt := hM 1 U
    simp only [one_smul] at hAt
    rw [hAt, hWord]
    have hRows' (i : Fin (m+r)) := congrFun hRows i
    simp only [Function.comp_apply] at hRows'
    simp_rw [hRows']
    exact he
  have hWard (ω : Fin m → ℤˣ) :
      packet7C3WardUVOrder D (g : ℂ) L N r ω
        (fun i => packet7C3WardPeriodizedFourier D L (packet9BareProfileFourier J (fun _ => 1) i (ω i))) ∅ =
        (r.factorial : ℂ)⁻¹ * M' (fun _ => (g : ℂ) • A) (fun i => B i (ω i)) := by
    let Z (i : Fin (r+m)) : Alg (irDim b L) :=
      @Fin.addCases r m (fun _ => Alg (irDim b L)) (fun _ => (g : ℂ) • A) (fun i => B i (ω i)) i
    have hSplit (i : Fin (m+r)) : Z (finCongr (Nat.add_comm m r) i) =
        Sum.elim (fun _ : Fin r => (g : ℂ) • A) (fun i => B i (ω i)) (e.symm i) := by
      obtain ⟨i, rfl⟩ := e.surjective i
      rcases i with i | i <;> simp [Z, e]
    have hCast {l k : ℕ} (h : l = k)
        (Y : Fin k → GaussianExternalAlgebra (irDim b L) (irDim b L)) :
        gaussianCovarianceJointCumulant (Matrix.diagonal C) (Y ∘ finCongr h) =
          gaussianCovarianceJointCumulant (Matrix.diagonal C) Y := by subst k; rfl
    rw [hM]
    unfold packet7C3WardUVOrder
    dsimp only
    rw [hVertex]
    change (r.factorial : ℂ)⁻¹ * R₀
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Z i)))) = _
    rw [← hCast (Nat.add_comm m r) (fun i => splitAlg (substitute (Z i)))]
    have hFun : ((fun i => splitAlg (substitute (Z i))) ∘ finCongr (Nat.add_comm m r)) =
        (fun i => splitAlg (substitute
          (Sum.elim (fun _ : Fin r => (g : ℂ) • A) (fun i => B i (ω i)) (e.symm i)))) :=
      funext fun i => congrArg (fun v => splitAlg (substitute v)) (hSplit i)
    rw [hFun]
  symm
  change ((m.factorial : ℂ) * ((m+r).choose r : ℂ)) *
    q (m+r) (fun i => T (Sum.elim (fun _ => ((g : ℂ), 0)) (fun j => (0, (δ : ℂ)⁻¹ • Pi.single j 1))
      (e.symm i))) = _
  simp_rw [hScaled, hWard]
  rw [ContinuousMultilinearMap.map_smul_univ, ha, hQ, smul_eq_mul, ← Finset.mul_sum,
    ← (M' (fun _ => (g : ℂ) • A)).map_sum B, MultilinearMap.map_smul_univ]
  have hU : (fun i => ∑ w, B i w) = U := by
    funext i
    exact (packet8_receivingProfileInsertion_eq_sum_ward D g hL N J i).symm
  rw [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_apply, smul_eq_mul]
  have hfac : ((m+r).choose r : ℂ) * m.factorial * r.factorial = (Nat.factorial (m+r) : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m r
  rw [← hfac]
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hm' : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hc' : ((m+r).choose r : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left r m)).ne'
  field_simp

end TiltedIsing.Impl.RG.Weak51
end
