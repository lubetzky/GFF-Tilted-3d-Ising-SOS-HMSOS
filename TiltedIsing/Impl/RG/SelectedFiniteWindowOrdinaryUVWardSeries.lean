-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySeedWardRead
import TiltedIsing.Impl.RG.UVPositivePlaneWaveBasisCompact
import TiltedIsing.Impl.RG.UVPureCouplingCompact
import TiltedIsing.Impl.RG.UVProjectedOrderSupport
import all TiltedIsing.Impl.RG.UVPhysicalCommonBall
import TiltedIsing.Impl.Reference.GMT20UVProjectedLog

/-! # The signed ordinary UV orders on one coupling disc -/

public section

open Filter Set
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

private theorem eval_coupling_norm {m n : ℕ}
    (p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ) (g : ℝ) :
    ‖p n (fun _ => ((g : ℂ), 0))‖ = ‖p n (fun _ => (1, 0))‖ * |g|^n := by
  have ht : (fun _ : Fin n => ((g : ℂ), (0 : Fin m → ℂ))) =
      fun _ => (g : ℂ) • ((1, 0) : ℂ × (Fin m → ℂ)) := by
    funext i
    ext <;> simp
  rw [ht]
  change ‖(p n).toMultilinearMap (fun _ => (g : ℂ) • ((1, 0) : ℂ × (Fin m → ℂ)))‖ = _
  rw [MultilinearMap.map_smul_univ, norm_smul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  rfl

private theorem projectedOrdinaryOrder_eq_ward
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    (basis _).coord u (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N)) r)) =
      packet7C3WardUVOrder D (g : ℂ) L N r Fin.elim0 Fin.elim0 u := by
  intro c P
  let X := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
  have hX :
      Fin.addCases (fun _ : Fin r => X)
        (fun i : Fin 0 => packet7C3WardTestedDensity D (g : ℂ) L N (Fin.elim0 i) (Fin.elim0 i)) =
        fun _ : Fin (r+0) => X := by
    funext i
    induction i using Fin.addCases with
    | left j => rw [Fin.addCases_left]
    | right j => exact Fin.elim0 j
  rw [gmt20NativeUV_stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  have hFun := congrArg (fun (F : Fin (r+0) → Alg (irDim (gmt20NativeUVRadius N) L)) i =>
    splitAlg (substitute (F i))) hX
  simp only [X, P] at hFun
  unfold packet7C3WardUVOrder
  dsimp only
  rw [hFun]
  rfl

private theorem ordinaryWardOrders_of_projectedSummable
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let Z := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (g : ℂ) L N
    let U (S : Finset (Fin (4*irDim c L))) (n : ℕ) :=
      (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
          (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N)) n))
    (∀ S, Summable fun n => ‖U S n‖) → scalarPart Z ≠ 0 ∧
      ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty → Even u.card →
        HasSum (fun n : ℕ => packet7C3WardUVOrder D (g : ℂ) L N (n+1) Fin.elim0 Fin.elim0 u)
          ((basis _).coord u (logNormalized Z)) := by
  intro c P Z U h
  obtain ⟨hVac, hLog⟩ := gmt20NativeUVLog_eq_projectedSeries_of_summable
    P packet7C3UVProfile c packet7Gaussian (g : ℂ) L N h
  refine ⟨hVac, fun u hu _ => ?_⟩
  have hZero : U u 0 = 0 := by
    simp [U, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hTail := (summable_nat_add_iff 1).mpr (h u).of_norm
  have hEq : (∑' r, U u (r+1)) = (basis _).coord u (logNormalized Z) := by
    rw [hLog u hu]
    change _ = ∑' r, U u r
    rw [tsum_eq_zero_add' hTail, hZero, zero_add]
  have hSum : HasSum (fun r => U u (r+1)) ((basis _).coord u (logNormalized Z)) :=
    hEq ▸ hTail.hasSum
  refine hSum.congr_fun fun r => ?_
  exact (projectedOrdinaryOrder_eq_ward D g L N (r+1) u).symm

/-- On a common disc for the chart family, the projected signed ordinary
UV orders sum to the actual finite logarithm. The vacuum is guarded on
the same cutoff tail. -/
theorem selectedFiniteWindow_ordinaryWardOrders_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g L : ℝ), |g| < d → 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      let Z := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (g : ℂ) L
      ∀ᶠ N : ℤ in atTop, scalarPart (Z N) ≠ 0 ∧
        ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty → Even u.card →
          HasSum (fun n : ℕ => packet7C3WardUVOrder D (g : ℂ) L N (n+1) Fin.elim0 Fin.elim0 u)
            ((basis _).coord u (logNormalized (Z N))) := by
  classical
  obtain ⟨A, hA, Hpos⟩ := packet9UV_positivePlaneWaveBasisControl_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, Hvac⟩ := packet9UV_pureCouplingSeries_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  let d := min (Rv : ℝ) (1/A)
  refine ⟨d, lt_min (NNReal.coe_pos.mpr hRv) (by positivity), ?_⟩
  intro D hW hDisc g L hg hL hSize c P Z
  obtain ⟨hs, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  let : Fact (0 < (c/2)*L) := ⟨mul_pos hs hL⟩
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  let U (N : ℤ) (S : Finset (Fin (4*irDim c L))) (n : ℕ) :=
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N)) n))
  have hCut : ∀ᶠ M in atTop, c ≤ gmt20NativeUVRadius (N M) := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (show (0 : ℝ) < 2^(k+2) by positivity)).eventually_ge_atTop c
    refine h.mono fun M hM => ?_
    unfold gmt20NativeUVRadius N
    rw [show (M : ℤ)+k+1+1 = (M : ℤ)+(k+2) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    exact hM
  have hCoeff (S : Finset (Fin (4*irDim c L))) :
      ∀ᶠ M : ℕ in atTop, Summable fun n => ‖U (N M) S n‖ := by
    let J : Fourier 0 := fun i => Fin.elim0 i
    by_cases hS : S = ∅
    · subst S
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      obtain ⟨p, hDiag, _, _⟩ := packet9UV_exists_projectedSeries_with_labelledCumulant D L (N M) J ∅
      have hd (n : ℕ) (u : ℝ) := hDiag n ((u : ℂ), 0)
      simp only [gmt20SignedUVSourceTerm_zero, add_zero] at hd
      have hp := Hvac D hW hDisc hL hSize k hk top (hTop L hL) 0 M hM p hd
      let drop : (ℂ × (Fin 0 → ℂ)) →L[ℂ] (ℂ × (Fin 0 → ℂ)) :=
        (ContinuousLinearMap.fst ℂ ℂ (Fin 0 → ℂ)).prod 0
      refine hp.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [show U (N M) ∅ n = p n (fun _ => ((g : ℂ), 0)) from (hd n g).symm]
      have hnorm := ((p n).compContinuousLinearMap (fun _ => drop)).le_opNorm
        (fun _ => ((g : ℂ), (0 : Fin 0 → ℂ)))
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, drop,
        ContinuousLinearMap.prod_apply, zero_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Prod.norm_mk, norm_zero,
        Complex.norm_real, Real.norm_eq_abs, max_eq_left (abs_nonneg g)] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hg.le.trans (min_le_left _ _)) _) (norm_nonneg _))
    by_cases hBad : Odd S.card ∨ ¬ ∀ i ∈ S, InPhiBlock i
    · refine Eventually.of_forall fun M => ?_
      have hzero (n : ℕ) : U (N M) S n = 0 := by
        simpa only [U, gmt20SignedUVSourceTerm_zero, add_zero] using
          packet9UV_projectedOrder_eq_zero_of_odd_or_outsidePhi D L (N M) J ((g : ℂ), 0) n S hBad
      simp [hzero]
    have hPhi : ∀ i ∈ S, InPhiBlock i := not_not.mp (not_or.mp hBad).2
    have hEven := (Nat.even_or_odd S.card).resolve_right (not_or.mp hBad).1
    have hDegree : 2 ≤ S.card := by
      obtain ⟨a, ha⟩ := hEven
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      omega
    obtain ⟨u, v, hCard, hv, hS'⟩ := phiWord_of_support S hPhi
    obtain ⟨p, hDiag, ⟨C, hC, hBound⟩, _⟩ := Hpos D hW hDisc hL k hk hSize top
      (hTop L hL) hCut (Fin.elim0 : Fin 0 → ℤˣ) Fin.elim0 u (hCard.symm ▸ hEven)
      (hCard.symm ▸ hDegree) v hv
    have hGeom : A*|g| < 1 := by
      have := (lt_div_iff₀ hA).mp (hg.trans_le (min_le_right _ _))
      simpa only [mul_comm] using this
    filter_upwards [hBound] with M hM
    have hSum := (summable_geometric_of_lt_one (by positivity) hGeom).mul_left C
    refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have he : p M n (fun _ => ((g : ℂ), 0)) = U (N M) S n := by
      simpa only [U, N, ← hS', gmt20SignedUVSourceTerm_zero, add_zero] using hDiag M n ((g : ℂ), 0)
    rw [← he, eval_coupling_norm]
    have hb := hM n (fun _ => Sum.inl ())
    change ‖p M n (fun _ => packet9UV_jointBasis 0 (Sum.inl ()))‖ ≤ C*A^n at hb
    have hBasis : packet9UV_jointBasis 0 (Sum.inl ()) = (1,0) := by
      simp [packet9UV_jointBasis]
    rw [hBasis] at hb
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg _) _)
  let M (N' : ℤ) : ℕ := (N'-k-1).toNat
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun r => ⟨(r : ℤ)+k+1, fun n hn => ?_⟩
    change r ≤ (n-k-1).toNat
    omega
  have hShift : ∀ᶠ N' : ℤ in atTop, N (M N') = N' := by
    filter_upwards [eventually_ge_atTop (k+1)] with N' hN'
    dsimp [N, M]
    omega
  filter_upwards [hM.eventually (eventually_all.mpr hCoeff), hShift] with n hn he
  rw [he] at hn
  exact ordinaryWardOrders_of_projectedSummable D g L n hn

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
