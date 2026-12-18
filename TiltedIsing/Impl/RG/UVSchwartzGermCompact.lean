-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSchwartzPositiveBasisCompact
public import TiltedIsing.Impl.RG.UVSchwartzScalarSeriesCompact
public import TiltedIsing.Impl.RG.UVJointLimitOfMajorant
import all TiltedIsing.Impl.RG.UVPhysicalCommonBall
import TiltedIsing.Impl.RG.UVJointBasisSeries
import TiltedIsing.Impl.RG.UVWeightedBasisNorm
import Mathlib.Tactic

/-! # The actual retained UV germ for unrestricted Schwartz profiles -/

public section

open Filter Set Topology
open scoped NNReal ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The positive-field UV coordinates have a common joint ball on each
admissible period. The coupling radius precedes the period and the profiles.
The scalar series at each cutoff establishes the normalization on this ball. -/
theorem packet9UV_schwartz_retainedJointGerm_on_compact_of_smoothedPairing
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi)
      (fun _ h => hlo.trans_le h.1)) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
    ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ),
      let F := packet9BareProfileFourier J cal
      let E := ℂ × (Fin m → ℂ)
      ∃ δ > (0 : ℝ),
        let W (N : ℤ) (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c
          packet7Gaussian z.1 F L N ((δ : ℂ) • z.2)
        (∀ᶠ N : ℤ in atTop, ∀ z ∈ Metric.eball 0 (R : ℝ≥0∞), scalarPart (W N z) ≠ 0) ∧
        ∀ S : Finset (Fin (4*irDim c L)), S.Nonempty →
          ∃ p : FormalMultilinearSeries ℂ E ℂ,
            HasFPowerSeriesOnBall (fun z => limUnder (atTop : Filter ℤ) (fun N =>
              (basis _).coord S (logNormalized (W N z)))) p 0 (R : ℝ≥0∞) := by
  classical
  obtain ⟨A, hA, HP⟩ := packet9UV_positiveBasisControl_of_schwartz_on_compact hlo hd₀ ε hε hsmall
  obtain ⟨Rs, hRs, HS⟩ :=
    packet9UV_schwartzScalarSeries_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  let R₀ : ℝ≥0 := Real.toNNReal (4*A)⁻¹
  let R := min Rs R₀
  have hR : 0 < R := lt_min hRs (Real.toNNReal_pos.mpr (by positivity))
  have hAR : (2*A)*(R : ℝ) ≤ 1/2 := by
    have hle : (R : ℝ) ≤ (4*A)⁻¹ := by
      have h : (R : ℝ) ≤ (R₀ : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
      simpa only [R₀, Real.coe_toNNReal _ (by positivity : 0 ≤ (4*A)⁻¹)] using h
    calc
      _ ≤ (2*A)*(4*A)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1/2 := by field_simp; ring
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc c P L hL hTL m J cal F E
  obtain ⟨n₀, hChart⟩ := HP D hWidth hDisc
  obtain ⟨δp, hδp, _, HPos⟩ := hChart hL hTL J cal
  obtain ⟨δs, hδs, HScalar⟩ := HS D hWidth hDisc hL hTL J cal
  let η := min δp δs
  have hη : 0 < η := lt_min hδp hδs
  let δ := η/(m+1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  let I := Finset (Fin (4*irDim c L))
  let coeff (N : ℤ) (S : I) (n : ℕ) (d : ℝ) (z : E) :=
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N F ((d : ℂ) • z.2))) n))
  have hCut : ∀ᶠ N : ℤ in atTop, c ≤ gmt20NativeUVRadius N := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hN : Tendsto (fun n : ℤ => (n+1).toNat) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun j => ⟨(j : ℤ), fun t ht => ?_⟩
      omega
    filter_upwards [(h.comp hN).eventually_ge_atTop c, eventually_ge_atTop (0 : ℤ)] with n hn hn₀
    simpa only [Function.comp_apply, gmt20NativeUVRadius, ← zpow_natCast,
      Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)] using hn
  let PositiveIndex := {S : I // S.Nonempty}
  have hPositive (S : PositiveIndex) :
      ∃ p : ℤ → FormalMultilinearSeries ℂ E ℂ,
        (∀ N n z, p N n (fun _ => z) = coeff N S n δp z) ∧
        (∃ C ≥ (0 : ℝ), ∀ᶠ N : ℤ in atTop, ∀ n (i : Fin n → Unit ⊕ Fin m),
          ‖p N n (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^n) ∧
        ∀ n (i : Fin n → Unit ⊕ Fin m), ∃ a : ℂ,
          Tendsto (fun N => p N n (packet9UV_jointBasis m ∘ i)) atTop (𝓝 a) := by
    by_cases hz : Odd S.val.card ∨ ¬ ∀ i ∈ S.val, InPhiBlock i
    · refine ⟨0, ?_, ⟨0, le_rfl, Eventually.of_forall ?_⟩, fun n i => ⟨0, ?_⟩⟩
      · intro N n z
        exact (packet9UV_projectedOrder_eq_zero_of_odd_or_outsidePhi D L N F
          (z.1, (δp : ℂ) • z.2) n S hz).symm
      · intro N n i
        simp
      · exact tendsto_const_nhds
    · push Not at hz
      obtain ⟨u, v, hcard, hv, hS⟩ := phiWord_of_support S.val hz.2
      have hu : Even u.card := hcard ▸ Nat.not_odd_iff_even.mp hz.1
      have hf : 2 ≤ u.card := by
        have h := Finset.card_pos.mpr S.property
        have h₁ := hu
        obtain ⟨k, hk⟩ := h₁
        omega
      obtain ⟨C, hC, HC⟩ := HPos u hu hf
      obtain ⟨p, hp, hb, hc⟩ := HC v hv
      refine ⟨p, ?_, ⟨C, hC, ?_⟩, hc⟩
      · intro N n z
        rw [← hS]
        exact hp N n z
      · filter_upwards [eventually_ge_atTop n₀, hCut] with N hn hN
        exact hb N hn hN
  choose pv hDiag hBound hConv using hPositive
  choose C hC hBounds using hBound
  let Tp : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((((η/δp)/(m+1) : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  let Ts : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    (((δ/δs : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  have hTp (N : ℤ) (S : I) (n : ℕ) (z : E) : coeff N S n δp (Tp z) = coeff N S n δ z := by
    have hs' : (δp : ℂ) • (Tp z).2 = (δ : ℂ) • z.2 := by
      change (δp : ℂ) • ((((η/δp)/(m+1) : ℝ) : ℂ) • z.2) = _
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      dsimp only [δ]
      field_simp [hδp.ne']
    simp only [coeff, show (Tp z).1 = z.1 from rfl, hs']
  have hTs (N : ℤ) (S : I) (n : ℕ) (z : E) : coeff N S n δs (Ts z) = coeff N S n δ z := by
    have hs' : (δs : ℂ) • (Ts z).2 = (δ : ℂ) • z.2 := by
      change (δs : ℂ) • (((δ/δs : ℝ) : ℂ) • z.2) = _
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      field_simp [hδs.ne']
    simp only [coeff, show (Ts z).1 = z.1 from rfl, hs']
  have hTsNorm : ‖Ts‖ ≤ 1 := by
    have hd : δ ≤ δs := (div_le_self hη.le (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans (min_le_right _ _)
    apply ContinuousLinearMap.opNorm_le_bound Ts zero_le_one
    intro z
    change ‖(z.1, ((δ/δs : ℝ) : ℂ) • z.2)‖ ≤ _
    rw [Prod.norm_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
    exact max_le (norm_fst_le z) ((mul_le_mul_of_nonneg_right
      ((div_le_one hδs).mpr hd) (norm_nonneg _)).trans (by simpa using norm_snd_le z))
  let pp (N : ℤ) (S : PositiveIndex) := (pv S N).compContinuousLinearMap Tp
  have hNorm (S : PositiveIndex) : ∀ᶠ N : ℤ in atTop, ∀ n, ‖pp N S n‖ ≤ C S*(2*A)^n := by
    filter_upwards [hBounds S] with N hb n
    have hw := packet9UV_sourceScaled_jointBasis_bounds (pv S N n) (C S*A^n) (η/δp)
      (mul_nonneg (hC S) (pow_nonneg hA.le n)) (by positivity) ((div_le_one hδp).mpr (min_le_left _ _)) (hb n)
    rw [mul_pow, mul_comm ((2 : ℝ)^n) (A^n), ← mul_assoc]
    exact hw.1
  have hMass (K : ℝ) (hK : 0 ≤ K) : Summable (fun n : ℕ => K*(2*A)^n*(R : ℝ)^n) := by
    have h : Summable (fun n : ℕ => K*(1/2 : ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K
    apply h.of_nonneg_of_le (fun _ => by positivity)
    intro n
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAR n) hK
  refine ⟨δ, hδ, ?_⟩
  intro W
  have hFinite : ∀ᶠ N : ℤ in atTop,
      (∀ z ∈ Metric.eball 0 (R : ℝ≥0∞), scalarPart (W N z) ≠ 0) ∧
      ∀ S : PositiveIndex, HasFPowerSeriesOnBall
        (fun z => (basis _).coord S.val (logNormalized (W N z))) (pp N S) 0 (R : ℝ≥0∞) := by
    filter_upwards [HScalar, eventually_all.mpr hNorm] with N hsN hn
    obtain ⟨p₀, hDiag₀, hMass₀⟩ := hsN
    let p (S : I) : FormalMultilinearSeries ℂ E ℂ :=
      if hS : S.Nonempty then pp N ⟨S, hS⟩ else p₀.compContinuousLinearMap Ts
    have hDiag' (S : I) (n : ℕ) (z : E) : p S n (fun _ => z) = coeff N S n δ z := by
      by_cases hS : S.Nonempty
      · rw [show p S = pp N ⟨S, hS⟩ by simp [p, hS]]
        change pv ⟨S, hS⟩ N n (fun _ => Tp z) = _
        exact (hDiag ⟨S, hS⟩ N n (Tp z)).trans (hTp N S n z)
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
        simp only [p, dite_eq_right Finset.not_nonempty_empty]
        change p₀ n (fun _ => Ts z) = _
        exact (hDiag₀ n (Ts z)).trans (hTs N ∅ n z)
    have hMass' (S : I) : Summable fun n => ‖p S n‖ * (R : ℝ)^n := by
      by_cases hS : S.Nonempty
      · rw [show p S = pp N ⟨S, hS⟩ by simp [p, hS]]
        exact (hMass (C ⟨S, hS⟩) (hC ⟨S, hS⟩)).of_nonneg_of_le (fun _ => by positivity)
          fun n => mul_le_mul_of_nonneg_right (hn ⟨S, hS⟩ n) (by positivity)
      · simp only [p, dite_eq_right hS]
        apply hMass₀.of_nonneg_of_le (fun _ => by positivity)
        intro n
        have hc := (p₀.norm_compContinuousLinearMap_le Ts n).trans
          ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hTsNorm) (norm_nonneg _)).trans_eq (mul_one _))
        exact mul_le_mul hc
          (pow_le_pow_left₀ (by positivity) (NNReal.coe_le_coe.mpr (min_le_left _ _)) n)
          (by positivity) (norm_nonneg _)
    have hs₁ (z : E) (hz : z ∈ Metric.eball 0 (R : ℝ≥0∞)) := by
      have hsum (S : I) : Summable fun n => ‖coeff N S n δ z‖ := by
        have hr := FormalMultilinearSeries.le_radius_of_summable_norm (p S) (hMass' S)
        exact ((p S).summable_norm_apply (Metric.eball_subset_eball hr hz)).congr
          (fun n => congrArg norm (hDiag' S n z))
      exact packet9UV_signedWeight_hasSum_of_projectedOrders D z.1 L N F
        ((δ : ℂ) • z.2) hsum
    refine ⟨fun z hz => (hs₁ z hz).1.trans_ne (Complex.exp_ne_zero _), fun S => ?_⟩
    have hr := FormalMultilinearSeries.le_radius_of_summable_norm (p S) (hMass' S)
    have hp : p S = pp N S := by simp [p, S.property]
    refine ⟨hp ▸ hr, by exact_mod_cast hR, ?_⟩
    intro z hz
    rw [zero_add]
    have hout := (hs₁ z hz).2 S S.property
    exact hout.congr_fun (fun n => by rw [← hp]; exact hDiag' S n z)
  refine ⟨hFinite.mono fun _ h => h.1, fun S hS => ?_⟩
  let s : PositiveIndex := ⟨S, hS⟩
  obtain ⟨_, _, hWords⟩ := packet9UV_jointSeries_of_basisWords (packet9UV_jointBasis m)
  have hLimit (n : ℕ) : ∃ p, Tendsto (fun N => pv s N n) atTop (𝓝 p) := by
    choose a ha using hConv s n
    exact (hWords n).2 _ a ha
  choose q hq using hLimit
  let q' : FormalMultilinearSeries ℂ E ℂ := (show FormalMultilinearSeries ℂ E ℂ from q).compContinuousLinearMap Tp
  have hLim n : Tendsto (fun N => pp N s n) atTop (𝓝 (q' n)) := by
    let V := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => Tp)
    exact (V.continuous.tendsto (q n)).comp (hq n)
  exact ⟨q', packet9UV_hasFPowerSeriesOnBall_limUnder_of_majorant hR _ _ q' _
    (fun n => mul_nonneg (hC s) (pow_nonneg (by positivity) n)) (hMass (C s) (hC s)) (hNorm s) hLim
    (hFinite.mono fun _ h => h.2 s)⟩

end TiltedIsing.Impl.RG.Weak51
