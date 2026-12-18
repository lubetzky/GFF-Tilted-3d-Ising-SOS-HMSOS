-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetGrid
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalJets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVQuotientJets
import TiltedIsing.Impl.RG.CoefficientRgScaledCompensatingJets
import Mathlib.Tactic

/-! # A common UV grid error at the packet's fixed outer scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge MeasureTheory Set Transfer Weak51
open scoped ContDiff

noncomputable section

private def nativeUVCompensatingNumerator (O : AdaptedInfraredCutoffData)
    (P : PhysicalDispersionSetup) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q : ℝ) : ℂ) *
    (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q)

private theorem nativeUVCompensatingNumerator_jetBounds
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hχsup : ∀ q, 2 ≤ momentumNorm q → χ q = 0)
    (hProfile : ∀ i, (O i).shell.chi = χ)
    (s A I : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 0 < A) (hI : 0 < I)
    (hO : ∀ i, (O i).shell.dStar.val = s) (hP : ∀ i, (P i).s0.val = s)
    (hMap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ A)
    (hInv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hy : ∀ i, physicalChartParameterNorm (P i).y ≤ s) :
    ∃ C > 0, ∀ i w, ContDiff ℝ ∞ (nativeUVCompensatingNumerator (O i) (P i) w) ∧
      ∀ q (n : ℕ), n ≤ 3 →
        ‖iteratedFDeriv ℝ n (nativeUVCompensatingNumerator (O i) (P i) w) q‖ ≤ C := by
  let ψ := nativeDifferenceProfile χ (0 : Fin 2)
  have hψ : IsGevreyTwo ψ := by
    unfold ψ nativeDifferenceProfile
    have hnative := isGevreyTwo_comp_continuousLinearMap
      Reference.GMT17NativeShell.unitProfile Reference.GMT17Native.unitProfile_gevrey
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    exact isGevreyTwo_sub hχ hnative
  have hψsup (q : ℝ × ℝ) (hq : 2 < momentumNorm q) : ψ q = 0 := by
    have hq' : 2 ≤ momentumNorm ((2 : ℝ) • q) := by
      change 2 ≤ momentumNorm (2 * q.1, 2 * q.2)
      rw [momentumNorm_scale q 2 (by norm_num)]
      linarith
    have hn : Reference.GMT17NativeShell.unitProfile ((2 : ℝ) • q) = 0 := by
      open Reference.GMT17NativeShell in
      unfold unitProfile
      apply theta_zero width_pos width_le_half_pi
      unfold width
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ Real.pi / 3 by positivity)]
    simp [ψ, nativeDifferenceProfile, hχsup q hq.le, hn]
  let v (iw : ι × Fin 2) : PhysicalChartParameter :=
    let y := (P iw.1).y
    if iw.2 = 0 then y else (star y.1, -star y.2.1, -star y.2.2)
  have hv (iw : ι × Fin 2) : physicalChartParameterNorm (v iw) ≤ 1 := by
    have ht : physicalChartParameterNorm (v iw) = physicalChartParameterNorm (P iw.1).y := by
      unfold v physicalChartParameterNorm
      split <;> simp
    exact ht.trans_le ((hy iw.1).trans hs₁)
  obtain ⟨F, R, hF, hR, hSmooth, hGevrey⟩ := coefficientRgCompensatingJet_scaledGevrey ψ hψ hψsup
    (fun iw : ι × Fin 2 => (O iw.1).A) hA hI (fun iw => hMap iw.1) (fun iw => hInv iw.1) v hv
  let L := s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let R' := max 1 (R * ‖L‖)
  refine ⟨s * F * R'^3 * 36, by positivity, ?_⟩
  intro i w
  let g (q : ℝ × ℝ) := (ψ ((O i).A q) : ℂ) *
    ((v (i,w)).1 + (v (i,w)).2.1 * (q.1 : ℂ) + (v (i,w)).2.2 * (q.2 : ℂ))
  have hg : ContDiff ℝ ∞ g := hSmooth (i,w)
  have hScale (q : ℝ × ℝ) :
      nativeUVCompensatingNumerator (O i) (P i) w (s • q) = (s : ℂ) * g q := by
    have hψ := nativeDifferenceProfile_eq (O i) χ (hProfile i) (0 : Fin 2) q
    simp only [hO i, ite_true] at hψ
    unfold nativeUVCompensatingNumerator
    rw [← hψ]
    by_cases hw : w = 0
    · simp only [g, ψ, v, hw, ite_true, physicalDispersionJetPlus, hP i, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
      ring
    · simp only [g, ψ, v, hw, ite_false, physicalDispersionJetMinus, physicalDispersionJetPlus,
        hP i, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        star_add, star_mul, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal]
      ring
  have he : nativeUVCompensatingNumerator (O i) (P i) w = fun q => (s : ℂ) • (g ∘ L) q := by
    funext q
    have hl : s • L q = q := by simp [L, smul_smul, hs.ne']
    simpa only [hl, Function.comp_apply, smul_eq_mul] using hScale (L q)
  have hgd : ContDiff ℝ ∞ (g ∘ L) := hg.comp L.contDiff
  rw [he]
  refine ⟨hgd.const_smul (s : ℂ), fun q n hn => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hgd.contDiffAt.of_le (by simp)), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hs.le,
    L.iteratedFDeriv_comp_right (hg.of_le (by simp) : ContDiff ℝ (n : ℕ∞ω) g) q le_rfl]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n g (L q)) (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcomp
  have hpart : ‖iteratedFDeriv ℝ n g (L q)‖ ≤ F * R^n * (Nat.factorial n : ℝ)^2 :=
    hGevrey (i,w) n (L q)
  have hpow : (R * ‖L‖)^n ≤ R'^3 :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n).trans
      (pow_le_pow_right₀ (le_max_left _ _) hn)
  have hfac : (Nat.factorial n : ℝ)^2 ≤ 36 := by interval_cases n <;> norm_num [Nat.factorial]
  calc
    _ ≤ s * ((F * R^n * (Nat.factorial n : ℝ)^2) * ‖L‖^n) :=
      mul_le_mul_of_nonneg_left
        (hcomp.trans (mul_le_mul_of_nonneg_right hpart (by positivity))) hs.le
    _ = s * F * (R * ‖L‖)^n * (Nat.factorial n : ℝ)^2 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
      hfac (sq_nonneg _) (by positivity)

/-- Uniform complex UV grid error over the physical charts at one
packet scale. Common Hessian and third-derivative bounds on the dressed
dispersion suffice. The ball and annular estimates are in the original
adapted UV chart. -/
theorem physicalT3_nativeUVJetGridError_uniform_of_chartBounds
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hχsup : ∀ q, 2 ≤ momentumNorm q → χ q = 0)
    (hProfile : ∀ i, (O i).shell.chi = χ)
    (H s A I M₂ M₃ : ℝ) (hH : 0 < H) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hA : 0 < A) (hI : 0 < I) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hO : ∀ i, (O i).shell.dStar.val = s) (hP : ∀ i, (P i).s0.val = s)
    (hMap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ A)
    (hInv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hy : ∀ i, physicalChartParameterNorm (P i).y ≤ s)
    (hD₂ : ∀ i q, ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ M₂)
    (hD₃ : ∀ i q, ‖iteratedFDeriv ℝ 3 (O i).shell.D q‖ ≤ M₃)
    (hcapD : M₂ * (2 * I)^2 * s ≤ 1/8) (hcapJ : (1 + 4 * I) * s ≤ 1/16) :
    ∃ C > 0, ∀ i {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist),
      sourceFastSetup S.family S.member = P i →
      (O i).shell.p = physicalDispersionPointCoordinates (P i) →
      adaptedInfraredCutoff (O i) 0 = physicalDispersionAdaptedCutoff (P i) →
      (∀ v, ‖physicalTorusUVJetFactor G S (O i) 0 v - 1‖ ≤ 1/2) ∧
      ‖(∑ v, Complex.log (physicalTorusUVJetFactor G S (O i) 0 v)) -
        (rgTorusVolume T : ℂ) * physicalT3NativeUVJetDensity (O i) (P i)‖ ≤ C / (T.scale : ℝ) := by
  obtain ⟨Cn, hCn, hNum⟩ := nativeUVCompensatingNumerator_jetBounds O P χ hχ hχsup hProfile
    s A I hs hs₁ hA hI hO hP hMap hInv hy
  let R := 2 * I * s
  let L := 2 * A
  let M := 1 + Cn + (L + M₂ * R) * (1 + R) + M₂ + M₃
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hM : 1 ≤ M := by
    dsimp only [M]
    have h : 0 ≤ (L + M₂ * R) * (1 + R) := by positivity
    linarith
  obtain ⟨B, hB, hQuot⟩ := nativeUVQuotient_iteratedFDeriv_le_of_symbolJets (s/8) M (by positivity) hM
  obtain ⟨C, hC, hGrid⟩ := physicalT3_nativeUVJetGridError_le_of_planarJets H B hH hB
  refine ⟨C, hC, ?_⟩
  intro i T hT hN G S hSetup hp hCut
  have hSmall := physicalT3_nativeUVJetCorrection_le_of_chartBounds (O i) (P i)
    (Subtype.ext ((hP i).trans (hO i).symm)) I M₂ hI hM₂ (hInv i) (hD₂ i)
    (by simpa only [hO i] using hcapD) (by simpa only [hO i] using hcapJ)
    (by simpa only [hO i] using hy i)
  have hJets (w : Fin 2) (n : ℕ) (hn : 1 ≤ n) (hn₃ : n ≤ 3) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (fun x => (2 : ℂ) * physicalT3NativeUVJetCorrection (O i) (P i) w x) q‖ ≤ B^n := by
    let N := nativeUVCompensatingNumerator (O i) (P i) w
    let D := localDispersion (O i).shell w
    let l := (O i).shell.differential w
    let U := {x : ℝ × ℝ | s/4 ≤ momentumNorm ((O i).A x) ∧ momentumNorm ((O i).A x) ≤ 2*s}
    have hc : Continuous (fun q => momentumNorm ((O i).A q)) := by fun_prop [momentumNorm]
    have hU : IsClosed U :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hSupp : Function.support N ⊆ U := by
      intro x hx
      have hh : adaptedInfraredCutoff (O i) 0 x ≠
          nativeAdaptedInfraredCutoff (movingNativeChart (O i)) 0 x := by
        intro he
        exact hx (by simp [N, nativeUVCompensatingNumerator, he])
      simpa only [U, mem_ofPred_eq, hO i] using
        cutoffDifference_window (O i) (0 : Fin 2) (by simpa using hh)
    have hqR (x : ℝ × ℝ) (hx : x ∈ U) : ‖x‖ ≤ R := calc
      ‖x‖ ≤ ‖(O i).A.symm.toContinuousLinearMap‖ * ‖(O i).A x‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          (O i).A.symm.toContinuousLinearMap.le_opNorm ((O i).A x)
      _ ≤ I * (2*s) := mul_le_mul (hInv i) ((momentumProductNorm_le _).trans hx.2)
        (norm_nonneg _) hI.le
      _ = R := by dsimp only [R]; ring
    have hnormL : ‖l‖ ≤ L := by
      apply l.opNorm_le_bound hL.le
      intro x
      change ‖linearDispersion (O i).shell w x‖ ≤ _
      rw [adaptedLinearDispersion_norm]
      have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have hx : ‖(O i).A x‖ ≤ A * ‖x‖ := ((O i).A.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hMap i) (norm_nonneg x))
      exact (momentumNorm_le_sqrt_two_mul_productNorm _).trans
        ((mul_le_mul h₂ hx (norm_nonneg _) (by norm_num)).trans_eq (by dsimp only [L]; ring))
    have hrem (x : ℝ × ℝ) : ‖D x - l x‖ ≤ M₂ * ‖x‖^2 := by
      have ht := infrared_quadratic_taylor_bound (O i).shell.D_gevreyTwo.1 M₂ hM₂ (hD₂ i)
        ((O i).shell.p w) x
      rwa [(O i).shell.zero, sub_zero, ((O i).shell.hasDifferential w).fderiv] at ht
    have hGap (x : ℝ × ℝ) (hx : x ∈ U) : s/8 ≤ ‖D x‖ := by
      have herr : M₂ * ‖x‖^2 ≤ s/8 := calc
        _ ≤ M₂ * R^2 := by gcongr; exact hqR x hx
        _ = (M₂ * (2 * I)^2 * s) * s := by dsimp only [R]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcapD hs.le).trans_eq (by ring)
      have hlow := norm_sub_le (D x) (D x - l x)
      rw [sub_sub_cancel, show ‖l x‖ = momentumNorm ((O i).A x) from
        adaptedLinearDispersion_norm ..] at hlow
      linarith [hx.1, (hrem x).trans herr]
    have hDsm : ContDiff ℝ ∞ D := (O i).shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
    have hlip (x : ℝ × ℝ) :
        ‖fderiv ℝ (O i).shell.D ((O i).shell.p w + x)‖ ≤ L + M₂ * ‖x‖ := by
      have h := infrared_fderiv_sub_le (O i).shell.D_gevreyTwo.1 M₂ (hD₂ i) ((O i).shell.p w) x
      rw [((O i).shell.hasDifferential w).fderiv] at h
      calc
        _ = ‖(fderiv ℝ (O i).shell.D ((O i).shell.p w + x) - l) + l‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hDjet (x : ℝ × ℝ) (hx : x ∈ U) (j : ℕ) (hj : j ≤ 3) :
        ‖iteratedFDeriv ℝ j D x‖ ≤ M := by
      have hbase : 0 ≤ (L + M₂ * R) * (1 + R) := by positivity
      interval_cases j
      · rw [norm_iteratedFDeriv_zero]
        have hl : ‖l x‖ ≤ L * R :=
          ((l.le_opNorm x).trans (mul_le_mul_of_nonneg_right hnormL (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hqR x hx) hL.le)
        calc
          _ = ‖l x + (D x - l x)‖ := by rw [add_comm, sub_add_cancel]
          _ ≤ L * R + M₂ * R^2 := (norm_add_le _ _).trans
            (add_le_add hl ((hrem x).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hqR x hx) 2) hM₂)))
          _ = (L + M₂ * R) * R := by ring
          _ ≤ (L + M₂ * R) * (1 + R) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ M := by dsimp only [M]; linarith
      · change ‖iteratedFDeriv ℝ 1 (fun y => (O i).shell.D ((O i).shell.p w + y)) x‖ ≤ M
        rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_one]
        calc
          _ ≤ L + M₂ * R := (hlip x).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hqR x hx) hM₂))
          _ ≤ (L + M₂ * R) * (1 + R) := le_mul_of_one_le_right (by positivity) (by linarith)
          _ ≤ M := by dsimp only [M]; linarith
      · change ‖iteratedFDeriv ℝ 2 (fun y => (O i).shell.D ((O i).shell.p w + y)) x‖ ≤ M
        rw [iteratedFDeriv_comp_add_left]
        exact (hD₂ i _).trans (by dsimp only [M]; linarith)
      · change ‖iteratedFDeriv ℝ 3 (fun y => (O i).shell.D ((O i).shell.p w + y)) x‖ ≤ M
        rw [iteratedFDeriv_comp_add_left]
        exact (hD₃ i _).trans (by dsimp only [M]; linarith)
    have he : physicalT3NativeUVJetCorrection (O i) (P i) w = fun x => N x / D x := by
      funext x
      simp only [N, D, nativeUVCompensatingNumerator, physicalT3NativeUVJetCorrection, div_eq_mul_inv]
      ring
    rw [he]
    exact hQuot N D U hU ((hNum i w).1.of_le (by simp)) (hDsm.of_le (by simp))
      hSupp hGap (fun x hx j hj => ⟨((hNum i w).2 x j hj).trans (by
        have h : 0 ≤ (L + M₂ * R) * (1 + R) := by positivity
        dsimp only [M]
        linarith), hDjet x hx j hj⟩) n hn hn₃ q
  refine ⟨?_, hGrid (O i) (P i) hSmall hJets hT hN G S hSetup hp hCut⟩
  intro v
  rw [physicalT3_nativeUVJetFactor_eq_planar_of_chart G S (O i)
    (by rw [hSetup]; exact hp) (by rw [hSetup]; exact hCut) v, add_sub_cancel_left, hSetup]
  exact hSmall _ _

/-- The free UV determinant error on the supplied packet member. After
the packet scale is fixed, the bound precedes temperature, weight,
moving parameter and geometry. The same reserve controls every factor
on the shifted grid. -/
theorem physicalT3_nativeUVJetGridError_uniform_on_member
    (support H : ℝ) (hSupport : 0 < support) (hH : 0 < H) :
    ∃ cap > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (M : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ C > 0, ∀ (i : W.weights) (z : DressedSourceParameter s.val b)
        {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist),
        sourceFastSetup S.family S.member = sourceFastSetup (M.fast i) z →
        (∀ v, ‖physicalTorusUVJetFactor G S (M.O i z) 0 v - 1‖ ≤ 1/2) ∧
        ‖(∑ v, Complex.log (physicalTorusUVJetFactor G S (M.O i z) 0 v)) -
          (rgTorusVolume T : ℂ) * physicalT3NativeUVJetDensity (M.O i z)
            (sourceFastSetup (M.fast i) z)‖ ≤ C / (T.scale : ℝ) := by

  obtain ⟨I, A, cap₀, _, _, E, Q, hI, hA, hCap₀, _, _, hE, hQ, hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hSupport
  let capD := (1/8 : ℝ) / ((4*E) * (2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  refine ⟨min cap₀ (min 1 (min capD capJ)),
    lt_min hCap₀ (lt_min one_pos (lt_min (by dsimp [capD]; positivity) (by dsimp [capJ]; positivity))),
    ?_⟩
  intro W s b M hCap
  have hS : s.val ≤ cap₀ := hCap.trans (min_le_left ..)
  have hS₁ : s.val ≤ 1 := hCap.trans ((min_le_right ..).trans (min_le_left ..))
  have hSD : (4*E) * (2*I)^2 * s.val ≤ 1/8 := by
    have h := hCap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    have hpos : 0 < (4*E) * (2*I)^2 := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp (show s.val ≤ capD from h)
  have hSJ : (1+4*I) * s.val ≤ 1/16 := by
    have h := hCap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have hpos : 0 < 1 + 4*I := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp (show s.val ≤ capJ from h)
  let Idx := W.weights × DressedSourceParameter s.val b
  let O (iz : Idx) := M.O iz.1 iz.2
  let P (iz : Idx) := sourceFastSetup (M.fast iz.1) iz.2
  have hData (iz : Idx) := hChart iz.1.val (M.fast iz.1) rfl
    ((M.support_eq iz.1).le) hS iz.2 (O iz) (M.chart iz.1 iz.2)
  have hScale (iz : Idx) : (O iz).shell.dStar.val = s.val :=
    congrArg Subtype.val (M.chart iz.1 iz.2).1
  have hD₂ (iz : Idx) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O iz).shell.D q‖ ≤ 4*E := by
    have h := (hData iz).2.2.1 0 q
    norm_num at h ⊢
    linarith
  have hD₃ (iz : Idx) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ 3 (O iz).shell.D q‖ ≤ E * (Q / s.val) * 36 := by
    have h := (hData iz).2.2.1 1 q
    rw [hScale iz] at h
    norm_num [Nat.factorial] at h
    exact h
  have hParam (iz : Idx) : physicalChartParameterNorm (P iz).y ≤ s.val := by
    exact iz.2.property.trans (mul_le_of_le_one_left s.property.le
      ((M.fast iz.1).bStar_small.trans (dressedSourceFastScale_spec (M.fast iz.1).source).2.2.2.2))
  have hProfile (iz : Idx) : (O iz).shell.chi = honeycombShellCutoff :=
    (funext (M.chart iz.1 iz.2).2.2.2.2.2).trans rfl
  obtain ⟨C, hC, hGrid⟩ := physicalT3_nativeUVJetGridError_uniform_of_chartBounds O P
    honeycombShellCutoff honeycombShellCutoff_gevreyTwo honeycombShellCutoff_zero hProfile
    H s.val A I (4*E) (E * (Q / s.val) * 36) hH s.property hS₁ hA hI (by positivity)
    (mul_nonneg (mul_nonneg hE.le (div_nonneg hQ.le s.property.le)) (by norm_num))
    hScale (fun _ => rfl) (fun iz => (hData iz).2.1) (fun iz => (hData iz).1) hParam
    hD₂ hD₃ hSD hSJ
  refine ⟨C, hC, ?_⟩
  intro i z T hT hN G S hSetup
  exact hGrid (i,z) hT hN G S hSetup (M.chart i z).2.1
    (physicalTorusUVOuterCutoff_eq_of_physicalChart (M.fast i) z (M.O i z) (M.chart i z))

end

end TiltedIsing.Impl.RG.Packet3
