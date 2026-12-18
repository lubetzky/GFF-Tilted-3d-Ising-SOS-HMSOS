-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceResponseCovariance
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
public import TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import all TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import Mathlib.Tactic

/-! # Compact-uniform response constants from the physical Taylor bounds -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

private theorem sourceKernelSum_le_of_dyadic
    {c B L R : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hdy : ∀ R ≥ 0, (∑' j : ℕ, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j *
      Real.exp (-c * Real.sqrt (R / 2 ^ j))) ≤ L * (1 + R) ^ (-(3 / 4 : ℝ)))
    (U : ℂ) (W : ℕ → ℂ)
    (hu : ‖U‖ ≤ B * Real.exp (-c * Real.sqrt R))
    (hw : ∀ j, ‖W j‖ ≤ B * (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j *
      Real.exp (-c * Real.sqrt (R / 2 ^ j)))) :
    ‖U + ∑' j, W j‖ ≤ 2 * L * B * (1 + R) ^ (-(3 / 4 : ℝ)) := by
  have hm := (dyadicSourceSum_summable (θ := 3 / 4) (by norm_num) hc R).hasSum.mul_left B
  have hW := (tsum_of_norm_bounded hm hw).trans (mul_le_mul_of_nonneg_left (hdy R hR) hB)
  have hU := hu.trans (mul_le_mul_of_nonneg_left
    (exp_neg_sqrt_le_of_dyadic (by norm_num) hc hdy hR) hB)
  exact (norm_add_le _ _).trans ((add_le_add hU hW).trans_eq (by ring))

/-- For fixed Taylor constants, choose a response constant before the
physical member. The functional uses a radius for each finite support,
and its scale and signed coefficients come from the same sampled
history. The two-source bound keeps the merger weight before the
dyadic sum (the proof of Lemma 5.33 [`lem:source-shell-summability`]; Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem hmsosCanonicalSampledBulkUniformResponse_of_physicalTaylorOn
    [LinearOrder FieldOccurrence] {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ Cr > 0,
    ∀ {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
      {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
      (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
      {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
      (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
      (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
      (r : Finset CoefficientRgEdge → ℝ),
      let w := movingFirstStepBulkKernel Q Kf L M sites y
      CoefficientRgSourceShellPhysicalTaylorOn D g H V w C c r →
      ∃ B : HmsosCanonicalAnalyticBulkResponse, B.C = Cr ∧ B.s₀ = infraredScale D.shell 0 ∧
        (∀ E, (B.sourceFunctional E).radius = min (r E) (1 / (2 * C * ((E.card : ℝ) + 1)))) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = coefficientRgFirstStepUltravioletSource w E) ∧
        ∀ E, (B.sourceFunctional E).scaleTerm = sourceRGSourceOnlyScaleTerm D g H V
          (F := E) (coefficientRgFirstStepSourceField w D.shell.p) := by
  classical
  obtain ⟨Cm, hCm, hMerge⟩ := twoSourceScaleSum_le (θ := 3 / 4) (by norm_num) (by norm_num) hc
  obtain ⟨Cd, hCd, hdy⟩ := dyadicSourceSum_le (θ := 3 / 4) (by norm_num) (by norm_num) (half_pos hc)
  let A := max 1 (2 * Cd)
  let Cr := max (C * A) (4 * Cd * (C ^ 2 * Cm))
  have hA : 1 ≤ A := le_max_left _ _
  have hCr : 0 < Cr := (mul_pos hC (zero_lt_one.trans_le hA)).trans_le (le_max_left _ _)
  refine ⟨Cr, hCr, ?_⟩
  intro Ξ ι _ F β hβ ξ hξ Q Cf Kf L M sites y D g H V r w h
  let U := coefficientRgFirstStepUltravioletSource w
  let G (j : ℕ) (E : Finset CoefficientRgEdge) :=
    sourceRGSourceOnlyScaleTerm D g H V (F := E) (coefficientRgFirstStepSourceField w D.shell.p) j
  let uv m (e : Fin m → CoefficientRgEdge) := coefficientRgSourceTupleReadout U e
  let shell j m (e : Fin m → CoefficientRgEdge) := coefficientRgSourceTupleReadout (G j) e
  choose T hTC hTr hTG hTU using fun E =>
    coefficientRgSourceTaylorControl_of_physicalTaylorOn hC hc.le h E
  obtain ⟨_, hu, hg, hbG, hbU, hG2⟩ := h
  have hDiff (E : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → CoefficientRgEdge)
      (he : ∀ i, e i ∈ E) :
      iteratedFDeriv ℂ m (coefficientRgProducerSourceLimit D g H V w E) 0
        (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) =
        (m.factorial : ℂ) * (uv m e + ∑' j, shell j m e) := by
    let v (i : Fin m) : E := ⟨e i, he i⟩
    obtain ⟨pu, hpu⟩ := hu E
    choose pg hpg using fun j => hg j E
    have compat {F} (hFE : F ⊆ E) (a : CoefficientRgFiniteSource F) :=
      coefficientRgSourceOnly_terms_eq_of_extension D g H V w a (coefficientRgSourceExtendTo F E a)
        (coefficientRgSourceExtendTo_zeroExtension hFE a)
    have eu (v' : Fin m → E) :=
      sourceTupleReadout_eq_on_of_powerSeries U hpu (fun hFE a => (compat hFE a).1) v'
    have eg (j) (v' : Fin m → E) :=
      sourceTupleReadout_eq_on_of_powerSeries (G j) (hpg j) (fun hFE a => (compat hFE a).2 j) v'
    have hs (f : CoefficientRgFiniteSource E → ℂ) (hf : AnalyticAt ℂ f 0)
        (σ : Equiv.Perm (Fin m)) :
        coefficientRgSourceTaylorReadout f (v ∘ σ) = coefficientRgSourceTaylorReadout f v := by
      unfold coefficientRgSourceTaylorReadout
      exact congrArg ((m.factorial : ℂ)⁻¹ * ·) (hf.contDiffAt.iteratedFDeriv_comp_perm
        (fun i => (Pi.single (v i) 1 : CoefficientRgFiniteSource E)) σ)
    have hperm (σ : Equiv.Perm (Fin m)) :
        (T E).coefficient m (v ∘ σ) = uv m e + ∑' j, shell j m e := by
      unfold CoefficientRgSourceTaylorControl.coefficient
      rw [hTU E, eu, hs _ hpu.analyticAt, ← eu v]
      apply congrArg (fun z : ℂ => uv m e + z)
      exact tsum_congr fun j => by
        rw [hTG E, eg, hs _ (hpg j).analyticAt, ← eg j v]
        rfl
    calc
      _ = ∑ σ : Equiv.Perm (Fin m), (T E).coefficient m (v ∘ σ) :=
        (T E).iteratedFDeriv_limit_single m v
      _ = _ := by
        simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
  let resp := coefficientRgProducerResponse D g H V w
  have heq (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      resp m e = (m.factorial : ℂ) * (uv m e + ∑' j, shell j m e) :=
    hDiff _ m e (mem_coefficientRgEdgeTupleSupport e)
  have hR {m} (e : Fin m → CoefficientRgEdge) :
      0 ≤ infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e :=
    mul_nonneg (by simp [infraredScale, D.shell.dStar.property.le]) (coefficientRgEdgeTupleDiameter_nonneg e)
  have hexp (x : ℝ) : Real.exp (-c * Real.sqrt x) ≤ Real.exp (-(c / 2) * Real.sqrt x) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le (Real.sqrt_nonneg x)])
  have hSum (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖uv m e + ∑' j, shell j m e‖ ≤ 2 * Cd * C ^ m *
        (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) := by
    apply sourceKernelSum_le_of_dyadic (half_pos hc).le (pow_nonneg hC.le m) (hR e) hdy
    · exact (hbU m e).trans (mul_le_mul_of_nonneg_left (hexp _) (pow_nonneg hC.le m))
    · intro j
      rw [← infraredScale_mul_eq_div D.shell j, ← two_rpow_neg_three_mul_div_four_eq, ← mul_assoc]
      exact (hbG j m e).trans (mul_le_mul_of_nonneg_left (hexp _)
        (mul_nonneg (pow_nonneg hC.le m) (Real.rpow_nonneg (by norm_num) _)))
  have hPair (e : Fin 2 → CoefficientRgEdge) :
      ‖uv 2 e + ∑' j, shell j 2 e‖ ≤ 2 * Cd * (C ^ 2 * Cm) *
        (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ)) := by
    let R := infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e
    let P := (1 + R) ^ (-(3 / 4 : ℝ))
    have hP : 0 ≤ P := Real.rpow_nonneg (by linarith [hR e]) _
    have hG (j) := mul_le_mul_of_nonneg_left (hMerge R (hR e) j) (pow_nonneg hC.le 2)
    have he (k) : infraredScale D.shell k * coefficientRgEdgeTupleDiameter e = R / 2 ^ k :=
      infraredScale_mul_eq_div _ _ _
    have hW (j) := (hG2 j e).trans (by simpa only [he] using hG j)
    have h0 := hMerge R (hR e) 0
    norm_num at h0
    have hU := (hbU 2 e).trans (mul_le_mul_of_nonneg_left
      (show Real.exp (-c * Real.sqrt R) ≤ _ from by simpa only [neg_mul] using h0)
      (pow_nonneg hC.le 2))
    have hu' : ‖uv 2 e‖ ≤ C ^ 2 * Cm * P * Real.exp (-(c / 2) * Real.sqrt R) := by
      simpa only [P, neg_mul, mul_assoc] using hU
    have hw' (j : ℕ) : ‖shell j 2 e‖ ≤ C ^ 2 * Cm * P *
        (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ j))) := by
      refine (hW j).trans_eq ?_
      simp only [P, neg_mul]
      ring
    refine (sourceKernelSum_le_of_dyadic (half_pos hc).le (by positivity)
      (hR e) hdy _ _ hu' hw').trans_eq ?_
    rw [← one_add_rpow_three_quarters_sq (hR e)]
    change 2 * Cd * (C ^ 2 * Cm * P) * P = 2 * Cd * (C ^ 2 * Cm) * (P * P)
    ring
  refine ⟨{
    sourceFunctional := fun E => (T E).functional
    source_restriction_compatible := fun _ _ hEG a =>
      coefficientRgSourceSeriesLimit_firstStep_extend D g H V w hEG a
    coefficient := resp
    translation_covariant :=
      coefficientRgProducerResponse_movingFirstStep_translation_covariant Q Kf L M sites y D g H V
    C := Cr
    C_pos := hCr
    s₀ := infraredScale D.shell 0
    s₀_pos := by simp [infraredScale, D.shell.dStar.property]
    one_source_bound := ?_
    response_decay := ?_
    pair_response_decay := ?_
    coefficient_is_source_derivative := fun E m _ e he => (heq m e).trans (hDiff E m e he).symm },
    rfl, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro e
    rw [heq, norm_mul, Nat.factorial_one, Nat.cast_one, norm_one, one_mul]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos (x := 1 + infraredScale D.shell 0 *
      coefficientRgEdgeTupleDiameter (fun _ : Fin 1 => e)) (by linarith [hR (fun _ : Fin 1 => e)])
      (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    calc
      _ ≤ 2 * Cd * C ^ 1 * 1 := (hSum 1 _).trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ = C * (2 * Cd) := by ring
      _ ≤ Cr := (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le).trans (le_max_left _ _)
  · intro m hm e
    rw [heq, norm_mul, Complex.norm_natCast]
    have hP := Real.rpow_nonneg (by linarith [hR e] : 0 ≤ 1 + infraredScale D.shell 0 *
      coefficientRgEdgeTupleDiameter e) (-(3 / 4 : ℝ))
    have hCA : 2 * Cd * C ^ m ≤ Cr ^ m := by
      calc
        _ ≤ A ^ m * C ^ m := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_self_pow₀ hA (by omega))) (by positivity)
        _ = (C * A) ^ m := by rw [mul_pow, mul_comm]
        _ ≤ Cr ^ m := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
    refine (mul_le_mul_of_nonneg_left (hSum m e) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCA (Nat.cast_nonneg _)) hP
  · intro e
    rw [heq, norm_mul, Complex.norm_natCast, Nat.factorial_two, Nat.cast_ofNat]
    have hP := Real.rpow_nonneg (by linarith [hR e] : 0 ≤ 1 + infraredScale D.shell 0 *
      coefficientRgEdgeTupleDiameter e) (-(3 / 2 : ℝ))
    calc
      _ ≤ 2 * (2 * Cd * (C ^ 2 * Cm) * _ ) :=
        mul_le_mul_of_nonneg_left (hPair e) (by norm_num)
      _ = (4 * Cd * (C ^ 2 * Cm)) * _ := by ring
      _ ≤ Cr * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hP
  · intro E
    change (T E).radius = _
    rw [CoefficientRgSourceTaylorControl.radius, hTC E, hTr E]

end TiltedIsing.Impl.Transfer

end
