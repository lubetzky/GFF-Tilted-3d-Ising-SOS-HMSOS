-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedHistory
public import TiltedIsing.Impl.RG.CriticalFlowResizedEndpoint
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedSignedTrees
import all TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import Mathlib.Tactic

/-! # The fixed-dispersion theorem on the selected (C.3) base -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

private theorem packetFour_sampledRepresentation_of_shellBounds
    (K : JetFlowConstants)
    (hK : @JetFlowCalculusBounds coefficientRgReferenceSampler K) :
    ∃ r > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
      (V : JetKernel D.shell.p) (e δ : ℝ),
      0 ≤ δ → δ ≤ e → e ≤ r →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt K.κ K.ρ
        (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
      (∀ j, SourceRGShellBounds D j K.κ K.c₁ K.cΓ (g j)) →
      (∀ j, ‖H.normalization j - 1‖ ≤ e) →
      (∀ j, (H.localCoefficients j).magnitude ≤ e) →
      ∀ (κ : ℝ), κ ≤ K.κ → ∀ j,
        ConditionalRenormalizedTreesSampledRepresentationStatement D g H V κ K.ρ j := by
  obtain ⟨r, hr, hrK, hSmall⟩ := referencePlanar_preabsorption_smallness K
  refine ⟨r, hr, ?_⟩
  intro D g H V e δ hδ hδe her hInit hShell hNorm hLocal κ hκ j
  have he := her.trans hrK
  have he96 := he.trans (K.epsilon_le.trans (min_le_left _ _))
  have hρ : 0 < K.ρ := zero_lt_one.trans_le K.rho_ge_one
  have hFlow : ReferencePlanarP115MarkedTreeFlow D K (sourceRGIntegration D g) H j e δ := by
    refine ⟨hδe, he, ?_, fun k _ => hNorm k,
      referencePlanar_markedTree_normalization_reserve K H j e he (fun k _ => hNorm k),
      ?_, fun k _ => hLocal k, fun k _ => hSmall e δ hδ hδe her k⟩
    · intro k _
      exact (hShell k).1.2.some.oneStepEstimate K.ρ e (H.normalization k) hρ he96
    · intro k _ U
      rw [← coefficientRgReferenceSampler_trim, ← infraredScale_succ]
      exact @JetFlowCalculusBounds.trim_bound coefficientRgReferenceSampler K hK
        D.shell k (coefficientRgReferenceSampler_valid D (k + 1)) D.shell.p U
  exact sourceRG_sampledTreeRepresentation_of_shellControl D g H V K j hδ hκ hρ.le le_rfl
    hFlow (fun k _ => (hShell k).1.2) hInit j le_rfl

/-- At fixed physical dispersion, the native (C.3) profile gives the
literal fixed-dispersion statement on every selected base below a
common cutoff cap. The only reference input is GMT17 Proposition 10.
The endpoint and the real initial quartic are quantified inside the
fixed-dispersion statement (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_fixedDispersion_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Proposition10Input) :
    ∃ (κ : {u : ℝ // 0 < u}) (S : ℝ), 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        CriticalFlowFixedDispersionStatement (physicalNativeShellChart (movingNativeChart (P.O i y))) κ := by
  obtain ⟨Ctrim, κtrim, hCtrim, hκtrim, hTrim⟩ := packetFour_initialTrim_le_of_halfCutoffEndpoint
  let R := Real.sqrt 2
  have hR : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨aShell, S₁, κshell, c₁, cΓ, _, _, _, haShell, hS₁, hκshell, h₁, hΓ, _, _, _, hShell⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  obtain ⟨κcalc, hκcalc, hChoose⟩ := @jetFlow_choose_calculus_constants coefficientRgReferenceSampler
  let k : {u : ℝ // 0 < u} := ⟨min κcalc (min κshell κtrim),
    lt_min hκcalc (lt_min hκshell hκtrim)⟩
  obtain ⟨K, hKκ, hK₁, hKΓ, hK⟩ := hChoose k (min_le_left _ _) c₁ cΓ h₁ hΓ
  let κout : {u : ℝ // 0 < u} := ⟨K.κ, K.κ_pos⟩
  have hKshell : K.κ ≤ κshell := by rw [hKκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hKtrim : K.κ ≤ κtrim := by rw [hKκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S₀, e₀, c, C, κpair, ρpair, hS₀, he₀, hc, hC, hκpair, hκpairMax, hρpair, hPair⟩ :=
    physicalPacketFour_pairedHistory_on_resizes_of_proposition10 E support hsupport κout hPrinted
  let A := max 1 (max Ctrim (Ctrim / (3 * K.cS)))
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hAtrim : Ctrim ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAtree : Ctrim ≤ 3 * K.cS * A := by
    rw [mul_comm, ← div_le_iff₀ (by positivity [K.cS_pos] : 0 < 3 * K.cS)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  let L := 1 + c + criticalFlowHistoryDecayConstant * c
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith only [hc, mul_nonneg hDecay hc.le]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let ρ := max ρpair K.ρ
  have hρ : 0 < ρ := zero_lt_one.trans_le (hρpair.trans (le_max_left _ _))
  obtain ⟨r, hr, hRep⟩ := packetFour_sampledRepresentation_of_shellBounds K hK
  refine ⟨κout, min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W s b P hs i y
  let base := physicalNativeShellChart (movingNativeChart (P.O i y))
  change CriticalFlowFixedDispersionStatement base κout
  refine ⟨base.shell.dStar.val, base.shell.dStar.property, ?_⟩
  intro cut hcut _
  let D := criticalResizeCutoff base cut hcut
  let εmax := min 1 (min (e₀ / A) (min (aShell / A) (min (r / (L * A)) (1 / (2 * R * ρ)))))
  have hεmax : 0 < εmax := lt_min one_pos (lt_min (div_pos he₀ hA)
    (lt_min (div_pos haShell hA) (lt_min (div_pos hr (mul_pos hL hA)) (by positivity))))
  refine ⟨εmax, hεmax, c * A, mul_pos hc hA, C * A ^ 2, by positivity, K.ρ,
    zero_lt_one.trans_le K.rho_ge_one, ?_⟩
  intro ε hε U hU V hReal δ t hδ hδe ht hEnd B size
  have hCaps := hε
  simp only [εmax, le_min_iff] at hCaps
  obtain ⟨hε₁, hε₀, hεShell, hεTree, hεDegree⟩ := hCaps
  let e := A * ε.val
  let d := A * δ
  have he : 0 < e := mul_pos hA ε.property.1
  have hd : 0 ≤ d := mul_nonneg hA.le hδ
  have hde : d ≤ e ^ 2 := by
    dsimp only [d, e]
    calc
      A * δ ≤ A * ε.val ^ 2 := mul_le_mul_of_nonneg_left hδe hA.le
      _ ≤ A * (A * ε.val ^ 2) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hA₁) hA.le
      _ = _ := by ring
  have hdle : d ≤ e := mul_le_mul_of_nonneg_left
    (hδe.trans (by nlinarith only [mul_nonneg ε.property.1.le (sub_nonneg.mpr hε₁)])) hA.le
  have ht' : |t| ≤ c * e := ht.trans_eq (mul_assoc c A ε.val)
  have hDegree (w : ℝ) (hw : w ≤ ρ) : R * w * ε.val ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * R * ρ)).mp hεDegree
    calc
      R * w * ε.val ≤ R * ρ * ε.val :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hR.le) ε.property.1.le
      _ ≤ 1 / 2 := by linarith only [h, show ε.val * (2 * R * ρ) = 2 * (R * ρ * ε.val) by ring]
      _ ≤ 1 := by norm_num
  have hTrimPair := hTrim D κout hKtrim ρpair (zero_le_one.trans hρpair)
    ε (hDegree ρpair (le_max_left _ _)) U hU δ hEnd
  have hTrimPair₀ :=
    ((@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt_le_of_spatialWeight_le
      (ρ := ρpair) (div_pos D.shell.dStar.property (by positivity)).le hκpairMax).trans hTrimPair
  have hTrimPair' := hTrimPair₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAtrim hδ))
  have he₀' : e ≤ e₀ := by
    dsimp only [e]; rw [mul_comm]; exact (le_div_iff₀ hA).mp hε₀
  obtain ⟨x, hx, _, hxReal, hxStep, hUnique, hLimit, hz, hZ, hRatio⟩ :=
    hPair W s b P (hs.trans (min_le_left _ _)) i y cut hcut V hReal
      e d t he he₀' hd hde ht' hTrimPair'
  let size' := d + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
  have hsize0 : 0 ≤ size := add_nonneg (add_nonneg hδ
    (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
      (abs_nonneg _))) (sq_nonneg _)
  have hsize : size' ≤ A * size := by
    dsimp only [size', size, d]
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_left
      (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le (abs_nonneg _)) hA₁))
      (le_mul_of_one_le_left (sq_nonneg _) hA₁)
  have hBound : C * size' ≤ (C * A ^ 2) * size := by
    calc
      _ ≤ C * (A * size) := mul_le_mul_of_nonneg_left hsize hC.le
      _ ≤ C * (A ^ 2 * size) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hA₁)]) hsize0
      _ = _ := by ring
  refine ⟨x, ?_, hxReal, hxStep, ?_, ?_, ?_⟩
  · exact hx.trans_eq (mul_assoc c A ε.val).symm
  · intro y hy hyReal hyStep
    exact hUnique y (hy.trans_eq (mul_assoc c A ε.val)) hyReal hyStep
  · obtain ⟨l, hq, hl, hdec, hdist⟩ := hLimit
    exact ⟨l, hq, hl, fun j => (hdec j).trans
      (mul_le_mul_of_nonneg_right hBound (pow_nonneg criticalTailRatio_pos.le j)), hdist.trans hBound⟩
  · intro H N g P'
    refine ⟨hZ, ?_, ?_⟩
    · intro j
      apply (hRatio j).trans
      calc
        _ ≤ C * (A * (|t| + size)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply pow_le_pow_left₀ (show 0 ≤ |t| + size' from
            add_nonneg (abs_nonneg _) (add_nonneg (add_nonneg hd
              (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
                (abs_nonneg _))) (sq_nonneg _)))
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hA₁) hsize
        _ = _ := by ring
    · have hTrimTree := hTrim D κout hKtrim K.ρ (zero_le_one.trans K.rho_ge_one)
        ε (hDegree K.ρ (le_max_right _ _)) U hU δ hEnd
      have hTrimTree' : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
          K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * d) := by
        refine hTrimTree.trans (ENNReal.ofReal_le_ofReal ?_)
        exact (mul_le_mul_of_nonneg_right hAtree hδ).trans_eq (mul_assoc _ _ _)
      have heShell : e ≤ aShell := by
        dsimp only [e]; rw [mul_comm]; exact (le_div_iff₀ hA).mp hεShell
      have heTree : L * e ≤ r := by
        dsimp only [e]; rw [← mul_assoc, mul_comm]; exact (le_div_iff₀ (mul_pos hL hA)).mp hεTree
      have hRatioBound (j : ℕ) : |N.z j| ≤ e := by
        simpa only [(hz j).1, Complex.norm_real, Real.norm_eq_abs] using (hz j).2.2.1.le
      have hShell' (j : ℕ) : SourceRGShellBounds D j K.κ K.c₁ K.cΓ (g j) := by
        change SourceRGShellBounds D j K.κ K.c₁ K.cΓ
          (criticalCausalShells (criticalHalfCutoff D)
            (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
            N.z (criticalCumulativeNormalization N.z) false j)
        rw [← criticalComplexShells_ofReal D N.z N.z_zero false j]
        have hb := ((hShell W s b P (hs.trans (min_le_right _ _)) i y cut hcut).2
          (fun j => (N.z j : ℂ)) (fun j => by
            simpa only [Complex.norm_real, Real.norm_eq_abs] using (hRatioBound j).trans heShell) j).1
        obtain ⟨⟨hSupp, ⟨hTree⟩⟩, hSmooth⟩ := hb
        rw [hK₁, hKΓ]
        exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight hTree K.κ_pos.le hKshell⟩, hSmooth⟩
      have heL : e ≤ L * e := le_mul_of_one_le_left he.le hL₁
      have hcL : c * e ≤ L * e := by
        apply mul_le_mul_of_nonneg_right _ he.le
        dsimp only [L]
        linarith only [mul_nonneg hDecay hc.le]
      have hSmall : SourceCriticalHistorySmall H (L * e) (c * e) :=
        sourceCriticalHistorySmall_of_coordinates (mul_nonneg hc.le he.le) hcL
          (calc
            _ ≤ c * e + criticalFlowHistoryDecayConstant * (c * e) := add_le_add ht' le_rfl
            _ ≤ L * e := by dsimp only [L]; nlinarith only [he.le]) x hx
      have hNorm (j : ℕ) : ‖P'.normalization j - 1‖ ≤ L * e := by
        simpa only [P', criticalOuterHistory, sourceCriticalPrescribedHistory, add_sub_cancel_left,
          Complex.norm_real, Real.norm_eq_abs] using (hRatioBound (j + 1)).trans heL
      exact hRep D g P' V (L * e) d hd (hdle.trans heL) heTree hTrimTree' hShell' hNorm
        (packetFour_historyLocal_le H _ (mul_nonneg hc.le he.le) hSmall)
        K.κ le_rfl

end TiltedIsing.Impl.RG.Packet3
