-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedShells
public import TiltedIsing.Impl.RG.CoefficientRgComplexBetaCauchy
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2NonreferenceCauchy
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # Holomorphic history lines with the physical endpoint fixed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Metric Set
open scoped ENNReal

private theorem physicalPacketFour_annularCurvature_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S m E : ℝ, 0 < S ∧ 0 < m ∧ 0 < E ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
          E * D.shell.dStar.val ≤ 1 / 8 ∧
          ∀ k w q, q ∈ adaptedInfraredMomentumAnnulus D k →
            ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
              E * infraredScale D.shell k ^ 2 := by
  obtain ⟨I, _, S, _, _, B, Q, hI, _, hS, _, _, hB, _, hPhysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let E := (4 * B) * (2 * I) ^ 2
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨min S ((1/8)/E), I⁻¹, E, lt_min hS (by positivity), inv_pos.mpr hI, hE, ?_⟩
  intro W s b P hs i y base cut hcut D
  have hO := P.chart i y
  obtain ⟨hInv, _, hJet, _⟩ := hPhysical i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y (P.O i y) hO
  have hInv' : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := hInv
  have hstar : D.shell.dStar.val ≤ s.val := by
    refine hcut.trans ?_
    change (P.O i y).shell.dStar.val / 2 ≤ s.val
    have hOuter : (P.O i y).shell.dStar = s := hO.1
    rw [hOuter]
    linarith only [s.property]
  refine ⟨?_,?_,?_⟩
  · let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by norm_num [q, jetMomentumBasis, Prod.norm_def]
    have h := D.A.symm.toContinuousLinearMap.le_opNorm (D.A q)
    change ‖D.A.symm (D.A q)‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ at h
    rw [D.A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul hInv' (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  · rw [mul_comm, ← le_div_iff₀ hE]
    exact hstar.trans (hs.trans (min_le_right _ _))
  · intro k w q hq
    have hDD (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ 4 * B := by
      have hh := hJet 0 x
      norm_num [Nat.factorial] at hh
      exact hh.trans_eq (by ring)
    have hq' : ‖q‖ ≤ (2 * I) * infraredScale D.shell k := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ I * (2 * infraredScale D.shell k) :=
          mul_le_mul hInv' ((momentumProductNorm_le _).trans hq.2) (norm_nonneg _) hI.le
        _ = _ := by ring
    have ht := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 (4 * B) (by positivity)
      hDD (D.shell.p w) q
    rw [D.shell.zero, sub_zero, (D.shell.hasDifferential w).fderiv] at ht
    calc
      _ ≤ (4 * B) * ‖q‖ ^ 2 := ht
      _ ≤ (4 * B) * ((2 * I) * infraredScale D.shell k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq' 2) (by positivity)
      _ = _ := by dsimp only [E]; ring

/-- The native residual is holomorphic on the closed-disc history
lines used for Cauchy's inequality. Every line keeps the initial
physical kernel fixed. Its radius is the history radius divided by
the sum of the two direction bounds (§5.4.2 [`sec:critical-flow`]). -/
theorem physicalPacketFour_nonreferenceHistoryLine_on_resizes
    (support : ℝ) (hsupport : 0 < support) (κmax : {u : ℝ // 0 < u}) :
    ∃ S e₀ : ℝ, 0 < S ∧ 0 < e₀ ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
            (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
              κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
            ∀ (H H' : SourceCriticalComplexHistory) (hq hl : ℝ),
              0 ≤ hq → 0 ≤ hl → 0 < hq + hl →
              H.InDomain e → H'.InDomain e →
              (∀ k, criticalFlowHistoryWeight k * ‖H'.q k - H.q k‖ ≤ hq) →
              (∀ k, ‖H'.lambda k - H.lambda k‖ ≤ hl) →
              ∀ j, ∀ c ∈ segment ℝ (0 : ℂ) 1,
                DiffContOnCl ℂ (fun u => sourceCriticalComplexNonreferenceBeta D V
                  (coefficientRgComplexHistoryLine H H' u) j) (ball c (e / (hq + hl))) := by
  obtain ⟨S₀,m,E,hS₀,hm,hE,hAnnulus⟩ :=
    physicalPacketFour_annularCurvature_on_resizes support hsupport
  obtain ⟨a,S₁,σ,c₁,Γ,_,e₁,B,ha,hS₁,hσ,hc₁,hΓ,_,he₁,hB,hCurvature⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨u,hu,hChoose⟩ := jetFlow_choose_calculus_constants
  let k : {x : ℝ // 0 < x} := ⟨min u (min σ κmax.val),lt_min hu (lt_min hσ κmax.property)⟩
  obtain ⟨K,hκ,hK₁,hKΓ,hK⟩ := hChoose k (min_le_left _ _) c₁ Γ hc₁ hΓ
  let b₀ := min a K.ε₀
  have hb₀ : 0 < b₀ := lt_min ha K.epsilon_pos
  have hbK : b₀ ≤ K.ε₀ := min_le_right _ _
  have hb96 : b₀ ≤ 1 / 96 := hbK.trans (K.epsilon_le.trans (min_le_left _ _))
  obtain ⟨r₀,hr₀,hPrefix⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl K hK hm hb₀ hb96
  let r := min (min r₀ e₁) (Real.sqrt ((b₀/2)/B))
  have hr : 0 < r := lt_min (lt_min hr₀ he₁) (Real.sqrt_pos.mpr (by positivity))
  let e₀ := min (r/6) (min (K.ε₀/3) (Real.sqrt (3 * K.cS * K.ε₀)))
  have hBudget : 0 < 3 * K.cS * K.ε₀ := by positivity [K.cS_pos,K.epsilon_pos]
  have he₀ : 0 < e₀ := lt_min (by positivity) (lt_min (by positivity [K.epsilon_pos])
    (Real.sqrt_pos.mpr hBudget))
  refine ⟨min S₀ S₁,e₀,lt_min hS₀ hS₁,he₀,K.κ,K.ρ,K.κ_pos,?_,K.rho_ge_one,?_⟩
  · rw [hκ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  intro W s b P hs i y base cut hcut D V e δ he her hδ hδe hV H H' hq hl hq₀ hl₀ hpos hH hH' hq' hl' j
  obtain ⟨hLinear,hReserve,hAnn⟩ := hAnnulus W s b P (hs.trans (min_le_left _ _)) i y cut hcut
  obtain ⟨hScalar,hShells⟩ := hCurvature W s b P (hs.trans (min_le_right _ _)) i y cut hcut
  have hShell (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ ≤ a) (j : ℕ) (ref : Bool) :
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z ref j))
        K.κ (infraredScale D.shell j) K.c₁ K.cΓ) := by
    have ht : SourceRGShellBounds D j σ c₁ Γ (criticalComplexShells D z ref j) := by
      cases ref
      · exact (hShells z hz j).1
      · exact (hShells z hz j).2.1
    rw [hK₁,hKΓ]
    exact coefficientRgReferenceTreeControl_of_smallerWeight ht.1.2.some K.κ_pos.le
      (hκ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hV' : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * K.ε₀) := by
    have h := pow_le_pow_left₀ he.le (her.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt hBudget.le] at h
    exact hV.trans (ENNReal.ofReal_le_ofReal (hδe.trans h))
  have heR : 3 * e < r := by linarith [her.trans (min_le_left _ _ : e₀ ≤ _)]
  have heK : 3 * e ≤ K.ε₀ := by
    linarith [her.trans ((min_le_right _ _).trans (min_le_left _ _) : e₀ ≤ _)]
  have hRatios (l : ℕ → ℂ) (hl : ∀ k, ‖l k‖ ≤ 3 * e) (j : ℕ) :
      ‖criticalComplexScalarHistory D l j‖ < b₀ := by
    have h := hScalar l r hr.le ((min_le_left _ _).trans (min_le_right _ _))
      (fun k => (hl k).trans heR.le) j
    have hsq := pow_le_pow_left₀ hr.le (min_le_right _ _ : r ≤ _) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hhalf := (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq
      (show B * ((b₀ / 2) / B) = b₀ / 2 by field_simp)
    exact (h.trans hhalf).trans_lt (by linarith)
  exact sourceCriticalComplexNonreferenceBeta_diffContOnCl_of_shellControl D K hK V hV'
    H H' j he hq₀ hl₀ hpos heR heK hb₀ hbK hE.le hReserve (fun k _ => hAnn k)
    hH hH' hq' hl' hRatios
    (fun j => (hPrefix D r hr ((min_le_left _ _).trans (min_le_left _ _)) hLinear
      (fun z hz j => hShell (fun _ => z) (fun _ => hz.trans (min_le_left _ _)) j true) j).1)
    (fun U hU k _ ref => hShell (criticalComplexScalarHistory D U.lambda)
      (fun j => (hRatios U.lambda hU.2 j).le.trans (min_le_left _ _)) k ref)

end TiltedIsing.Impl.RG.Packet3
