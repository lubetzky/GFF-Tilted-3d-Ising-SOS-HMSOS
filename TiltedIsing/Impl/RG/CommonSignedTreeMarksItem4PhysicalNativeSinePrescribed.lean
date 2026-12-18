-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSinePencil
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineContact
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineZero
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalLiftBirth
import Mathlib.Tactic

/-! # The nonlinear native covariance on prescribed histories -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric Filter
open scoped ENNReal Topology

/-- On an admitted prescribed history in the native two-start chart, the
signed pencil differentiates the actual nonlinear covariance. The shell
activity in each birth restriction may be any positive upper bound on
the incoming ratio direction at that shell. -/
theorem chartTwoStartUnit_prescribedCovariance_of_primitive
    (D : InfraredShellData) {c₁ cΓ cap : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hcap : 0 < cap) (hPrim : ChartTwoStartUnitPrescribedPrimitive D c₁ cΓ cap) :
    let K := chartTwoStartUnitCandidate D
    ∃ (Q Qin : JetKernelTreeNormParameters) (Qout : ℕ → JetKernelTreeNormParameters)
      (ε₀ κ b C rWide r R₀ : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < r ∧
      r < rWide ∧ rWide < 1 ∧ 0 < R₀ ∧ Q.s = infraredScale D 0 ∧ Q.κ ≤ cap ∧
      (∀ J, 0 < (Qout J).κ ∧ 1 ≤ (Qout J).ρ ∧ (Qout J).s = infraredScale D (J + 1)) ∧
      ∀ (W : RenormalizedQuasiparticleInteraction), W.fermiPoint = K.p →
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (V : JetKernel K.p), wickJoinedNormAt V Q.κ Q.ρ Q.s < ENNReal.ofReal (ε.val * R₀) →
      ∀ (J : ℕ),
      ∃ B R : Item4PhysicalHistory J → JetKernelTreeFullSpace K.p (Qout J),
        ∀ x ∈ ball (0 : Item4PhysicalHistory J) ε.val,
          let h := item4PhysicalHistory x
          (B x).val = K.step (j := J) (fun i => h i.val) (K.prescribed V h J) ∧
          (R x).val = K.rem (J + 1) (B x).val ∧
          HasFDerivAt B (fderiv ℂ B x) x ∧ HasFDerivAt R (fderiv ℂ R x) x ∧
          ∀ (v : Item4PhysicalHistory J) (η : ℕ → ℝ), (∀ k, 0 < η k) →
            (∀ k, ‖(item4PhysicalHistory v k).2‖ ≤ η k) →
            let p : Item4Pencil K := ⟨JetKernel.zero K.p, h,
              chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) h, η, ε.val, 0⟩
            ∃ (y : Item4EndpointCoordinates K.p Qin J) (L : Item4Lift K Qin (Qout J) J),
              let d := item4PhysicalPrefixDirection (Q := Qin) v ε.val η
              y.endpoint.smul (ε.val : ℂ) = V ∧ y.2 = 0 ∧ y ∈ ball 0 r ∧
              HasSum (fun a => L.marked a y d) (fderiv ℂ B x v) ∧
              HasSum (fun a => L.trimMarked a y d) (fderiv ℂ R x v) ∧
              (∀ a, (L.marked a y d).val = p.mark y d a ∧
                (L.trimMarked a y d).val = K.rem (J + 1) (p.mark y d a)) ∧
              ∀ k : Fin (J + 1), p.RestrictedMass y d 0 κ b C k := by
  classical
  intro K
  obtain ⟨QS, OS, εS, κ, b, C, rWide, r, heS, heS₉₆, hκ, hb, hC, hr, hrr,
    hrWide, hQS, hQScap, hOS, hSign⟩ :=
    chartTwoStartUnit_signedPrescribedPencil_of_primitive D hc₁ hcΓ hcap hPrim
  obtain ⟨QC, OC, εC, N, heC, heC₉₆, hN, hQC, hQCpos, hQCcap, hOC, hCorr⟩ :=
    chartTwoStartUnit_correctionPencil_of_primitive D hc₁ hcΓ hcap hPrim
  let Q : JetKernelTreeNormParameters :=
    ⟨max QS.κ QC.κ, max QS.ρ QC.ρ, infraredScale D 0,
      QS.rho_pos.trans_le (le_max_left _ _), div_pos D.dStar.property (by positivity)⟩
  let O (J : ℕ) : JetKernelTreeNormParameters :=
    ⟨min (OS J).κ (OC J).κ, min (OS J).ρ (OC J).ρ, infraredScale D (J + 1),
      lt_min (OS J).rho_pos (OC J).rho_pos, div_pos D.dStar.property (by positivity)⟩
  let R₀ := min r item4InnerRadius
  have hInner : 0 < item4InnerRadius := by norm_num [item4InnerRadius]
  have hε₀ : min εS εC ≤ 1 / 96 := (min_le_left _ _).trans heS₉₆
  refine ⟨Q, QS, O, min εS εC, κ, b, C, rWide, r, R₀, lt_min heS heC, hε₀, hκ, hb,
    hC, hr, hrr, hrWide, lt_min hr hInner, rfl, max_le hQScap hQCcap, fun J => ⟨lt_min ((hOS J).1.symm ▸ hκ) (hOC J).1,
      le_min ((hOS J).2.1.symm ▸ hb) (hOC J).2.1, rfl⟩, ?_⟩
  intro W hW ε he V hV J
  have hε₁ : ε.val ≤ 1 := (he.trans hε₀).trans (by norm_num)
  have hεHalf : ε.val ≤ 1 / 2 := (he.trans hε₀).trans (by norm_num)
  have hVS : wickJoinedNormAt V QS.κ QS.ρ QS.s < ENNReal.ofReal (ε.val * r) := by
    rw [hQS]
    refine ((item4_joined_mono_reserve V (le_max_left _ _) QS.rho_pos.le
      (le_max_left _ _) Q.scale_pos.le).trans_lt hV).trans_le ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) ε.property.1.le)
  have hVC : wickJoinedNormAt V QC.κ QC.ρ QC.s < ENNReal.ofReal (ε.val * item4InnerRadius) := by
    rw [hQC]
    refine ((item4_joined_mono_reserve V (le_max_right _ _) QC.rho_pos.le
      (le_max_right _ _) Q.scale_pos.le).trans_lt hV).trans_le ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) ε.property.1.le)
  obtain ⟨IS, hIS, _⟩ := item4Physical_outputInclusion_of_weights (p := K.p) (OS J) (O J)
    (hOS J).2.2 (min_le_left _ _) (min_le_left _ _)
  obtain ⟨IC, hIC, hNC⟩ := item4Physical_outputInclusion_of_weights (p := K.p) (OC J) (O J)
    (hOC J).2.2 (min_le_right _ _) (min_le_right _ _)
  have hκO : 0 < (O J).κ := lt_min ((hOS J).1.symm ▸ hκ) (hOC J).1
  have hbO : 1 ≤ (O J).ρ := le_min ((hOS J).2.1.symm ▸ hb) (hOC J).2.1
  let E := Item4PhysicalHistory J
  have hκC : 0 ≤ QC.κ := hQCpos.le
  have hRatio (x : E) (hx : x ∈ ball 0 ε.val) (k : ℕ) :
      ‖(item4PhysicalHistory x k).2‖ ≤ 1 / 2 :=
    (norm_snd_le _).trans ((item4PhysicalHistory_norm_le x k).trans
      ((mem_ball_zero_iff.mp hx).le.trans hεHalf))
  have hCorrections (x : E) (hx : x ∈ ball 0 ε.val) (v : E) :
      ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        let u := item4PhysicalHistory (x + t • v)
        let dg := chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) (item4PhysicalHistory x)
        let a := max 1 ‖v‖
        let c := ((a : ℂ) * t)^2
        let e k := rescalePairing
          ((K.physicalItem4Pair u k).perturb
            ((K.physicalItem4Pair (item4PhysicalHistory x) k).perturb (dg k)
              (if k ≤ J then t else 0)) (-1)) (-c⁻¹)
        c ≠ 0 ∧ c ∈ ball (0 : ℂ) item4InnerRadius ∧ ‖c‖ ≤ a^2 * ‖t‖^2 ∧
        x + t • v ∈ ball (0 : E) ε.val ∧
        Nonempty (JetKernelTreeShellControl (e 0) QC.κ (infraredScale D 0) c₁ cΓ) ∧
        ∀ k < J, Nonempty (SineBranchShellControl (e (k + 1)) QC.κ
          (infraredScale D (k + 1)) c₁ cΓ (chartInnerLineRadius D)) := by
    let a := max 1 ‖v‖
    have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    let c (t : ℂ) := ((a : ℂ) * t)^2
    have hc : Continuous c := by fun_prop
    have hMove : Continuous (fun t : ℂ => x + t • v) := by fun_prop
    have hx₀ : x + (0 : ℂ) • v ∈ ball (0 : E) ε.val := by simpa only [zero_smul, add_zero] using hx
    have hc₀ : c 0 ∈ ball (0 : ℂ) item4InnerRadius := by simpa [c] using (mem_ball_self hInner : (0 : ℂ) ∈ _)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hc₀),
      hMove.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx₀)] with t htC ht
    intro ht₀ u dg a' c' e
    have hcNe : c t ≠ 0 := pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') ht₀)
    have hcNorm : ‖c t‖ = a^2 * ‖t‖^2 := by
      rw [show c t = _ from rfl, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha, mul_pow]
    have hVa (k : ℕ) : ‖(item4PhysicalHistory v k).2‖ ≤ a :=
      (norm_snd_le _).trans ((item4PhysicalHistory_norm_le v k).trans (le_max_right _ _))
    have heBounds := (hPrim hκC hQCcap (item4PhysicalHistory x) (item4PhysicalHistory v)
      rfl rfl (fun _ => a) (fun _ => ha) hVa).2.2 t (c t) (norm_pos_iff.mpr hcNe)
    have hU : u = item4PhysicalHistory x + t • item4PhysicalHistory v :=
      item4PhysicalHistory_affine x v t
    have hC' : c' = c t := rfl
    have he (k : ℕ) (hk : k ≤ J) :
        e k = rescalePairing
          ((K.physicalItem4Pair (item4PhysicalHistory x + t • item4PhysicalHistory v) k).perturb
            ((K.physicalItem4Pair (item4PhysicalHistory x) k).perturb (dg k) t) (-1))
          (-(c t)⁻¹) := by
      simp only [e, ite_eq_left hk, hU, hC']
    refine ⟨hcNe, htC, hcNorm.le, ht, ?_, ?_⟩
    · rw [he 0 (Nat.zero_le J)]
      exact heBounds.1
    · intro k hk
      have hSize : ‖t * (item4PhysicalHistory v (k + 1)).2‖ ^ 2 ≤ ‖c t‖ := by
        rw [hcNorm, norm_mul, mul_pow, mul_comm]
        gcongr
        exact hVa _
      rw [he (k + 1) (Nat.succ_le_of_lt hk)]
      exact heBounds.2 k (hRatio x hx _) (by rw [← item4PhysicalHistory_affine]; exact hRatio _ ht _) hSize
  have hCorrData (x : E) (hx : x ∈ ball 0 ε.val) (e : ℕ → JetKernelOneStepPairingData K.p)
      (h₀ : Nonempty (JetKernelTreeShellControl (e 0) QC.κ (infraredScale D 0) c₁ cΓ))
      (hE : ∀ k < J, Nonempty (SineBranchShellControl (e (k + 1)) QC.κ
        (infraredScale D (k + 1)) c₁ cΓ (chartInnerLineRadius D))) :=
    hCorr W hW ε (he.trans (min_le_right _ _)) V hVC J x (mem_ball_zero_iff.mp hx).le e h₀ hE
  have hValues (x : E) (hx : x ∈ ball 0 ε.val) :
      let u := item4PhysicalHistory x
      ∃ B R : JetKernelTreeFullSpace K.p (O J),
        B.val = K.step (j := J) (fun i => u i.val) (K.prescribed V u J) ∧
        R.val = K.rem (J + 1) B.val ∧ (0 < J → ‖B‖ ≤ N J) ∧ ‖R‖ ≤ N J := by
    let u := item4PhysicalHistory x
    let e := chartTwoStartUnit_prescribedTangent (item4PhysicalHistory (0 : E)) u
    obtain ⟨⟨_, hT₀⟩, hT, _⟩ := hPrim hκC hQCcap u (item4PhysicalHistory (0 : E))
      rfl rfl (fun _ => 1) (fun _ => one_pos)
      (fun k => ((norm_snd_le _).trans (item4PhysicalHistory_norm_le (0 : E) k)).trans (by simp))
    simp only [one_mul] at hT₀
    obtain ⟨y, L, _, _, hy, _, hBound, hA, hR⟩ :=
      hCorrData x hx e hT₀ (fun k _ => by
        have h := (hT k (hRatio x hx _)).2
        simp only [one_mul] at h
        exact h)
    exact ⟨IC (L.action y), IC (L.remainder y), (hIC _).trans hA,
      (hIC _).trans (hR.trans (congrArg _ (hIC _).symm)),
      fun hJ => (hNC _).trans ((hBound y hy).1 hJ), (hNC _).trans (hBound y hy).2⟩
  let B (x : E) := if hx : x ∈ ball 0 ε.val then (hValues x hx).choose else 0
  let R (x : E) := if hx : x ∈ ball 0 ε.val then (hValues x hx).choose_spec.choose else 0
  have hVal (x : E) (hx : x ∈ ball 0 ε.val) :
      let h := item4PhysicalHistory x
      (B x).val = K.step (j := J) (fun i => h i.val) (K.prescribed V h J) ∧
      (R x).val = K.rem (J + 1) (B x).val ∧ (0 < J → ‖B x‖ ≤ N J) ∧ ‖R x‖ ≤ N J := by
    simpa only [B, R, dite_eq_left hx] using (hValues x hx).choose_spec.choose_spec
  have hContact (x : E) (hx : x ∈ ball 0 ε.val) (v : E) (η : ℕ → ℝ)
      (hη : ∀ k, 0 < η k) (hηv : ∀ k, ‖(item4PhysicalHistory v k).2‖ ≤ η k) :
      let p : Item4Pencil K := ⟨JetKernel.zero K.p, item4PhysicalHistory x,
        chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) (item4PhysicalHistory x), η, ε.val, 0⟩
      ∃ T : Item4PhysicalContact K QS (O J) J B R rWide r 0 κ b C x v,
        T.pencil = p ∧ T.base.endpoint.smul (ε.val : ℂ) = V ∧ T.base.2 = 0 ∧
        T.direction = item4PhysicalPrefixDirection v ε.val η := by
    intro p
    obtain ⟨y, L, hyV, hy₀, hy, hS, hD, hBirth⟩ :=
      hSign W hW ε (he.trans (min_le_left _ _)) V hVS J x (mem_ball_zero_iff.mp hx).le v η hη hηv
    have hS' := p.normalReserve_map_of_kernelIdentity L IS hIS hrr.le hS
    have hD' := p.hasDifferential_map_of_kernelIdentity L IS hIS hrr.le
      ((hrr.trans hrWide).le) hκO hbO rfl (by norm_num [p]) hS hBirth
    have hBirth' := p.birthDifferential_map_of_kernelIdentity L IS hrr.le hS hBirth
    by_cases hZero : J = 0
    · subst J
      have hyVP : p.V.add (y.endpoint.smul (p.activity : ℂ)) = V := by
        change (JetKernel.zero K.p).add (y.endpoint.smul (ε.val : ℂ)) = V
        rw [hyV]
        apply JetKernel.ext_value
        funext n l q
        exact zero_add _
      obtain ⟨T, hTP, _, hTbase, hTdir⟩ := p.physicalContact_nativeZero D B R x v V hx
        rfl y hy₀ hyVP ε.property.1 (hη 0) (L.mapPhysicalOutput IS) hy hS' hD' hBirth'
        (fun l m => by simp [p, chartTwoStartUnit_prescribedTangent, rescalePairing])
        (fun w hw => ⟨(hVal w hw).1, (hVal w hw).2.1⟩)
      exact ⟨T, hTP, hTbase.symm ▸ hyV, hTbase.symm ▸ hy₀, hTdir⟩
    · have hJ := Nat.pos_of_ne_zero hZero
      obtain ⟨T, hTP, _, hTbase, hTdir⟩ :=
        K.item4Physical_nativeContact_of_prefixCorrections (Qcorr := QC) B R x v V
          p.covarianceDirection η ε.property.1 (fun k _ => hη k) hε₁ hx (hN J)
          y hy₀ hyV hy (fun w hw => ⟨(hVal w hw).1, (hVal w hw).2.1⟩)
          p rfl (L.mapPhysicalOutput IS) hS' hD' hBirth' (K := (max 1 ‖v‖)^2) (by
            filter_upwards [hCorrections x hx v] with t ht
            intro ht₀ u
            obtain ⟨hcNe, hcBall, hcSize, hMove, he₀, hePos⟩ := ht ht₀
            let c := (((max 1 ‖v‖ : ℝ) : ℂ) * t)^2
            let e k := rescalePairing
              ((K.physicalItem4Pair u k).perturb
                ((K.physicalItem4Pair (item4PhysicalHistory x) k).perturb (p.covarianceDirection k)
                  (if k ≤ J then t else 0)) (-1)) (-c⁻¹)
            obtain ⟨w, L', hwV, hw₀, hw, hNormal, hBound, _, _⟩ :=
              hCorrData (x + t • v) hMove e he₀ hePos
            have hR : item4InnerRadius ≤ item4OuterRadius := by norm_num [item4InnerRadius, item4OuterRadius]
            refine ⟨c, ε.val, w, hcNe, hcBall, hcSize, hw₀, hw, hwV, L'.mapPhysicalOutput IC,
              Item4Pencil.normalReserve_map_of_kernelIdentity _ L' IC hIC hR hNormal, ?_⟩
            intro w' hw'
            have hEq := Item4Pencil.mapPhysicalOutput_values _ L' IC hNormal hw'
            obtain ⟨hA, hT⟩ := hBound w' hw'
            rw [hEq.1, hEq.2]
            exact ⟨(hNC _).trans (hA hJ), (hNC _).trans hT⟩)
      exact ⟨T, hTP, hTbase.symm ▸ hyV, hTbase.symm ▸ hy₀, hTdir⟩
  have hDir (x : E) (hx : x ∈ ball 0 ε.val) (v : E) :
      Nonempty (Item4PhysicalContact K QS (O J) J B R rWide r 0 κ b C x v) := by
    obtain ⟨T, _⟩ := hContact x hx v (fun k => ‖(item4PhysicalHistory v k).2‖ + 1)
      (fun _ => by positivity) (fun _ => le_add_of_nonneg_right zero_le_one)
    exact ⟨T⟩
  let bound := max (N J) ‖B 0‖
  have hBound (x : E) (hx : x ∈ ball 0 ε.val) : ‖B x‖ ≤ bound ∧ ‖R x‖ ≤ bound := by
    refine ⟨?_, (hVal x hx).2.2.2.trans (le_max_left _ _)⟩
    by_cases hZero : J = 0
    · subst J
      have hB₀ : B x = B 0 := Subtype.ext ((hVal x hx).1.trans
        ((chartTwoStartUnit_step_zero_constant D V x 0).trans (hVal 0 (mem_ball_self ε.property.1)).1.symm))
      rw [hB₀]
      exact le_max_right _ _
    · exact ((hVal x hx).2.2.1 (Nat.pos_of_ne_zero hZero)).trans (le_max_left _ _)
  have hDeriv := K.item4Physical_pullback_of_rebasedContact QS (O J) J B R (fun _ => 0)
    (fun _ => 0) hκO hbO hBound
    (fun _ _ => ⟨differentiableAt_const _, differentiableAt_const _, by norm_num⟩) hDir
  refine ⟨B, R, ?_⟩
  intro x hx h
  obtain ⟨_, hB, hR, _⟩ := hDeriv x hx
  refine ⟨(hVal x hx).1, (hVal x hx).2.1, hB, hR, ?_⟩
  intro v η hη hηv p
  obtain ⟨T, hTP, hTV, hT₀, hTD⟩ := hContact x hx v η hη hηv
  obtain ⟨hSum, hTrim, hMarks, hMass⟩ := T.pencil.hasSum_physical_of_tangentContact
    T.lift T.normal T.differential T.birth T.base_mem hB hR
    T.action_base T.remainder_base T.action_contact T.remainder_contact
  refine ⟨T.base, T.lift, hTV, hT₀, T.base_mem, ?_⟩
  have hpT : p = T.pencil := hTP.symm
  rw [← hTD, hpT]
  exact ⟨hSum, hTrim, hMarks, hMass⟩

end TiltedIsing.Impl.Reference.GMT17Native
