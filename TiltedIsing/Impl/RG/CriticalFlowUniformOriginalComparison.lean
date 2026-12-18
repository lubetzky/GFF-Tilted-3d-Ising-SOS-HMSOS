-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
public import TiltedIsing.Impl.RG.CriticalFlowOriginalPrefix
public import TiltedIsing.Impl.RG.CriticalFlowOriginalReadout
public import TiltedIsing.Impl.RG.CriticalFlowOriginalReserve
public import TiltedIsing.Impl.RG.CriticalFlowOriginalTrim
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsAction
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
import TiltedIsing.Impl.RG.ReferencePlanarFlowNormalization
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaPrefix
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import all TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOutputConstruction
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Original action comparison with a chart-independent radius -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- On the same prescribed history, the actual trim and shell controls
pay the branch cap on each sampled input and finiteness of the untrimmed
sampled actions. The common smallness threshold precedes every depth
(§5.4.2 [`sec:critical-flow`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
private theorem packetFour_sampledNorms_of_uniformRadius
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (hTrimStep : ∀ j (K : JetKernel D.shell.p),
      (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (j+1)).normAt
        C.κ C.ρ (infraredScale D.shell (j+1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D.shell j))
    (r : ℝ) (hrC : r ≤ C.ε₀)
    (hSmall : ∀ e d : ℝ, 0 ≤ d → d ≤ e → e ≤ r → ∀ j : ℕ,
      (C.c₁/C.cΓ) * (C.CLoc*e + jetKernelTreePreabsorptionMajorant C e d j) ≤ 1) :
    ∀ (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
      (V : JetKernel D.shell.p) (e d : ℝ), 0 ≤ d → d ≤ e → e ≤ r →
      V.FiniteAt C.κ C.ρ (infraredScale D.shell 0) →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
        C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3*C.cS*d) →
      (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
      (∀ j, ‖H.normalization j - 1‖ ≤ e) →
      (∀ j, (H.localCoefficients j).magnitude ≤ e) →
      (∀ j, (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt
        C.κ C.ρ (infraredScale D.shell j)) ∧
      ∀ j, ∃ x : ℝ, 0 ≤ x ∧ (C.c₁/C.cΓ) * x ≤ 1 ∧
        (sourceRGSampledSourceFreeInput D g H V j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
          ENNReal.ofReal x := by
  intro g H V e d hd hde her hFin hInit hShell hNorm hLocal
  have he := her.trans hrC
  have he96 := he.trans (C.epsilon_le.trans (min_le_left _ _))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  letI sampler : JetSamplingKernel := jetF54SamplingKernel D
  let x (j : ℕ) := C.CLoc*e + jetKernelTreePreabsorptionMajorant C e d j
  have hFlow (J : ℕ) : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H J e d := by
    refine ⟨hde,he,?_,fun j _ => hNorm j,
      referencePlanar_markedTree_normalization_reserve C H J e he (fun j _ => hNorm j),
      ?_,fun j _ => hLocal j,fun j _ => hSmall e d hd hde her j⟩
    · intro j _
      exact (hShell j).1.2.some.oneStepEstimate C.ρ e (H.normalization j) hρ he96
    · intro j _ K
      simpa only [infraredScale_succ] using
        hTrimStep j K
  have hseed : (∑' _ : Unit, (V.trim D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (3*C.cS*d) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hInit
  have hx (j : ℕ) : 0 ≤ x j := add_nonneg
    (mul_nonneg (by unfold JetFlowConstants.CLoc; positivity) (hd.trans hde))
    (jetKernelTreePreabsorptionMajorant_nonneg C e d hd j)
  have hB (j : ℕ) : (sourceRGSampledSourceFreeInput D g H V j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (x j) := by
    obtain ⟨hSum,hMass⟩ := sampledInput_eq_and_bound_of_flow D g H V C j e d hd
      (hFlow j) hseed (fun k _ => (hShell k).1.2) j le_rfl
    rw [← hSum]
    exact (JetKernel.tsum_normAt_le _ _ _ _).trans hMass
  refine ⟨?_, fun j => ⟨x j,hx j,hSmall e d hd hde her j,hB j⟩⟩
  intro j
  cases j with
  | zero => exact hFin
  | succ j =>
    rw [coefficientRgSampledIntegratedKernel_succ]
    exact (physicalT2_normalizedStep_norm_le D g j _ _ hρ (hShell j) ((hNorm j).trans he96)
      ((hFlow j).reserve j le_rfl) (hx j) (hSmall e d hd hde her j) (hB j)).trans_lt
      ENNReal.ofReal_lt_top

/-- At each successor, the incoming local prefix identifies the actual
pairing and outgoing divisor. The original trim bound pays its input
norm before the action comparison continues the prefix. The stronger
initial weight pays the first positive-shell trim (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
private theorem packetFour_originalNorms_of_chartTrim
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (hV : V.PhysicalReal) (H : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H)
    (hStep : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (physicalNativeShellChart A) V) H)
    (C : JetFlowConstants) (e i a₀ : ℝ) (he : 0 ≤ e) (hi : 0 ≤ i) (ha₀ : 0 ≤ a₀) :
    let D := physicalNativeShellChart A
    let D' := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
    let g := criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    let θ := Real.sqrt 2 * C.κ
    let s := infraredScale D.shell
    let x := C.CLoc*e+i
    let lam := C.c₁/C.cΓ
    let T := (2 : ℝ)^(-(15/16 : ℝ)) + 4*C.cR*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2
    let N := PhysicalT2BulkHistory.normalized A V
    let G := PhysicalT2BulkHistory.shells A V
    let L := PhysicalT2BulkHistory.prescription A V
    (∀ j (K : JetKernel D.shell.p),
      (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (j+1)).normAt
        C.κ C.ρ (s (j+1)) ≤ ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (s j)) →
    e ≤ 1/96 →
    lam*a₀ ≤ 1 → lam*x ≤ 1 →
    C.cR*((6+4*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2)*a₀) ≤ i →
    T*i+2*C.cR*lam*x^2 ≤ i →
    V.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal a₀ →
    L.localCoefficients 0 = P.localCoefficients 0 →
    (∀ k, criticalComplexScalarHistory D (fun n => (H.lambda n : ℂ)) k = (R.z k : ℂ)) →
    (∀ k, ‖ζ k - 1‖ ≤ e) → (∀ k, (P.localCoefficients k).magnitude ≤ e) →
    (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (g k)) →
    SourceRGShellBounds D 0 θ C.c₁ C.cΓ (g 0) →
    (∀ k, (coefficientRgSampledIntegratedKernel D g P V k).FiniteAt C.κ C.ρ (s k)) →
    (∀ k, ∃ b : ℝ, 0 ≤ b ∧ lam*b ≤ 1 ∧
      (sourceRGSampledSourceFreeInput D g P V k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal b) →
    (∀ k, L.localCoefficients k = P.localCoefficients k) ∧
    (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (G k)) ∧
    (∀ k, (N k).FiniteAt C.κ C.ρ (s k) ∧
      (coefficientRgSampledIntegratedKernel D G L V k).FiniteAt C.κ C.ρ (s k)) ∧
    ∀ k, ∃ b : ℝ, 0 ≤ b ∧ lam*b ≤ 1 ∧
      (PhysicalT2BulkHistory.input A V k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal b ∧
      (sourceRGSampledSourceFreeInput D G L V k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal b := by
  intro D D' R ζ P g θ s x lam T N G L hTrimStep he96 haSmall hxSmall hSeed hRec hVsmall hL₀ hzReal
    hZ hL hShell hShell₀ hSFinite hSInput
  letI sampler : JetSamplingKernel := jetF54SamplingKernel D
  let I k := PhysicalT2BulkHistory.input A V k
  let U k := coefficientRgSampledIntegratedKernel D G L V k
  let U' k := coefficientRgSampledIntegratedKernel D g P V k
  let S k := sourceRGSampledSourceFreeInput D G L V k
  let S' k := sourceRGSampledSourceFreeInput D g P V k
  let Q k := (N k).trim D.shell k
  let InputBound k := ∃ b : ℝ, 0 ≤ b ∧ lam*b ≤ 1 ∧
    (I k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal b ∧
    (S k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal b
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hLam := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos,C.mom₁_pos,C.mom₂_pos]
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hx : 0 ≤ x := add_nonneg (mul_nonneg hCLoc he) hi
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hκθ : C.κ ≤ θ := le_mul_of_one_le_left C.κ_pos.le (Real.one_le_sqrt.mpr (by norm_num))
  have hζ96 (k : ℕ) := (hZ k).trans he96
  have hGram (η : ℂ) (hη : ‖η-1‖ ≤ 1/96) :
      (2 * ‖η‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt C.cΓ/C.ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve η hη,C.gram_reserve]
  have hReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt C.cΓ/C.ρ) ≤ 1 := by
    simpa only [norm_one,mul_one] using hGram 1 (by simp)
  have hN (k : ℕ) : N (k+1) = (sourceRGGaussianStep D G k (I k)).normalize (L.normalization k) :=
    congrArg (fun B : JetKernel D.shell.p => B.normalize (L.normalization k))
      (PhysicalT2BulkHistory.raw_eq A V k)
  have hInitial : I 0 = V := physicalT2_firstInput A V _
  have hV₀ : V.normAt C.κ C.ρ (s 0) ≤ ENNReal.ofReal a₀ :=
    (V.normAt_le_of_spatialWeight_le (hs 0).le hκθ).trans hVsmall
  have hGood (j : ℕ) :
      (∀ k ≤ j, L.localCoefficients k = P.localCoefficients k) ∧
      (∀ k ≤ j, (N k).FiniteAt C.κ C.ρ (s k) ∧ (U k).FiniteAt C.κ C.ρ (s k)) ∧
      (∀ k < j, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (G k) ∧ InputBound k) ∧
      (0 < j → (Q j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal i) := by
    induction j with
    | zero =>
      refine ⟨fun k hk => ?_,fun k hk => ?_,fun k hk => (Nat.not_lt_zero k hk).elim,
        fun hj => (Nat.lt_irrefl 0 hj).elim⟩
      · simpa only [Nat.le_zero.mp hk] using hL₀
      · have hk₀ := Nat.le_zero.mp hk
        subst k
        exact ⟨hV₀.trans_lt ENNReal.ofReal_lt_top,hSFinite 0⟩
    | succ j ih =>
      obtain ⟨hLoc,hFinite,hInputs,hTrim⟩ := ih
      have hSettings := physicalPacketFour_originalSettings_of_localPrefix A V H j hzReal hLoc
      have hGS (k : ℕ) (hk : k ≤ j) : G k = g k := (hSettings k hk).1
      have hDiv (k : ℕ) (hk : k ≤ j) : L.normalization k = P.normalization k := (hSettings k hk).2
      have hU (k : ℕ) (hk : k ≤ j+1) : U k = U' k := by
        cases k with
        | zero => rfl
        | succ k =>
          have hkj := Nat.le_of_succ_le_succ hk
          exact coefficientRgSampledIntegratedKernel_succ_congr_prefix D V k
            (fun u hu => hGS u (hu.trans hkj)) (fun u hu => hLoc u (hu.trans hkj))
            (fun u hu => hDiv u (hu.trans hkj))
      have hS : S j = S' j := by
        rw [show S j = _ from sourceRGSampledSourceFreeInput_eq_add_trim D G L V j,
          show S' j = _ from sourceRGSampledSourceFreeInput_eq_add_trim D g P V j]
        change (JetKernel.localize D.shell.p (s j) (L.localCoefficients j)).add ((U j).trim D.shell j) =
          (JetKernel.localize D.shell.p (s j) (P.localCoefficients j)).add ((U' j).trim D.shell j)
        rw [hU j (Nat.le_succ _),hLoc j le_rfl]
      have hShellJ : SourceRGShellBounds D j C.κ C.c₁ C.cΓ (G j) := by
        rw [hGS j le_rfl]
        exact hShell j
      have hLocal (k : ℕ) (hk : k ≤ j) : (L.localCoefficients k).magnitude ≤ e := by
        rw [hLoc k hk]
        exact hL k
      have hIpos (hj : 0 < j) : (I j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal x := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
        rw [show I (k+1) = _ from PhysicalT2BulkHistory.input_succ A V k,
          ENNReal.ofReal_add (mul_nonneg hCLoc he) hi]
        exact (JetKernel.add_normAt_le _ _ _ _ _ (hs (k+1)).le).trans
          (add_le_add ((JetKernel.localize_normAt_le _ _ _ _ (hs (k+1)) _).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal (k+1) le_rfl) hCLoc)))
            (hTrim hj))
      have hBound : InputBound j := by
        obtain ⟨b,hb,hbSmall,hbNorm⟩ := hSInput j
        have hb' : (S j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b := by
          rw [hS]
          exact hbNorm
        obtain ⟨a,ha,haSmall,haNorm⟩ : ∃ a : ℝ, 0 ≤ a ∧ lam*a ≤ 1 ∧
            (I j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal a := by
          by_cases h : j = 0
          · subst j
            exact ⟨a₀,ha₀,haSmall,hInitial.symm ▸ hV₀⟩
          · exact ⟨x,hx,hxSmall,hIpos (Nat.pos_of_ne_zero h)⟩
        exact ⟨max a b,ha.trans (le_max_left _ _),
          by rw [mul_max_of_nonneg _ _ hLam]; exact max_le haSmall hbSmall,
          haNorm.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
          hb'.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
      have hζeq : L.normalization j = ζ j := hDiv j le_rfl
      have hNext : (N (j+1)).FiniteAt C.κ C.ρ (s (j+1)) := by
        obtain ⟨b,hb,hbSmall,hbI,_⟩ := hBound
        rw [hN j,hζeq]
        exact (physicalT2_normalizedStep_norm_le D G j _ _ hρ hShellJ (hζ96 j)
          (hGram _ (hζ96 j)) hb hbSmall hbI).trans_lt ENNReal.ofReal_lt_top
      have hNext' : (U (j+1)).FiniteAt C.κ C.ρ (s (j+1)) := by
        rw [hU _ le_rfl]
        exact hSFinite _
      have hF (k : ℕ) (hk : k ≤ j+1) :
          (N k).FiniteAt C.κ C.ρ (s k) ∧ (U k).FiniteAt C.κ C.ρ (s k) := by
        rcases Nat.lt_or_eq_of_le hk with h | rfl
        · exact hFinite k (Nat.le_of_lt_succ h)
        · exact ⟨hNext,hNext'⟩
      have hIn (k : ℕ) (hk : k < j+1) : SourceRGShellBounds D k C.κ C.c₁ C.cΓ (G k) ∧ InputBound k := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
        · exact hInputs k h
        · exact ⟨hShellJ,hBound⟩
      have hAct := PhysicalT2BulkHistory.sampledAction_of_norms A V (j+1) C.κ_pos hρ hReserve
        (fun k hk => (hIn k hk).1) hF (fun k hk => (hIn k hk).2) (j+1) le_rfl
      have hAct' : Quotient.mk (sourceRGActionSetoid D (j+1)) (N (j+1)) =
          coefficientRgSampledIntegratedAction D g P V (j+1) := hAct.trans
        (congrArg (Quotient.mk (sourceRGActionSetoid D (j+1))) (hU (j+1) le_rfl))
      have hLoc' := physicalPacketFour_originalLocal_eq_of_matchedAction A V hV H hH hStep j hζeq hAct'
      refine ⟨fun k hk => ?_,hF,hIn,fun _ => ?_⟩
      · rcases Nat.lt_or_eq_of_le hk with h | rfl
        · exact hLoc k (Nat.le_of_lt_succ h)
        · exact hLoc'
      · have hTrimStepJ := hTrimStep j
        by_cases hj : j = 0
        · subst j
          have hShell₀' : SourceRGShellBounds D 0 θ C.c₁ C.cΓ (G 0) := by
            rw [hGS 0 le_rfl]
            exact hShell₀
          have hUntrim : (N 1).normAt θ C.ρ (s 1) ≤
              ENNReal.ofReal ((6+4*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2)*a₀) := by
            rw [hN 0,hζeq,hInitial]
            exact physicalT2_normalizedStep_norm_le D G 0 _ _ hρ hShell₀' (hζ96 0)
              (hGram _ (hζ96 0)) ha₀ haSmall hVsmall
          have hsHalf : s 0 / 2 = s 1 := (infraredScale_succ D.shell 0).symm
          have hPretrim : (N 1).pretrimNorm C.κ C.ρ (s 0) = (N 1).normAt θ C.ρ (s 1) :=
            (JetKernel.pretrimNorm_eq_normAt_sqrt_two (N 1) C.κ C.ρ (s 0)).trans
              (congrArg ((N 1).normAt θ C.ρ) hsHalf)
          have ht := (hTrimStepJ (N 1)).trans_eq
            (congrArg (fun u => ENNReal.ofReal C.cR * u) hPretrim)
          exact ht.trans ((mul_le_mul_right hUntrim _).trans
            (by rw [← ENNReal.ofReal_mul hR]; exact ENNReal.ofReal_le_ofReal hSeed))
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have hInput : I (k+1) = (JetKernel.localize D.shell.p (s (k+1))
              (L.localCoefficients (k+1))).add (Q (k+1)) := PhysicalT2BulkHistory.input_succ A V k
          have hNormalized := hN (k+1)
          rw [hζeq,hInput] at hNormalized
          have hNextTrim := physicalPacketFour_trimStep_of_shellControl D G (k+1) (Q (k+1))
            ((N (k+1)).trim_isIrrelevant D.shell (k+1)) _ (ζ (k+1))
            C.κ_pos hρ hR hi hx hShellJ he96 (hZ (k+1)) (hGram _ (hζ96 (k+1)))
            (fun U => by simpa only [s,infraredScale_succ] using hTrimStepJ U)
            (hTrim (Nat.succ_pos k)) (by rw [← hInput]; exact hIpos (Nat.succ_pos k)) hxSmall
          change (((sourceRGGaussianStep D G (k+1) ((JetKernel.localize D.shell.p (s (k+1))
              (L.localCoefficients (k+1))).add (Q (k+1)))).normalize (ζ (k+1))).trim D.shell (k+1+1)).normAt
            C.κ C.ρ (infraredScale D.shell (k+1)/2) ≤ _ at hNextTrim
          rw [← hNormalized,← infraredScale_succ] at hNextTrim
          exact hNextTrim.trans (ENNReal.ofReal_le_ofReal hRec)
  exact ⟨fun k => (hGood k).1 k le_rfl, fun k => ((hGood (k+1)).2.2.1 k (Nat.lt_succ_self k)).1,
    fun k => (hGood k).2.1 k le_rfl, fun k => ((hGood (k+1)).2.2.1 k (Nat.lt_succ_self k)).2⟩

/-- At the matched real critical history the initial ordinary and 
trim bounds, together with the shell controls, pay all hypotheses of
`PhysicalT2BulkHistory.sampledAction_of_norms`. The resulting action is
the one computed with the matched prescribed locals and ratios at every
depth. The common sampler chooses the comparison radius before the
chart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_uniformOriginalComparison_of_matchedBudgets
    (C : JetFlowConstants)
    (hC : @JetFlowCalculusBounds
      TiltedIsing.Impl.Transfer.lastMode_commonF54SamplingKernel C) :
    ∃ r > 0, ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (H : SourceCriticalHistory), V.PhysicalReal → SourceCriticalHistoryReal H →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (physicalNativeShellChart A) V) H →
    let D := physicalNativeShellChart A
    let D' := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
    let g := criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    let s := infraredScale D.shell
    let θ := Real.sqrt 2 * C.κ
    ∀ e d : ℝ, 0 ≤ d → d ≤ e → e ≤ r →
      V.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal e →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
        ENNReal.ofReal (3*C.cS*d) →
      V.localReadout (infraredScale D'.shell 0) =
        (sourceCriticalPrescribedHistory H ζ).localCoefficients 0 →
      (∀ k, criticalComplexScalarHistory D (fun n => (H.lambda n : ℂ)) k = (R.z k : ℂ)) →
      (∀ k, ‖ζ k - 1‖ ≤ e) → (∀ k, (P.localCoefficients k).magnitude ≤ e) →
      (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (g k)) →
      SourceRGShellBounds D 0 θ C.c₁ C.cΓ (g 0) →
      ∀ k, Quotient.mk (sourceRGActionSetoid D k) (PhysicalT2BulkHistory.normalized A V k) =
        coefficientRgSampledIntegratedAction D g P V k := by
  obtain ⟨r₁,hr₁,hRes⟩ := physicalPacketFour_originalReserve C
  obtain ⟨r₂,hr₂,hrC,hSmall⟩ := referencePlanar_preabsorption_smallness C
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro A V H hV hH hStep D D' R ζ P g s θ e d hd hde her hOrd hTrim hRead hzReal hZ hLocal hShell hShell₀
  have hTrimStep (j : ℕ) (K : JetKernel D.shell.p) :
      (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (j+1)).normAt
        C.κ C.ρ (s (j+1)) ≤ ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (s j) := by
    rw [← TiltedIsing.Impl.Transfer.lastMode_commonF54Trim_eq_on_chart]
    exact @JetFlowCalculusBounds.trim_bound
      TiltedIsing.Impl.Transfer.lastMode_commonF54SamplingKernel C hC D.shell j
      ((TiltedIsing.Impl.Transfer.lastMode_commonF54SamplingKernel_eq_on_chart D (j+1)).2.2.mpr
        (jetF54SamplingKernel_valid D (j+1))) D.shell.p K
  have he := hd.trans hde
  obtain ⟨i,hi,he96,haSmall,hxSmall,hSeed,hRec⟩ := hRes e e he le_rfl (her.trans (min_le_left _ _))
  have hθ : C.κ ≤ θ := le_mul_of_one_le_left C.κ_pos.le (Real.one_le_sqrt.mpr (by norm_num))
  have hs : 0 < s 0 := div_pos D.shell.dStar.property (by positivity)
  have hFin : V.FiniteAt C.κ C.ρ (s 0) :=
    ((V.normAt_le_of_spatialWeight_le hs.le hθ).trans hOrd).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hSF,hSI⟩ := packetFour_sampledNorms_of_uniformRadius D C hTrimStep r₂ hrC hSmall g P V e d hd hde (her.trans (min_le_right _ _))
    hFin hTrim hShell hZ hLocal
  have hRead' := coefficientRgSampled_localReadout_outer V (sourceCriticalPrescribedHistory H ζ) hRead
  obtain ⟨hLoc,hGS,hFinite,hInput⟩ := packetFour_originalNorms_of_chartTrim
    A V hV H hH hStep C e i e he hi he hTrimStep he96 haSmall hxSmall hSeed hRec hOrd hRead' hzReal
    hZ hLocal hShell hShell₀ hSF hSI
  have hThin : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt C.cΓ/C.ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve 1 (by simp)
    simp only [norm_one,mul_one] at h
    linarith [C.gram_reserve]
  intro k
  have hAction := PhysicalT2BulkHistory.sampledAction_of_norms A V k C.κ_pos
    (zero_lt_one.trans_le C.rho_ge_one) hThin (fun j _ => hGS j) (fun j _ => hFinite j)
    (fun j _ => hInput j) k le_rfl
  cases k with
  | zero => exact hAction
  | succ j =>
    have hSettings := physicalPacketFour_originalSettings_of_localPrefix A V H j hzReal (fun k _ => hLoc k)
    have eq := coefficientRgSampledIntegratedKernel_succ_congr_prefix D V j
      (fun k hk => (hSettings k hk).1) (fun k _ => hLoc k) (fun k hk => (hSettings k hk).2)
    exact hAction.trans (congrArg (Quotient.mk (sourceRGActionSetoid D (j+1))) eq)

end TiltedIsing.Impl.RG.Packet3
