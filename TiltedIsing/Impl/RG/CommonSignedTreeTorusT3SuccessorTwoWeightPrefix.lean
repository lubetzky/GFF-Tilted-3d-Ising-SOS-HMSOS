-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorSecondPreparation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationGuards
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Ordinary incoming controls through depth two with separate compensation and cold caps -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The ordinary estimates required before adjoining the marked
sectors of an incoming budget. -/
@[expose] def OrdinaryIncomingAt (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (κ ρ c₁ cΓ η ε : ℝ) (j : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  let t := infraredScale D.shell j
  let g := PhysicalT2BulkHistory.shells A V
  let H := PhysicalT2BulkHistory.prescription A V
  (∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).2‖ ≤ η ∧
    ‖((PhysicalT2BulkHistory.state A V j).1 i).1.2.2‖ ≤ ε) ∧
  (PhysicalT2BulkHistory.normalized A V j).FiniteAt κ ρ t ∧
  (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ t ∧
  ∃ x > 0, 2*(c₁/cΓ)*x < 1 ∧
    (PhysicalT2BulkHistory.input A V j).normAt κ ρ t < ENNReal.ofReal x ∧
    (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ t ≤ ENNReal.ofReal x

private theorem nextReference_le_of_history (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (j : ℕ) {η r K q : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (hReference : ∀ (n : ℕ) (quartic ratio : Fin (n+1) → ℂ) (e : ℝ),
      0 ≤ e → e ≤ r → (∀ i, ‖quartic i‖ ≤ e) → (∀ i, ‖ratio i‖ ≤ η) →
      ‖physicalT2ReferenceScalar A n quartic ratio‖ ≤ K*e)
    (hRat : ∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).2‖ ≤ η)
    (hQ : ∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).1.2.2‖ ≤ q) :
    ‖PhysicalT2BulkHistory.divisor A V j-1‖ ≤ K*q := by
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  change ‖1+KernelChart.z (u (j+1)).1-1‖ ≤ _
  have hGen : KernelChart.z (u (j+1)).1 =
      physicalT2ReferenceScalar A j (quarticPrefix (u j).1) (ratioPrefix (u j).1) :=
    KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) (u j)
  rw [add_sub_cancel_left,hGen]
  exact hReference j _ _ q hq hqr hQ hRat

private theorem extendHistory_of_local (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (j : ℕ) {η q q' : ℝ}
    (hRat : ∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).2‖ ≤ η)
    (hQ : ∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).1.2.2‖ ≤ q)
    (hqq : q ≤ q') (hζ : ‖PhysicalT2BulkHistory.divisor A V j-1‖ ≤ η)
    (hLoc : ((PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1)).magnitude ≤ q') :
    (∀ i, ‖((PhysicalT2BulkHistory.state A V (j+1)).1 i).2‖ ≤ η) ∧
    (∀ i, ‖((PhysicalT2BulkHistory.state A V (j+1)).1 i).1.2.2‖ ≤ q') := by
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  have hCast (i : Fin (j+1)) : (u (j+1)).1 i.castSucc = (u j).1 i :=
    KernelChart.referenceAdvance_castSucc C _ (u j) i
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · change ‖1+KernelChart.z (u (j+1)).1-1‖ ≤ η at hζ
      rw [add_sub_cancel_left] at hζ
      exact hζ
    · rw [hCast]
      exact hRat a
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · let f := jetFlowLocalEncode ((PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1))
      exact (norm_snd_le f.2).trans ((norm_snd_le f).trans
        ((jetFlowLocalEncode_norm_le_magnitude _).trans hLoc))
    · rw [hCast]
      exact (hQ a).trans hqq

private theorem initialKernelBound_of_reserves {p : Fin 2 → ℝ × ℝ}
    {J B : JetKernel p} {κF κ ρ s b x : ℝ} (hF : 0 ≤ κF) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hJ : J.normAt (2*κF) (2*ρ) s ≤ ENNReal.ofReal b)
    (hB : B.normAt (2*κ) (2*ρ) s ≤ ENNReal.ofReal x) :
    TwoWeightKernelBound (J.add B) κF κ ρ s b x := by
  refine ⟨J,B,rfl,?_,?_⟩
  · exact ((J.normAt_le_of_spatialWeight_le hs.le (by linarith only [hF])).trans
      (physicalT2_normAt_degree_mono J _ hρ (by linarith only [hρ]) hs)).trans hJ
  · exact ((B.normAt_le_of_spatialWeight_le hs.le (by linarith only [hκ])).trans
      (physicalT2_normAt_degree_mono B _ hρ (by linarith only [hρ]) hs)).trans hB

/-- Both ordinary preparations and their history guards hold through
depth two. The cap on the fixed endpoint component is chosen before
the working exponent, while the cold endpoint cap is chosen after it. -/
theorem physicalT3_ordinaryThroughTwo_of_twoWeightEndpoint {c₁ cΓ K M η ε r : ℝ}
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hK : 0 < K) (hM : 0 ≤ M)
    (hη : 0 < η) (hη96 : η ≤ 1/96) (hε : 0 < ε) (hr : 0 < r)
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hGram : 4*(Real.sqrt cΓ/ρ) ≤ 1/4) :
    ∃ cap > (0 : ℝ), ∀ κF : ℝ, 0 < κF → κF ≤ cap →
    ∃ dF > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κF →
    ∃ dW > (0 : ℝ),
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (b x : ℝ),
      0 ≤ b → b ≤ dF → 0 ≤ x → x ≤ dW →
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let s := infraredScale D.shell
    let wF := Real.sqrt 2*(Real.sqrt 2*κF)
    let w := Real.sqrt 2*(Real.sqrt 2*κ)
    let u := PhysicalT2BulkHistory.state A V
    (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ M) →
    (∀ j < 2, (∀ i, ‖((u j).1 i).2‖ ≤ η) → SourceRGShellBounds D j wF c₁ cΓ (g j)) →
    (∀ (j : ℕ) (quartic ratio : Fin (j+1) → ℂ) (e : ℝ),
      0 ≤ e → e ≤ r → (∀ i, ‖quartic i‖ ≤ e) → (∀ i, ‖ratio i‖ ≤ η) →
      ‖physicalT2ReferenceScalar A j quartic ratio‖ ≤ K*e) →
    TwoWeightKernelBound V (2*wF) (2*w) (2*ρ) (s 0) b x →
    (∀ j < 2, ‖H.normalization j - 1‖ ≤ 1/96) ∧
    ∀ j ≤ 2, OrdinaryIncomingAt A V κ ρ c₁ cΓ η ε j := by
  obtain ⟨capI,hcapI,hInitial⟩ := physicalT3_initialSampledPreparation_split_of_twoWeights
  obtain ⟨capP,hcapP,hNext⟩ := physicalT3_nextPreparations_of_twoWeights (cΓ := cΓ) hM
  have hRoot : 0 < Real.sqrt 2 := by positivity
  have hRoot₁ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  let cap := min capI capP / (Real.sqrt 2 * Real.sqrt 2)
  refine ⟨cap,div_pos (lt_min hcapI hcapP) (mul_pos hRoot hRoot),?_⟩
  intro κF hκF hcap
  let θF := Real.sqrt 2*κF
  let wF := Real.sqrt 2*θF
  have hθF : 0 < θF := mul_pos hRoot hκF
  have hwF : 0 < wF := mul_pos hRoot hθF
  have hFθ : κF ≤ θF := le_mul_of_one_le_left hκF.le hRoot₁
  have hθwF : θF ≤ wF := le_mul_of_one_le_left hθF.le hRoot₁
  have hwCap : wF ≤ min capI capP := by
    have h := (le_div_iff₀ (mul_pos hRoot hRoot)).mp hcap
    dsimp [wF,θF]
    convert h using 1 <;> ring
  obtain ⟨IF,hIF,hInitial⟩ := hInitial wF hwF (hwCap.trans (min_le_left _ _)) ρ hρ
  obtain ⟨AF,BF,hAF,hBF,hStage₀⟩ :=
    hNext θF hθF (hθwF.trans (hwCap.trans (min_le_right _ _))) ρ hρ
  obtain ⟨CF,DF,hCF,hDF,hStage₁⟩ :=
    hNext κF hκF ((hFθ.trans hθwF).trans (hwCap.trans (min_le_right _ _))) ρ hρ
  let Q := 24*ρ⁻¹^4
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let reserve := min r (min ε (η/K))
  have hReserve : 0 < reserve := lt_min hr (lt_min hε (div_pos hη hK))
  let target := cΓ/(4*c₁)
  have hTarget : 0 < target := by dsimp [target]; positivity
  have hTargetSmall : 2*(c₁/cΓ)*target < 1 := by dsimp [target]; field_simp; nlinarith
  let m := min reserve (target/2)
  have hm : 0 < m := lt_min hReserve (by positivity)
  let RF := max 1 IF
  have hRF : 0 < RF := zero_lt_one.trans_le (le_max_left _ _)
  let qF := Q*RF
  let aF := AF*RF+BF*(K*qF)
  let tF := qF+aF
  let pF := CF*aF+DF*(K*tF)
  let LF := RF+tF+pF
  have hqF : 0 < qF := by dsimp [qF]; positivity
  have haF : 0 < aF := by dsimp [aF]; positivity
  have htF : 0 < tF := by dsimp [tF]; positivity
  have hpF : 0 < pF := by dsimp [pF]; positivity
  have hLF : 0 < LF := by dsimp [LF]; positivity
  refine ⟨m/(2*LF),by positivity,?_⟩
  intro κ hκ hle
  let θ := Real.sqrt 2*κ
  let w := Real.sqrt 2*θ
  have hθ : 0 < θ := mul_pos hRoot hκ
  have hw : 0 < w := mul_pos hRoot hθ
  have hκθ : κ ≤ θ := le_mul_of_one_le_left hκ.le hRoot₁
  have hθw : θ ≤ w := le_mul_of_one_le_left hθ.le hRoot₁
  have hθle : θ ≤ θF := mul_le_mul_of_nonneg_left hle hRoot.le
  have hwle : w ≤ wF := mul_le_mul_of_nonneg_left hθle hRoot.le
  obtain ⟨IW,hIW,hInitial⟩ := hInitial w hw hwle
  obtain ⟨AW,BW,hAW,hBW,hStage₀⟩ := hStage₀ θ hθ hθle
  obtain ⟨CW,DW,hCW,hDW,hStage₁⟩ := hStage₁ κ hκ hle
  let RW := max 1 IW
  have hRW : 0 < RW := zero_lt_one.trans_le (le_max_left _ _)
  let qW := Q*RW
  let aW := AW*RW+BW*(K*qW)
  let tW := qW+aW
  let pW := CW*aW+DW*(K*tW)
  let LW := RW+tW+pW
  have hqW : 0 < qW := by dsimp [qW]; positivity
  have haW : 0 < aW := by dsimp [aW]; positivity
  have htW : 0 < tW := by dsimp [tW]; positivity
  have hpW : 0 < pW := by dsimp [pW]; positivity
  have hLW : 0 < LW := by dsimp [LW]; positivity
  refine ⟨m/(2*LW),by positivity,?_⟩
  intro A V b x hb hbCap hx hxCap D g H s _ _ u hUnit hPair hRef hEnd
  have hCapSum : LF*b+LW*x ≤ m := by
    have hf := (le_div_iff₀ (show 0 < 2*LF by positivity)).mp hbCap
    have hw' := (le_div_iff₀ (show 0 < 2*LW by positivity)).mp hxCap
    nlinarith only [hf,hw']
  have pay {f v : ℝ} (hf : f ≤ LF) (hv : v ≤ LW) : f*b+v*x ≤ m :=
    (add_le_add (mul_le_mul_of_nonneg_right hf hb) (mul_le_mul_of_nonneg_right hv hx)).trans hCapSum
  have hMass₀ : RF*b+RW*x ≤ m := pay (by dsimp [LF]; linarith) (by dsimp [LW]; linarith)
  have hMass₁ : aF*b+aW*x ≤ m :=
    pay (by dsimp [LF,tF]; linarith) (by dsimp [LW,tW]; linarith)
  have hMass₂ : pF*b+pW*x ≤ m := pay (by dsimp [LF]; linarith) (by dsimp [LW]; linarith)
  have hQuart₀ : qF*b+qW*x ≤ m :=
    pay (by dsimp [LF,tF]; linarith) (by dsimp [LW,tW]; linarith)
  have hQuart₁ : tF*b+tW*x ≤ m := pay (by dsimp [LF]; linarith) (by dsimp [LW]; linarith)
  have hQuart₂ : (tF+pF)*b+(tW+pW)*x ≤ m :=
    pay (by dsimp [LF]; linarith) (by dsimp [LW]; linarith)
  have ht (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hOrdCap {a : ℝ} (ha : a ≤ m) : (c₁/cΓ)*a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (ha.trans (min_le_right reserve (target/2)))
      (div_nonneg hc₁.le hcΓ.le)
    nlinarith only [h,hTargetSmall]
  have hRadius : m ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hQuartic : m ≤ ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRatio (e : ℝ) (he : e ≤ m) : K*e ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp
      (he.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hReserve (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96) :
      (2*‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith only [hGram,jetSharp_normalization_reserve ζ hζ]
  have hOne : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    simpa using hReserve 1 (by simp)
  obtain ⟨J,B,hV,hJ,hB⟩ := hEnd
  have hV₀ : TwoWeightKernelBound V wF w ρ (s 0) b x :=
    hV ▸ initialKernelBound_of_reserves hwF.le hw.le hρ'.le (ht 0) hJ hB
  have hN₀ : TwoWeightKernelBound (PhysicalT2BulkHistory.input A V 0) wF w ρ (s 0)
      (RF*b) (RW*x) := by
    obtain ⟨J',B',he,hJ',hB'⟩ := hV₀
    rw [show PhysicalT2BulkHistory.input A V 0 = V from physicalT2_firstInput A V _]
    exact ⟨J',B',he,hJ'.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left hb (le_max_left _ _))),hB'.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left hx (le_max_left _ _)))⟩
  have hS₀ : TwoWeightKernelBound (sourceRGSampledSourceFreeInput D g H V 0) wF w ρ (s 0)
      (RF*b) (RW*x) := by
    have hLoc : H.localCoefficients 0 = (J.add B).localReadout (s 0) :=
      congrArg (fun L : JetKernel D.shell.p => L.localReadout (s 0)) hV
    obtain ⟨J',B',he,hJ',hB'⟩ := hInitial D g H J B b x hb hx hLoc hJ hB
    exact ⟨J',B',(congrArg (fun L : JetKernel D.shell.p =>
      sourceRGSampledSourceFreeInput D g H L 0) hV).trans he,
      hJ'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)),
      hB'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hx))⟩
  have hRat₀ (i : Fin 1) : ‖((u 0).1 i).2‖ ≤ η := by
    change ‖(0 : ℂ)‖ ≤ η
    simpa only [norm_zero] using hη.le
  have hQ₀ (i : Fin 1) : ‖((u 0).1 i).1.2.2‖ ≤ qF*b+qW*x := by
    have h := quartic_le_of_normAt V hw.le hρ' (ht 0) (add_nonneg hb hx)
      (hV₀.normAt_le hwle (ht 0).le hb hx)
    change ‖(V.localReadout (s 0)).quartic‖ ≤ _
    refine h.trans ?_
    have hf : b ≤ RF*b := le_mul_of_one_le_left hb (le_max_left _ _)
    have hw' : x ≤ RW*x := le_mul_of_one_le_left hx (le_max_left _ _)
    calc
      Q*(b+x) ≤ Q*(RF*b+RW*x) := mul_le_mul_of_nonneg_left (add_le_add hf hw') hQ.le
      _ = _ := by dsimp [qF,qW]; ring
  have hz₀ := nextReference_le_of_history A V 0 (q := qF*b+qW*x) (by positivity)
    (hQuart₀.trans hRadius) hRef hRat₀ hQ₀
  have hζ₀ := (hz₀.trans (hRatio _ hQuart₀)).trans hη96
  have hFirst := hStage₀ A V 0 (b := RF*b) (x := RW*x)
    (zF := K*qF*b) (zW := K*qW*x)
    (by positivity) (by positivity) (by positivity) (by positivity) (hOrdCap hMass₀)
    hUnit (Classical.choice (hPair 0 (by omega) hRat₀).1.2)
    hOne (hReserve _ hζ₀) hζ₀ (hz₀.trans_eq (by ring)) hN₀ hS₀
  have h₁F : AF*(RF*b)+BF*(K*qF*b) = aF*b := by dsimp [aF]; ring
  have h₁W : AW*(RW*x)+BW*(K*qW*x) = aW*x := by dsimp [aW]; ring
  rw [h₁F,h₁W] at hFirst
  obtain ⟨hInt₁,hInt₁',hN₁,hS₁,hLoc₁⟩ := hFirst
  obtain ⟨hRat₁,hQ₁⟩ := extendHistory_of_local A V 0 hRat₀ hQ₀
    (show qF*b+qW*x ≤ tF*b+tW*x by dsimp [tF,tW]; nlinarith only [mul_nonneg haF.le hb, mul_nonneg haW.le hx])
    (hz₀.trans (hRatio _ hQuart₀))
    (hLoc₁.trans (by dsimp [tF,tW]; nlinarith only [mul_nonneg hqF.le hb,mul_nonneg hqW.le hx]))
  have hz₁ := nextReference_le_of_history A V 1 (q := tF*b+tW*x) (by positivity)
    (hQuart₁.trans hRadius) hRef hRat₁ hQ₁
  have hζ₁ := (hz₁.trans (hRatio _ hQuart₁)).trans hη96
  obtain ⟨⟨_,⟨hPair₁⟩⟩,_⟩ := hPair 1 (by omega) hRat₁
  have hStagePair := hPair₁.shrinkSpatialExponent hθF.le hθwF
  have hSecond := hStage₁ A V 1 (b := aF*b) (x := aW*x)
    (zF := K*tF*b) (zW := K*tW*x)
    (by positivity) (by positivity) (by positivity) (by positivity) (hOrdCap hMass₁)
    hUnit hStagePair hOne (hReserve _ hζ₁) hζ₁ (hz₁.trans_eq (by ring)) hN₁ hS₁
  have h₂F : CF*(aF*b)+DF*(K*tF*b) = pF*b := by dsimp [pF]; ring
  have h₂W : CW*(aW*x)+DW*(K*tW*x) = pW*x := by dsimp [pW]; ring
  rw [h₂F,h₂W] at hSecond
  obtain ⟨hInt₂,hInt₂',hN₂,hS₂,hLoc₂⟩ := hSecond
  obtain ⟨hRat₂,hQ₂⟩ := extendHistory_of_local A V 1 hRat₁ hQ₁
    (show tF*b+tW*x ≤ (tF+pF)*b+(tW+pW)*x by
      nlinarith only [mul_nonneg hpF.le hb,mul_nonneg hpW.le hx])
    (hz₁.trans (hRatio _ hQuart₁))
    (hLoc₂.trans (by nlinarith only [mul_nonneg htF.le hb,mul_nonneg htW.le hx]))
  have hStrict {f v : ℝ} (h : f+v ≤ m) : ENNReal.ofReal (f+v) < ENNReal.ofReal target :=
    (ENNReal.ofReal_lt_ofReal_iff hTarget).mpr
      (h.trans_lt ((min_le_right _ _).trans_lt (by linarith only [hTarget])))
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let C := 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have finish (j : ℕ) {wF' w' f v wF'' w'' f' v' : ℝ}
      (hκ' : κ ≤ w') (hκ'' : κ ≤ w'') (hle' : w' ≤ wF') (hle'' : w'' ≤ wF'')
      (hf : 0 ≤ f) (hv : 0 ≤ v) (hf' : 0 ≤ f') (hv' : 0 ≤ v')
      (hMass : f'+v' ≤ m)
      (hHist : ∀ i, ‖((u j).1 i).2‖ ≤ η ∧ ‖((u j).1 i).1.2.2‖ ≤ ε)
      (hInt : TwoWeightKernelBound (PhysicalT2BulkHistory.normalized A V j) wF' w' ρ (s j) f v)
      (hInt' : TwoWeightKernelBound (coefficientRgSampledIntegratedKernel D g H V j)
        wF' w' ρ (s j) f v)
      (hN : TwoWeightKernelBound (PhysicalT2BulkHistory.input A V j) wF'' w'' ρ (s j) f' v')
      (hS : TwoWeightKernelBound (sourceRGSampledSourceFreeInput D g H V j) wF'' w'' ρ (s j) f' v') :
      OrdinaryIncomingAt A V κ ρ c₁ cΓ η ε j := by
    refine ⟨hHist, ?_, ?_, target,hTarget,hTargetSmall,?_,?_⟩
    · exact (((PhysicalT2BulkHistory.normalized A V j).normAt_le_of_spatialWeight_le (ht j).le hκ').trans
        (hInt.normAt_le hle' (ht j).le hf hv)).trans_lt ENNReal.ofReal_lt_top
    · exact (((coefficientRgSampledIntegratedKernel D g H V j).normAt_le_of_spatialWeight_le
        (ht j).le hκ').trans (hInt'.normAt_le hle' (ht j).le hf hv)).trans_lt ENNReal.ofReal_lt_top
    · exact (((PhysicalT2BulkHistory.input A V j).normAt_le_of_spatialWeight_le (ht j).le hκ'').trans
        (hN.normAt_le hle'' (ht j).le hf' hv')).trans_lt (hStrict hMass)
    · exact (((sourceRGSampledSourceFreeInput D g H V j).normAt_le_of_spatialWeight_le
        (ht j).le hκ'').trans (hS.normAt_le hle'' (ht j).le hf' hv')).trans (hStrict hMass).le
  constructor
  · intro j hj
    interval_cases j
    · exact hζ₀
    · exact hζ₁
  · intro j hj
    interval_cases j
    · exact finish 0 (hκθ.trans hθw) (hκθ.trans hθw) hwle hwle hb hx (by positivity)
        (by positivity) hMass₀ (fun i => ⟨hRat₀ i,(hQ₀ i).trans (hQuart₀.trans hQuartic)⟩)
        hV₀ hV₀ hN₀ hS₀
    · exact finish 1 (hκθ.trans hθw) hκθ hwle hθle (by positivity) (by positivity)
        (by positivity) (by positivity) hMass₁
        (fun i => ⟨hRat₁ i,(hQ₁ i).trans (hQuart₁.trans hQuartic)⟩)
        hInt₁ hInt₁' hN₁ hS₁
    · exact finish 2 hκθ le_rfl hθle hle (by positivity) (by positivity)
        (by positivity) (by positivity) hMass₂
        (fun i => ⟨hRat₂ i,(hQ₂ i).trans (hQuart₂.trans hQuartic)⟩)
        hInt₂ hInt₂' hN₂ hS₂

end TiltedIsing.Impl.RG.Packet3
