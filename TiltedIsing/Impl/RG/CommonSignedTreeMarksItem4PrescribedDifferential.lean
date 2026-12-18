-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SignedReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksBetaReadoutDerivative
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Fréchet differentiability with the supplied reference ratio -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

variable {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}

local notation "Input" => Item4EndpointCoordinates D.p Qin J
local notation "X" => JetKernelTreeFullSpace D.p Qout

private theorem item4_zRef_differentiable (P : Item4Pencil D) :
    Differentiable ℂ (P.zRef (Qin := Qin) (J := J)) :=
  (differentiable_const (c := P.ratio)).fun_add
    ((differentiable_const (c := 1 + P.ratio)).fun_mul
      (differentiable_id (𝕜 := ℂ) (E := Input)).snd.snd.snd)

private theorem item4_lambda_differentiable (P : Item4Pencil D) :
    Differentiable ℂ (P.lambda (Qin := Qin) (J := J)) := by
  cases J with
  | zero =>
    change Differentiable ℂ (fun x : Item4EndpointCoordinates D.p Qin 0 =>
      (P.history 0).1.2.2 + (P.activity : ℂ) * x.2.2.1.1)
    exact (differentiable_const _).fun_add ((differentiable_const _).fun_mul
      (differentiable_id (𝕜 := ℂ) (E := Item4EndpointCoordinates D.p Qin 0)).snd.snd.fst.fst)
  | succ j =>
    exact (P.positiveHistory_differentiable (Q := Qin) (Nat.lt_succ_self j)).fst.snd.snd

/-- Transfer the signed action derivative through the quartic readout
and the supplied divisor. The subtractive quartic is the
independently prescribed incoming coordinate at the observed scale. -/
theorem Item4Pencil.hasDifferential_of_normalReserve_and_signed
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout J) {R r : ℝ} (hr : r ≤ R) (hr₁ : r ≤ 1)
    (hκ : 0 < Qout.κ) (hb : 1 ≤ Qout.ρ) (hs : Qout.s = infraredScale D.shell (J + 1))
    (hRef : 1 + P.ratio ≠ 0) (hN : P.NormalReserve L R r)
    (hM : ∀ x ∈ ball (0 : Input) r, ∀ v, HasSum (fun a => L.marked a x v) (fderiv ℂ L.action x v)) :
    P.HasDifferential L r := by
  intro x hx
  obtain ⟨hA₀, hT₀⟩ := hN.hasFDerivAt_ordinary hr hx
  have hA := hA₀.differentiableAt.hasFDerivAt
  have hT := hT₀.differentiableAt.hasFDerivAt
  obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Qout hκ hb
  let G : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let read : X →L[ℂ] ℂ := G.comp F
  have hRead (B : X) : read B = (B.val.localReadout Qout.s).quartic := by
    change G (F B) = _
    rw [hF]
    rfl
  obtain ⟨_, _, _, _, hData⟩ := hN
  have hQuartic : P.quartic =ᶠ[nhds x] read ∘ L.action :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 r, isOpen_ball.mem_nhds hx, fun y hy => by
      change P.quartic y = read (L.action y)
      rw [hRead, (hData y hy).1, hs]
      rfl⟩
  have hQ := (read.hasFDerivAt.comp x hA).congr_of_eventuallyEq hQuartic
  have hz : HasFDerivAt P.zRef (fderiv ℂ P.zRef x) x :=
    (item4_zRef_differentiable P x).hasFDerivAt
  have hLambda : HasFDerivAt P.lambda (fderiv ℂ P.lambda x) x :=
    (item4_lambda_differentiable P x).hasFDerivAt
  have hζ : 1 + P.zRef x ≠ 0 := by
    have hsmall : ‖x.2.2.2‖ < 1 :=
      ((norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))).trans_lt
        ((mem_ball_zero_iff.mp hx).trans_le hr₁)
    have hDiv : 1 + x.2.2.2 ≠ 0 := by
      intro hz
      have hv : x.2.2.2 = -1 := eq_neg_of_add_eq_zero_right hz
      rw [hv, norm_neg, norm_one] at hsmall
      exact (lt_irrefl _ hsmall)
    have he : 1 + P.zRef x = (1 + P.ratio) * (1 + x.2.2.2) := by
      unfold Item4Pencil.zRef
      ring
    rw [he]
    exact mul_ne_zero hRef hDiv
  have hβ := quarticIncrement_hasFDerivAt_of_readouts hQ.differentiableAt.hasFDerivAt hz hLambda hζ
  change HasFDerivAt P.beta _ x at hβ
  refine ⟨hA, hT, hQ.differentiableAt.hasFDerivAt, hβ.differentiableAt.hasFDerivAt, fun v => ?_⟩
  constructor
  · simpa only [hRead, hQ.fderiv, ContinuousLinearMap.comp_apply] using read.hasSum (hM x hx v)
  · rw [hβ.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]

/-- Deliverable 3 on the named reserve. The marked series determines the
Fréchet derivative of the action and its quartic readout throughout the
inner ball. The fixed remainder and the reference-normalized beta
are Fréchet differentiable there with the prescribed derivative.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem KernelChart.item4_prescribed_hasFDerivAt (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
      (mul_pos (by norm_num) R.κ_pos)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p) (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ R.ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 → 1 + zRef ≠ 0 →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      (∀ k ≤ J, 0 < η k) →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      (∀ k < J,
        let H : Hist (k + 1) := fun i => h i.val
        let s := infraredScale D.shell (k + 1)
        ‖(h (k + 1)).1‖ ≤ ε.val ∧ ‖(h (k + 1)).2‖ ≤ ε.val ∧
        match D.loc with
        | .taylor =>
          Nonempty (JetKernelTreeShellControl (D.oldUnitPair H) θ.val s c₁ cΓ) ∧
          Nonempty (JetKernelTreeShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ))
        | .sine =>
          Nonempty (SineBranchShellControl (D.oldUnitPair H) θ.val s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) →
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * R.bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le R.b_ge_one)),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨R.κ, R.b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le R.b_ge_one, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨hp ▸ W.toJetKernel, h, dg, η, ε.val, zRef⟩
      letI _normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
      P.HasDifferential L item4InnerRadius := by
  intro R θ ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell Qin Qout P L
  obtain ⟨_, _, _, hrr, hr₁, _, hNorm⟩ :=
    D.item4_normalReserve_at_constants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hN := hNorm ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell
  have hSum := D.item4_signedBirthSums_at_constants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell
  exact P.hasDifferential_of_normalReserve_and_signed L hrr.le (hrr.trans hr₁).le
    R.κ_pos R.b_ge_one rfl hRef hN (fun x hx v => (hSum x hx v).1)

end TiltedIsing.Impl.RG.Packet3
