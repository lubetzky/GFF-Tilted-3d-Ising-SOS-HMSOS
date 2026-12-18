-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TrimDifferential

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve
import Mathlib.Tactic

/-! # The two signed birth sums at shell zero on the chosen reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_first_joined_cast {p q : Fin 2 → ℝ × ℝ} (h : p = q)
    (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (h ▸ K) κ b s = wickJoinedNormAt K κ b s := by
  cases h
  rfl

/-- The birth induction starts at shell zero on the named reserve.
The same canonical action and trim contain the signed sums of the actual
initial endpoint, tree-line and cofactor occurrences. The outgoing ratio
and incoming quartic enter the beta readout only at this shell.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_firstBirthHasSum_at_constants (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
        (mul_pos (by norm_num) R.κ_pos)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p) (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ R.ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 → 1 + zRef ≠ 0 →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      0 < η 0 →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * R.bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le R.b_ge_one)),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨R.κ, R.b, infraredScale D.shell 1,
        zero_lt_one.trans_le R.b_ge_one, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨hp ▸ W.toJetKernel, h, dg, η, ε.val, zRef⟩
      letI _normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := 0)
      P.NormalReserve L item4OuterRadius item4InnerRadius ∧
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin 0) item4InnerRadius,
        ∀ v : Item4EndpointCoordinates D.p Qin 0,
          HasSum (fun i => L.marked i x v) (fderiv ℂ L.action x v) ∧
          HasSum (fun i => L.trimMarked i x v) (fderiv ℂ L.remainder x v) := by
  intro R θ ε W hp δ h dg η zRef hε hδ hδε hzero hRef hW hη hS₀ hT₀ Qin Qout P L
  letI nInput' := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
  letI cInput' := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
  have hηprefix (k : ℕ) (hk : k ≤ 0) : 0 < P.relativeActivity k := by
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    exact he.symm ▸ hη
  have hN := D.item4_normalReserve_at_constants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  obtain ⟨_, _, _, hr, _, hCap, hRes⟩ := hN
  have hNormals : P.NormalReserve L item4OuterRadius item4InnerRadius :=
    hRes ε W hp δ h 0 dg η zRef hε hδ hδε hzero hRef hW
      hηprefix hS₀ hT₀ (fun k hk => (Nat.not_lt_zero k hk).elim)
  have hb : 1 ≤ Qin.ρ := by
    have hb' := R.b_ge_one
    change 1 ≤ 2 * R.bWide
    dsimp only [Item4ReserveConstants.bWide]
    linarith only [hb']
  have hBV : Qin.ρ ≤ ε.val⁻¹ :=
    (le_inv_comm₀ Qin.rho_pos ε.property.1).2 (hε.trans R.ε₀_le_inputDegree_inv)
  have hV' : wickJoinedNormAt P.V Qin.κ Qin.ρ Qin.s ≤ ENNReal.ofReal δ := by
    have hV := (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar θ Qin.ρ
      Qin.rho_pos.le hBV).trans hW
    change wickJoinedNormAt (hp ▸ W.toJetKernel) θ.val Qin.ρ (infraredScale D.shell 0) ≤ _
    rw [item4_first_joined_cast]
    simpa only [infraredScale, pow_zero, div_one] using hV
  have hV : P.V.FiniteAt Qin.κ Qin.ρ Qin.s :=
    (wickNormAt_le_joinedNormAt _ _ _ _ θ.property.le Qin.scale_pos.le).trans_lt
      (hV'.trans_lt ENNReal.ofReal_lt_top)
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hkOut : Qout.κ ≤ Real.sqrt 2 * Qin.κ := by
    have hq : R.κ ≤ Qin.κ := by
      change R.κ ≤ Real.sqrt 2 * (2 * R.κ)
      nlinarith only [R.κ_pos, mul_nonneg (sub_nonneg.mpr hs) R.κ_pos.le]
    exact hq.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs θ.property.le)
  have hbOut : Qout.ρ ≤ Qin.ρ := by
    change R.b ≤ 2 * R.bWide
    dsimp only [Item4ReserveConstants.bWide]
    linarith only [R.b_ge_one]
  refine ⟨hNormals, fun x hx v => ?_⟩
  obtain ⟨S₀⟩ := hS₀
  obtain ⟨T₀⟩ := hT₀
  have hw : (1 + item4InnerRadius) * P.activity ≤ 1 / 96 := by
    have hr' : 1 + item4InnerRadius ≤ 1 + item4OuterRadius := by linarith only [hr.le]
    have hε' : P.activity ≤ R.ε₀ := hε
    exact ((mul_le_mul_of_nonneg_right hr' ε.property.1.le).trans
      ((mul_le_mul_of_nonneg_left hε' (by norm_num [item4OuterRadius])).trans hCap)).trans (min_le_left _ _)
  have hBall := P.scaledBall_of_admissible item4InnerRadius (by norm_num [item4InnerRadius])
    ε.property.1.le hw hηprefix hzero hRef
    (fun k hk => (Nat.not_lt_zero k hk).elim) x hx
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let g := D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance 0
  let θ' := (v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0
  let dg' := rescalePairing (P.covarianceDirection 0) θ'
  let N := 1 + ‖θ'‖
  have hN : 0 < N := by dsimp only [N]; positivity
  have hd : 0 < N * η 0 := mul_pos hN hη
  have gCtrl : JetKernelTreeShellControl g Qin.κ Qin.s (2 * c₁) (2 * cΓ) :=
    S₀.perturb T₀ hη (a.1.covariance 0) (hBall.2.2.1 0 le_rfl).1
  have tCtrl : JetKernelTreeShellControl dg' Qin.κ Qin.s ((N * η 0) * (2 * c₁)) ((N * η 0) * (2 * cΓ)) := by
    have hθN : ‖θ'‖ ≤ N := by dsimp only [N]; linarith
    apply enlargePlainShellBudgets (rescalePairing_shellControl T₀ θ' N hN hθN)
    · nlinarith only [mul_nonneg hd.le hc₁.le]
    · nlinarith only [mul_nonneg hd.le hcΓ.le]
  have hAction := P.first_hasSum_markedAction_of_normalReserve hr.le hNormals hzero rfl θ.property hb
    hV rfl hkOut hbOut hη hd S₀ T₀ x v hx gCtrl tCtrl
  exact ⟨hAction, hNormals.hasSum_trimMarked_of_action hr.le A hS hSh
    R.κ_pos R.b_ge_one rfl hx v hAction⟩

end TiltedIsing.Impl.RG.Packet3
