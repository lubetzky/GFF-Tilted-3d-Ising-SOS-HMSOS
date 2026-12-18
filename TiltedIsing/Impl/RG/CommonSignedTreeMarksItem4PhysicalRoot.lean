-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PathReserve

/-! # The ordinary reserve on the endpoint chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Lower a sine shell's spatial weight while retaining its signed line
and common displacement bounds. -/
noncomputable def SineBranchShellControl.lowerRate {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ θ s c₁ cΓ M : ℝ}
    (S : SineBranchShellControl g θ s c₁ cΓ M) (hκ : 0 ≤ κ) (h : κ ≤ θ) :
    SineBranchShellControl g κ s c₁ cΓ M := by
  let t := Real.sqrt (Real.sqrt 2)
  have hrate : κ * t ≤ θ * t := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have hweight (x : Pt) :
      jetKernelOneStepLineWeight (κ * t) s x ≤ jetKernelOneStepLineWeight (θ * t) s x := by
    unfold jetKernelOneStepLineWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _))
  have hpoint (l m : JetLeg) (x : Pt) :=
    mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg (g.value (l, x) (m, 0)))
  have hline (l m : JetLeg) := (S.shell.line_summable l m).of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hpoint l m)
  let C : JetKernelTreeShellControl g (κ * t) s c₁ cΓ :=
    { S.shell with
      kappa_nonneg := mul_nonneg hκ (Real.sqrt_nonneg _)
      line_summable := hline
      line_bound := fun l m =>
        ((hline l m).tsum_le_tsum (hpoint l m) (S.shell.line_summable l m)).trans
          (S.shell.line_bound l m) }
  refine ⟨C, S.radius, S.radius_nonneg, S.radius_le, S.displacement, ?_⟩
  intro l m a b
  let Z (r : ℝ) (x : Pt) :=
    ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (r * t) s x
  have hle (x : Pt) : Z κ x ≤ Z θ x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hweight x
  have hS := S.lines l m a b
  have hsum : Summable (Z κ) :=
    hS.1.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle hS.1).trans hS.2⟩

private theorem item4_joinedNorm_cast {p p' : Fin 2 → ℝ × ℝ} (h : p = p')
    (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (h ▸ K) κ b s = wickJoinedNormAt K κ b s := by
  cases h
  rfl

/-- The ordinary half of item 4 in the endpoint norm, on the
same outer ball for the canonical differentiable lifts and their
summable value-and-trim envelope. The constants precede the endpoint
and depth. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_rootValueReserve (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1 / 192) :
    ∃ (κ κWide b bWide ε₀ rWide : ℝ) (hκ : 0 < κ) (hκWide : κ < κWide)
      (hb : 1 ≤ b) (hbWide : 2 * b ≤ bWide),
      κWide ≤ κ₀ ∧ 0 < ε₀ ∧ 0 < rWide ∧ rWide < 1 ∧
      (1 + rWide) * ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κWide, mul_pos (Real.sqrt_pos.2 (by norm_num)) (hκ.trans hκWide)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p)
      (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 →
      1 + zRef ≠ 0 →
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
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) ((mul_pos (by norm_num) (zero_lt_one.trans_le hb)).trans_le hbWide),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨V, h, dg, η, ε.val, zRef⟩
      letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      let E := Item4EndpointCoordinates D.p Qin J
      let X := JetKernelTreeFullSpace D.p Qout
      ∃ F T : Item4RootIx J → E → X,
        (∀ i, DifferentiableOn ℂ (F i) (ball 0 rWide) ∧ DifferentiableOn ℂ (T i) (ball 0 rWide)) ∧
        (∀ x ∈ ball 0 rWide, ∀ i, (F i x).val = (P.roots x).term i ∧
          (T i x).val = D.rem (J + 1) ((P.roots x).term i)) ∧
        ∃ w : Item4RootIx J → ℝ, Summable w ∧
          ∀ x ∈ ball 0 rWide, ∀ i, ‖F i x‖ + ‖T i x‖ ≤ w i := by
  obtain ⟨cap, hcap, hPath⟩ := D.item4CanonicalPaths_of_endpoint_and_scaledBall A hS hSh
  let rWide : ℝ := 1 / 2
  have hr : 0 < rWide := by norm_num [rWide]
  have hr₁ : rWide ≤ 1 := by norm_num [rWide]
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let capRoot := min (κ₀ / 2) (cap / (2 * Real.sqrt 2))
  have hcRoot : 0 < capRoot := lt_min (by positivity) (div_pos hcap (by positivity))
  obtain ⟨κ, B, e, hκcap, hB, he, _, hRoot⟩ :=
    D.item4_rootValueReserve_of_endpointBudget capRoot c₁ cΓ M rWide hcRoot hc₁ hcΓ hM hr hr₁
  let κWide := 2 * κ.val
  have hkW : κ.val < κWide := by dsimp [κWide]; linarith [κ.property]
  have hk₀ : κWide ≤ κ₀ := by
    have h := hκcap.trans (min_le_left (κ₀ / 2) _)
    dsimp [κWide]
    linarith
  let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * κWide, mul_pos htwo (κ.property.trans hkW)⟩
  have hθcap : θ.val ≤ cap := by
    have h := hκcap.trans (min_le_right (κ₀ / 2) (cap / (2 * Real.sqrt 2)))
    have heq := (le_div_iff₀ (mul_pos (by norm_num) htwo)).mp h
    dsimp [θ, κWide]
    linarith only [heq]
  have hfourth : Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr (by norm_num)))
  have hkθ : κ.val ≤ θ.val := by
    have h : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    dsimp [θ]
    exact (le_of_lt hkW).trans (by nlinarith only [h, κ.property])
  have hrate : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    dsimp [θ]
    exact (mul_le_mul_of_nonneg_left hfourth κ.property.le).trans
      (by rw [mul_comm κ.val]; gcongr)
  let b := B / 2
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbW : 2 * b ≤ B := by dsimp [b]; linarith
  have hBpos : 0 < 2 * B := by positivity
  let T := min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hT : 0 < T := lt_min (by norm_num)
    (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  let ε₀ := min e (min ((2 * B)⁻¹) (T / (1 + rWide)))
  have hden : 0 < 1 + rWide := by linarith
  have hε : 0 < ε₀ := lt_min he (lt_min (inv_pos.mpr hBpos) (div_pos hT hden))
  have hactCap : (1 + rWide) * ε₀ ≤ T := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ.val, κWide, b, B, ε₀, rWide, κ.property, hkW, hb, hbW, hk₀, hε, hr,
    by norm_num [rWide], hactCap, ?_⟩
  intro θ' ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hEndpoint hη h0 t0 hShell V Qin Qout P E X
  letI nInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
  letI cInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
  have hBε : 2 * B ≤ ε.val⁻¹ := by
    exact (le_inv_comm₀ hBpos ε.property.1).2
      (hε'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεe : ε.val ≤ e := hε'.trans (min_le_left _ _)
  have hPcap : (1 + rWide) * P.activity ≤ 1 / 96 :=
    ((mul_le_mul_of_nonneg_left hε' hden.le).trans hactCap).trans (min_le_left _ _)
  have hhist (k : ℕ) (hk : k < J) :
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity :=
    ⟨(hShell k hk).1, (hShell k hk).2.1⟩
  have hpath (k : ℕ) (hk : k ≤ J) :
      ∃ a c d : ℝ, 0 < d ∧
        Nonempty (JetKernelTreeShellControl (P.basePair k) θ.val (infraredScale D.shell k) a c) ∧
        Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) θ.val
          (infraredScale D.shell k) (d * a) (d * c)) := by
    refine ⟨c₁, cΓ, η k, hη k hk, ?_⟩
    cases k with
    | zero => exact ⟨h0, t0⟩
    | succ k =>
      have hh := (hShell k (Nat.lt_of_succ_le hk)).2.2
      cases hl : D.loc
      · rw [hl] at hh
        exact hh
      · rw [hl] at hh
        obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
        have hκS : θ.val ≤ θ.val * Real.sqrt (Real.sqrt 2) := by
          have h₁ : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
            Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ θ.property.le
        exact ⟨⟨S.shell.lowerRate θ.property.le hκS⟩, ⟨T.shell.lowerRate θ.property.le hκS⟩⟩
  have hdeg : b ≤ B := by linarith
  obtain ⟨F, G, hdiff, hval⟩ := hPath P θ (2 * B) hθcap (by linarith) J Qout rWide
    rfl hkθ (by linarith) hr hr₁ (hδ.trans hδε) hPcap hη hz hRef hhist hpath W hp ε δ rfl hBε hEndpoint
  refine ⟨F, G, hdiff, hval, ?_⟩
  have hs₀ : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hkRate : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  have hV : wickJoinedNormAt P.V κ.val (2 * B) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
    refine (item4_joined_mono_reserve P.V hkθ hBpos.le le_rfl hs₀).trans ?_
    have hW := (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar θ (2 * B)
      hBpos.le hBε).trans hEndpoint
    change wickJoinedNormAt (hp ▸ W.toJetKernel) θ.val (2 * B) (infraredScale D.shell 0) ≤ _
    rw [item4_joinedNorm_cast]
    simpa only [infraredScale, pow_zero, div_one] using hW
  have hv (k : ℕ) (_ : k ≤ J) : @JetSamplingKernel.Valid D.sampler D.shell (k + 1) := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A _
  obtain ⟨S₀⟩ := h0
  obtain ⟨T₀⟩ := t0
  refine hRoot (Qin := Qin) (Qout := Qout) P δ hδ hδε hεe hkθ le_rfl rfl hV rfl le_rfl hdeg hz hRef hη hv
    (S₀.lowerRate hkRate hrate) (T₀.lowerRate hkRate hrate) ?_ F G hval
  intro k hk
  refine ⟨(hhist k hk).1, (hhist k hk).2, ?_⟩
  have hh := (hShell k hk).2.2
  cases hl : D.loc
  · rw [hl] at hh
    obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
    exact ⟨⟨S.lowerRate hkRate hrate⟩, ⟨T.lowerRate hkRate hrate⟩⟩
  · rw [hl] at hh
    obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
    exact ⟨⟨S.lowerRate κ.property.le hkθ⟩, ⟨T.lowerRate κ.property.le hkθ⟩⟩

end TiltedIsing.Impl.RG.Packet3
