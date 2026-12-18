-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4JointReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ReserveAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryControls
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalLift

import Mathlib.Tactic

/-! # One choice of the geometric reserve for item 4 -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The geometric reserve is fixed before the depth and the endpoint.
The wide degree weight and rate are twice the corresponding output weights.
The radii are relative to the activity-scaled coordinates.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
structure Item4ReserveConstants where
  κ : ℝ
  b : ℝ
  ε₀ : ℝ
  κ_pos : 0 < κ
  b_ge_one : 1 ≤ b
  ε₀_le_inputDegree_inv : ε₀ ≤ (2 * (2 * b))⁻¹

/-- The ordinary spatial reserve before the extra input rate factor. -/
@[expose] def Item4ReserveConstants.κWide (R : Item4ReserveConstants) : ℝ := 2 * R.κ

/-- The ordinary degree weight before the extra input reserve. -/
@[expose] def Item4ReserveConstants.bWide (R : Item4ReserveConstants) : ℝ := 2 * R.b

/-- Use one radius for the ordinary paths and their value envelopes. -/
@[expose] noncomputable def item4OuterRadius : ℝ := 1 / 2

/-- Use the smaller radius for the marked and ordinary derivative envelopes. -/
@[expose] noncomputable def item4InnerRadius : ℝ := 1 / 4

/-- The common reserve hypotheses and the quantified prescribed pencils
at those weights and activity threshold. -/
@[expose] def KernelChart.Item4ReserveAt (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ : ℝ) (R : Item4ReserveConstants)
    (Result : ∀ {J : ℕ} {Qin Qout : JetKernelTreeNormParameters}, Item4Pencil D → ℝ → Prop) : Prop :=
  let κ := R.κ
  let κWide := R.κWide
  let b := R.b
  let bWide := R.bWide
  let ε₀ := R.ε₀
  let rWide := item4OuterRadius
  let r := item4InnerRadius
  let hκ := R.κ_pos
  let hκWide : κ < κWide := by dsimp only [κ, κWide, Item4ReserveConstants.κWide]; linarith [hκ]
  let hb := R.b_ge_one
  let hbWide : 2 * b ≤ bWide := le_rfl
  κWide ≤ κ₀ ∧ 0 < ε₀ ∧ 0 < r ∧ r < rWide ∧ rWide < 1 ∧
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
    Result (J := J) (Qin := Qin) (Qout := Qout) P δ

/-- The normal reserve for the canonical lift through every observation shell. -/
@[expose] def KernelChart.Item4NormalReserveAt (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ : ℝ) (R : Item4ReserveConstants) : Prop :=
  D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R fun {J Qin Qout} P _ =>
    P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J))
      item4OuterRadius item4InnerRadius

/-- Quantitative fixed-trim mass for every prefix of the moving pencil.
The degree weight is the wide ordinary weight used to pay at a birth. -/
@[expose] def Item4Pencil.WideTrimMass {D : KernelChart} {J : ℕ} {Qin : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (R : Item4ReserveConstants) (A : ℝ) : Prop :=
  ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4OuterRadius,
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    ∀ j ≤ J,
      (∑' i : Item4RootIx j, wickJoinedNormAt
        (D.rem (j + 1) ((D.item4AddressedOut V u g j).term i))
        R.κ R.bWide (infraredScale D.shell (j + 1))) ≤
        ENNReal.ofReal (A * ((1 + item4OuterRadius) * P.activity))

/-- Lowering the activity threshold preserves all the normal-reserve
clauses, with the same input and output norms and canonical lift. -/
theorem KernelChart.Item4NormalReserveAt.mono_activity
    {D : KernelChart} {c₁ cΓ M κ₀ ℓ : ℝ} {R : Item4ReserveConstants}
    (h : D.Item4NormalReserveAt c₁ cΓ M κ₀ ℓ R)
    {ε₀ : ℝ} (hε : 0 < ε₀) (hεR : ε₀ ≤ R.ε₀) :
    D.Item4NormalReserveAt c₁ cΓ M κ₀ ℓ
      { R with ε₀ := ε₀, ε₀_le_inputDegree_inv := hεR.trans R.ε₀_le_inputDegree_inv } := by
  obtain ⟨hκ₀, _, hr, hrr, hr₁, hCap, hL⟩ := h
  have hden : 0 ≤ 1 + item4OuterRadius := by norm_num [item4OuterRadius]
  refine ⟨hκ₀, hε, hr, hrr, hr₁, (mul_le_mul_of_nonneg_left hεR hden).trans hCap, ?_⟩
  intro θ ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell
  exact hL ε W hp δ h J dg η zRef (hε'.trans hεR) hδ hδε hz hRef hW hη h₀ t₀ hShell

private theorem item4_endpoint_joinedNorm_cast {p p' : Fin 2 → ℝ × ℝ} (h : p = p')
    (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (h ▸ K) κ b s = wickJoinedNormAt K κ b s := by
  cases h
  rfl

/-- The canonical ordinary and marked lifts, quantitative wide trim, and
two additional degree margins on one prescribed-history reserve. Both radii are fixed in activity-scaled coordinates before the
endpoint and the depth. The raw action and trim keep their signed
production sums. The input quartic and the outgoing reference divisor
are independent coordinates. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_commonReserve_of_degreeCosts (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1 / 192)
    (cost : {x : ℝ // 0 < x} → ℝ × ℝ)
    (hCost : ∀ κ, 0 ≤ (cost κ).1 ∧ 0 ≤ (cost κ).2) :
    ∃ (R : Item4ReserveConstants) (L : ℝ), 0 < L ∧
      Real.sqrt (2 * cΓ) / R.bWide ≤ 6 / 125 ∧
      Real.sqrt (2 * cΓ) / R.b ≤ 6 / 125 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * (2 * cΓ)) / R.b ≤ 4 / 5 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / R.b) ≤ 1 ∧
      (cost ⟨R.κ, R.κ_pos⟩).1 *
        (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / R.bWide) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 ∧
      (cost ⟨R.κ, R.κ_pos⟩).2 *
        (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / R.b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 ∧
      D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R (fun {J Qin Qout} P _ =>
        P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J))
          item4OuterRadius item4InnerRadius ∧
        P.WideTrimMass (Qin := Qin) (J := J) R L) := by
  obtain ⟨cap, hcap, hPath⟩ := D.item4CanonicalPaths_of_endpoint_and_scaledBall A hS hSh
  let rWide : ℝ := 1 / 2
  let r : ℝ := 1 / 4
  have hr : 0 < rWide := by norm_num [rWide]
  have hr₁ : rWide ≤ 1 := by norm_num [rWide]
  have hrR : r < rWide := by norm_num [r, rWide]
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let capRoot := min (κ₀ / 2) (cap / (2 * Real.sqrt 2))
  have hcRoot : 0 < capRoot := lt_min (by positivity) (div_pos hcap (by positivity))
  obtain ⟨κ, hκcap, b, e, L, hb, he, _, hL, hGramWide, hGram, hSelf, hBranch, hTag, hMark, hJoint⟩ :=
    D.item4_quantitativeOperatorReserve_of_degreeCosts capRoot c₁ cΓ M rWide
      hcRoot hc₁ hcΓ hM hr hr₁ (fun κ _ => cost κ) (fun κ _ => hCost κ)
  let B := 2 * b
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
  have hBpos : 0 < 2 * B := by positivity
  let Tcap := min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hT : 0 < Tcap := lt_min (by norm_num)
    (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  let ε₀ := min e (min ((2 * B)⁻¹) (Tcap / (1 + rWide)))
  have hden : 0 < 1 + rWide := by linarith
  have hε : 0 < ε₀ := lt_min he (lt_min (inv_pos.mpr hBpos) (div_pos hT hden))
  have hactCap : (1 + rWide) * ε₀ ≤ Tcap := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hεDegree : ε₀ ≤ (2 * B)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  let R : Item4ReserveConstants := ⟨κ.val, b, ε₀, κ.property, hb, hεDegree⟩
  refine ⟨R, L, hL, hGramWide, hGram, hSelf, hBranch, hTag, hMark, hk₀, hε,
    by norm_num [item4InnerRadius], hrR, by norm_num [item4OuterRadius], hactCap, ?_⟩
  intro θ' ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hEndpoint hη h0 t0 hShell V Qin Qout P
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
  obtain ⟨F, G, hdiff, hval⟩ := hPath P θ (2 * B) hθcap (by linarith) J Qout rWide
    rfl hkθ (by linarith) hr hr₁ (hδ.trans hδε) hPcap hη hz hRef hhist hpath W hp ε δ rfl hBε hEndpoint
  have hV : wickJoinedNormAt P.V θ.val (2 * B) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
    have hW := (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar θ (2 * B)
      hBpos.le hBε).trans hEndpoint
    change wickJoinedNormAt (hp ▸ W.toJetKernel) θ.val (2 * B) (infraredScale D.shell 0) ≤ _
    rw [item4_endpoint_joinedNorm_cast]
    simpa only [infraredScale, pow_zero, div_one] using hW
  have hv (k : ℕ) (_ : k ≤ J) : @JetSamplingKernel.Valid D.sampler D.shell (k + 1) := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A _
  obtain ⟨S₀⟩ := h0
  obtain ⟨T₀⟩ := t0
  have hkRate : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  have hSmallShell (k : ℕ) (hk : k < J) :
      let s := infraredScale D.shell (k + 1)
      let e := P.relativeActivity (k + 1)
      let G := P.basePair (k + 1)
      let dG := P.covarianceDirection (k + 1)
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (e * c₁) (e * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG κ.val s (e * c₁) (e * cΓ) M) := by
    refine ⟨(hhist k hk).1, (hhist k hk).2, ?_⟩
    have hh := (hShell k hk).2.2
    cases hl : D.loc
    · rw [hl] at hh
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
      exact ⟨⟨S.lowerRate hkRate hrate⟩, ⟨T.lowerRate hkRate hrate⟩⟩
    · rw [hl] at hh
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
      exact ⟨⟨S.lowerRate κ.property.le hkθ⟩, ⟨T.lowerRate κ.property.le hkθ⟩⟩
  obtain ⟨hWide, M₀, N₀, w, hw, hMark⟩ :=
    hJoint (Qin := Qin) (Qout := Qout) P δ hδ hδε ε.property.1 hεe hrate le_rfl rfl hV
      rfl rfl rfl hz hRef hη hv S₀ T₀ hSmallShell
  refine ⟨?_, ?_⟩
  swap
  · intro x hx a u g V j hj
    obtain ⟨_, w, hn, _, hw, hMass, hPoint⟩ := hWide j hj
    calc
      _ ≤ ∑' i : Item4RootIx j, ENNReal.ofReal (w i) :=
        ENNReal.tsum_le_tsum fun i => (hPoint x hx i).2
      _ = ENNReal.ofReal (∑' i, w i) := (ENNReal.ofReal_tsum_of_nonneg (fun i => (hn i).2) hw).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hMass
  let L₀ : Item4Lift D Qin Qout J := ⟨F, G, M₀, N₀⟩
  apply P.canonicalLift_normalReserve_of_normalReserve L₀ hrR.le
  have hbB : b ≤ B := by dsimp only [B]; linarith only [hb]
  have hs₀ : 0 ≤ infraredScale D.shell 0 := (div_pos D.shell.dStar.property (by positivity)).le
  have hVsmall : wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ :=
    (item4_joined_mono_reserve _ hkθ (zero_le_one.trans hb) (by dsimp only [B]; linarith only [hb]) hs₀).trans hV
  have hCtrl := P.ordinaryControls_of_scaledBall (Q := Qin) κ b c₁ cΓ M rWide δ hb hM hr₁
    hδ ε.property.1.le hPcap hkθ (by dsimp [Qin, B, Item4ReserveConstants.bWide]; linarith only [hb]) rfl hVsmall hz hRef hη
    (S₀.lowerRate hkRate hrate) (T₀.lowerRate hkRate hrate) hSmallShell
  apply P.normalReserve_of_wideOrdinary L₀ hrR κ.property hb hbB rfl hv hdiff hval
    (fun x hx => hCtrl x (ball_subset_ball hrR.le hx)) _ w hw
  · exact fun x hx => hMark x (ball_subset_ball hrR.le hx)
  · intro k hk
    obtain ⟨v, w, hn, hv, hw, _, hPoint⟩ := hWide k hk
    exact ⟨v, w, hn, hv, hw, hPoint⟩

/-- The canonical ordinary and marked lifts on one prescribed-history
reserve. Both radii are fixed in activity-scaled coordinates before the
endpoint and the depth. The raw action and trim keep their signed
production sums. The input quartic and the outgoing reference divisor
are independent coordinates. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_commonReserve_exists (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1 / 192) :
    ∃ R : Item4ReserveConstants, D.Item4NormalReserveAt c₁ cΓ M κ₀ ℓ R := by
  obtain ⟨R, _, _, _, _, _, _, _, _, hκ, hε, hr, hrr, hr₁, hCap, h⟩ :=
    D.item4_commonReserve_of_degreeCosts A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ _hℓ₁
      (fun _ => (0, 0)) (fun _ => ⟨le_rfl, le_rfl⟩)
  refine ⟨R, hκ, hε, hr, hrr, hr₁, hCap, ?_⟩
  intro θ ε W hp δ g J dg η zRef hsmall hδ hδε hz hRef hV hη h₀ t₀ hShell
  exact (h ε W hp δ g J dg η zRef hsmall hδ hδε hz hRef hV hη h₀ t₀ hShell).1

end TiltedIsing.Impl.RG.Packet3
