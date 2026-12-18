-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveBirthEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4UniformFirstBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4UniformSuffix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SeedOperators
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedOperators

import TiltedIsing.Impl.RG.CommonSignedTreeMarksSharedShell
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # The normal marked reserve on the independent primitive pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_half_degree_mass :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2)) = 1 / 2 := by
  simp only [pow_add, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private noncomputable def item4_double_marked_shell {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s η c₁ cΓ : ℝ}
    (T : JetKernelTreeShellControl g κ s (η * c₁) (η * cΓ))
    (hη : 0 < η) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    JetKernelTreeShellControl g κ s (η * (2 * c₁)) (η * (2 * cΓ)) :=
  enlargePlainShellBudgets T
    (mul_le_mul_of_nonneg_left (by linarith only [h₁]) hη.le)
    (mul_le_mul_of_nonneg_left (by linarith only [hΓ]) hη.le)

/-- The quantitative ordinary prefix and the marked operators share a reserve in the
normalized activity coordinates. The outer ordinary recursion uses
twice the working degree weight, and the initial endpoint uses twice
the ordinary weight. The constants precede the pencil and its depth.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_quantitativeOperatorReserve_of_degreeCosts (D : KernelChart)
    (κ₀ c₁ cΓ M r : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1)
    (cost : (κ : {x : ℝ // 0 < x}) → κ.val ≤ κ₀ → ℝ × ℝ)
    (hCost : ∀ κ hk, 0 ≤ (cost κ hk).1 ∧ 0 ≤ (cost κ hk).2) :
    ∃ (κ : {x : ℝ // 0 < x}) (hk : κ.val ≤ κ₀) (b e₀ A : ℝ),
      1 ≤ b ∧ 0 < e₀ ∧ (1 + r) * e₀ ≤ 1 / 96 ∧ 0 < A ∧
      Real.sqrt (2 * cΓ) / (2 * b) ≤ 6 / 125 ∧
      Real.sqrt (2 * cΓ) / b ≤ 6 / 125 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * (2 * cΓ)) / b ≤ 4 / 5 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / b) ≤ 1 ∧
      (cost κ hk).1 * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / (2 * b)) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 ∧
      (cost κ hk).2 * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 ∧
      ∀ {J : ℕ} {Qin Qout : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
        0 ≤ δ → δ ≤ P.activity → 0 < P.activity → P.activity ≤ e₀ →
        κ.val * Real.sqrt (Real.sqrt 2) ≤ Qin.κ →
        2 * (2 * b) ≤ Qin.ρ → Qin.s = infraredScale D.shell 0 →
        wickJoinedNormAt P.V Qin.κ Qin.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
        Qout.κ = κ.val → Qout.ρ = b → Qout.s = infraredScale D.shell (J + 1) →
        (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 → (∀ k ≤ J, 0 < P.relativeActivity k) →
        (∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) →
        JetKernelTreeShellControl (P.basePair 0) Qin.κ (infraredScale D.shell 0) c₁ cΓ →
        JetKernelTreeShellControl (P.covarianceDirection 0) Qin.κ (infraredScale D.shell 0)
          (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
        (∀ k < J,
          let s := infraredScale D.shell (k + 1)
          let η := P.relativeActivity (k + 1)
          let G := P.basePair (k + 1)
          let dG := P.covarianceDirection (k + 1)
          ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
          match D.loc with
          | .taylor =>
            Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
          | .sine =>
            Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
            Nonempty (SineBranchShellControl dG κ.val s (η * c₁) (η * cΓ) M)) →
        let E := Item4EndpointCoordinates D.p Qin J
        let X := JetKernelTreeFullSpace D.p Qout
        let O (k : ℕ) (x : E) :=
          let a := x.pencil P.activity P.relativeActivity P.ratio
          let u := P.history + a.history
          let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
          D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k
        (∀ k ≤ J, ∃ v w : Item4RootIx k → ℝ,
          (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧
          (∑' i, w i) ≤ A * ((1 + r) * P.activity) ∧
          ∀ x ∈ ball (0 : E) r, ∀ i, let t := infraredScale D.shell (k + 1)
            ((O k x).term i).normAt κ.val (2 * b) t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (k + 1) ((O k x).term i)) κ.val (2 * b) t ≤ ENNReal.ofReal (w i)) ∧
        ∃ F T : Item4MarkedIx D J → E → E →L[ℂ] X,
          ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧
            ∀ x ∈ ball (0 : E) r, ∀ i,
              (∀ v, (F i x v).val = P.mark x v i ∧ (T i x v).val = D.rem (J + 1) (P.mark x v i)) ∧
              ‖F i x‖ + ‖T i x‖ ≤ w i := by
  obtain ⟨cap₀, hcap₀, hRoot⟩ := D.item4RootPrefixEnvelope_of_controlledBall
  obtain ⟨cap₁, hcap₁, hFirst⟩ := D.item4_uniformFirstBirthEnvelopes_of_endpointBudget
  obtain ⟨cap₂, hcap₂, hBirth⟩ := D.item4_positiveBirthEnvelopes_of_joinedPrefix
  obtain ⟨cap₃, hcap₃, hSuffix⟩ := D.item4_uniformSuffixEnvelope_of_joined
  let cap := min (min κ₀ cap₀) (min cap₁ (min cap₂ cap₃))
  let κ : {x : ℝ // 0 < x} := ⟨cap, lt_min (lt_min hκ₀ hcap₀) (lt_min hcap₁ (lt_min hcap₂ hcap₃))⟩
  have hcap : κ.val ≤ κ₀ ∧ κ.val ≤ cap₀ ∧ κ.val ≤ cap₁ ∧ κ.val ≤ cap₂ ∧ κ.val ≤ cap₃ := by
    dsimp only [κ, cap]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Cseed, C, hCseed, hC, hRoot⟩ := hRoot κ hcap.2.1
  obtain ⟨b, hb, hGramWide, hGram, hSelf, hBranch, hLin, hTag, hMark⟩ :=
    item4_choose_joint_degree_of_restrictedTrim C (cost κ hcap.1).1 (cost κ hcap.1).2 cΓ hC
      (hCost κ hcap.1).1 (hCost κ hcap.1).2 hcΓ
  let B := 2 * b
  let c := 2 * c₁
  let d := 2 * cΓ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hb₀ := zero_lt_one.trans_le hb
  have hbB : b < B := by dsimp only [B]; linarith
  have hB := hb.trans hbB.le
  have hBW : B < 2 * B := by linarith
  let q : ℝ := 24 / 25
  let G₀ := ∑' n : ℕ, q ^ (n + 2)
  have hG₀ : 0 < G₀ := by
    dsimp only [G₀]
    simp only [pow_add, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num [q]) (by norm_num [q])]
    norm_num [q]
  let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / B) ^ (n + 2)
  have hG : 0 ≤ G := tsum_nonneg (fun n => by positivity)
  let cCarry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hcCarry : 0 ≤ cCarry := Real.rpow_nonneg (by norm_num) _
  have hcCarry₁ : cCarry < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let B₀ := 4 * jetKernelOneStepSelfConstant * (Real.sqrt d / B) ^ 2
  let B₁ := 4 * jetKernelOneStepSelfConstant * (Real.sqrt d / B / q) ^ 2
  have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  obtain ⟨C₀, L, hC₀, hL, hRoot⟩ := hRoot B (2 * B) M c d hB (hB.trans hBW.le) hBW hM hc hd hGramWide
  obtain ⟨A, eRoot, hA, heRoot, hRootSmall⟩ :=
    item4_rootEnvelope_scalarReserve cCarry Cseed C L G₀ B₀ B₁ (c / d) (3 * C₀)
      hcCarry hcCarry₁ hCseed hC hL.le hG₀ (by dsimp only [B₀]; positivity)
      (by dsimp only [B₁]; positivity) (by positivity) (by positivity) hLin
  obtain ⟨L₀, L₁, hL₀, hL₁, hBirth⟩ := hBirth κ.val κ.property hcap.2.2.2.1 b M hb hM
  obtain ⟨L₃, hL₃, hSuffix⟩ := hSuffix κ.val κ.property hcap.2.2.2.2 b M hb hM
  let L₂ := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) *
    (M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)))
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  obtain ⟨eBirth, heBirth, hBirthSmall⟩ := item4_choose_joint_birth_activity A (c / d) G₀ G L₀ L₁ L₂ L₃
    hA (by positivity) hG₀.le hG hL₀.le hL₁.le hL₂ hL₃.le
  have hsqrt : Real.sqrt (2 * (95 / 96 : ℝ)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt (2 * (95 / 96 : ℝ)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) hsqrt
  obtain ⟨eFirst, heFirst, hFirst⟩ := hFirst κ hcap.2.2.1 b (2 * B) c d r hb
    (hbB.trans hBW) hc hd hr.le (by linarith) (by linarith)
  have hden : 0 < 1 + r := by linarith
  let e₀ := min eFirst (min eRoot (min eBirth (1 / 96))) / (1 + r)
  have he₀ : 0 < e₀ := div_pos (lt_min heFirst (lt_min heRoot (lt_min heBirth (by norm_num)))) hden
  have hCap : (1 + r) * e₀ ≤ min eFirst (min eRoot (min eBirth (1 / 96))) := by
    dsimp only [e₀]
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  refine ⟨κ, hcap.1, b, e₀, A, hb, he₀,
    hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
    hA, hGramWide, hGram, hSelf, hBranch, hTag, hMark, ?_⟩
  intro J Qin Qout P δ hδ hδε hP he hκin hbIn hsIn hV hκout hbout hsout h0 hRef hη hv S₀ T₀ hShell E X OPrefix
  let ε := (1 + r) * P.activity
  have hε : 0 < ε := mul_pos hden hP
  have hεcap : ε ≤ min eFirst (min eRoot (min eBirth (1 / 96))) := (mul_le_mul_of_nonneg_left he hden.le).trans hCap
  have hε₉₆ : ε ≤ 1 / 96 :=
    hεcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε₁ : ε ≤ 1 := hε₉₆.trans (by norm_num)
  have hPε : P.activity ≤ ε := by dsimp only [ε]; nlinarith only [mul_nonneg hr.le hP.le]
  have hFirstCap := hPε.trans (hεcap.trans (min_le_left _ _))
  let rt := Real.sqrt (Real.sqrt 2)
  have hrt : 1 ≤ rt := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
  have hκrt : κ.val ≤ κ.val * rt := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrt κ.property.le
  have hκin' : κ.val ≤ Qin.κ := hκrt.trans hκin
  have hPosHist (k : ℕ) (hk : k < J) :
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity :=
    ⟨(hShell k hk).1, (hShell k hk).2.1⟩
  have hRate : 0 ≤ κ.val * rt := mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  let S₀' : JetKernelTreeShellControl (P.basePair 0) (κ.val * rt) (infraredScale D.shell 0) c₁ cΓ :=
    S₀.lowerRate hRate hκin
  let T₀' : JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * rt) (infraredScale D.shell 0)
      (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) :=
    T₀.lowerRate hRate hκin
  obtain ⟨hG₀ball, hH, hGs⟩ := P.rootControls_of_scaledBall (Q := Qin) κ.val c₁ cΓ M r hM hr₁
    hP.le hε₉₆ hη h0 hRef hPosHist S₀' T₀' (fun k hk => (hShell k hk).2.2)
  let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
  let u (x : E) := P.history + (a x).history
  let V (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
  let O (j : ℕ) (x : E) := D.item4AddressedOut (V x) (u x) (g x) j
  let gOld (j : ℕ) (x : E) := (P.basePair j).perturb (P.covarianceDirection j) ((a x).1.covariance j)
  have hV' : wickJoinedNormAt P.V κ.val (2 * B) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ :=
    (item4_joined_mono_reserve _ hκin' (by positivity) hbIn
      (div_pos D.shell.dStar.property (by positivity)).le).trans hV
  let m₀ := 3 * ∑' n : ℕ, C₀ * (δ + P.activity * r) * (B / (2 * B)) ^ (n + 2)
  have hm₀ : 0 ≤ m₀ := by dsimp only [m₀]; positivity
  have hbq : B / (2 * B) = 1 / 2 := by field_simp [show 0 < B by positivity]
  have hδr : δ + P.activity * r ≤ ε := by dsimp only [ε]; linarith
  have hM₀ : m₀ ≤ (3 * C₀) * ε := by
    dsimp only [m₀]
    rw [hbq, tsum_mul_left, item4_half_degree_mass]
    nlinarith only [mul_le_mul_of_nonneg_left hδr hC₀.le, mul_nonneg hC₀.le hε.le]
  obtain ⟨hSmall₀, hSeedSmall, hSmallRoot, hRootStep⟩ :=
    hRootSmall ε m₀ hε.le (hεcap.trans ((min_le_right _ _).trans (min_le_left _ _))) hm₀ hM₀
  obtain ⟨hm, hEndSmall, hTaylorSmall, hSineSmall, hSuffixSmall⟩ :=
    hBirthSmall ε hε (hεcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  let m := A * ε
  have hWide (k : ℕ) (hk : k ≤ J) :
      ∃ v w : Item4RootIx k → ℝ, (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧ (∑' i, w i) ≤ m ∧
        ∀ x ∈ ball (0 : E) r, ∀ i, let t := infraredScale D.shell (k + 1)
          ((O k x).term i).normAt κ.val B t ≤ ENNReal.ofReal (v i) ∧
          wickJoinedNormAt (D.rem (k + 1) ((O k x).term i)) κ.val B t ≤ ENNReal.ofReal (w i) :=
    hRoot P δ r ε m hδ hr.le hP.le hε.le hε₁ hm.le hκin' hbIn hsIn hV' h0 hv
      hSmall₀ hSeedSmall hSmallRoot hRootStep hG₀ball hH hGs k hk
  have hSmallPrefix (k : ℕ) (hk : k < J) :=
    (show ∃ w : Item4RootIx k → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧ (∑' i, w i) ≤ m ∧
      ∀ y ∈ ball (0 : E) r, ∀ i, wickJoinedNormAt (D.rem (k + 1) ((O k y).term i))
        κ.val b (infraredScale D.shell (k + 1)) ≤ ENNReal.ofReal (w i) by
      obtain ⟨_, w, hn, _, hw, hM, hVal⟩ := hWide k hk.le
      refine ⟨w, hw, fun i => (hn i).2, hM, fun y hy i => ?_⟩
      exact (item4_joined_mono_reserve _ le_rfl hb₀.le hbB.le
        (div_pos D.shell.dStar.property (by positivity)).le).trans (hVal y hy i).2)
  have hSeed (k : Fin (J + 1)) (c' : Item4BirthChannel) :
      let I := Item4SeedIx D.loc k.val c'
      ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ e : E, ‖e‖ ≤ 1 → ∀ i,
          let Z := (P.seed x e k.val c').term i
          let t := infraredScale D.shell (k.val + 1)
          Z.normAt κ.val b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (k.val + 1) Z) κ.val b t ≤ ENNReal.ofReal (w i) := by
    have hk := k.isLt
    generalize k.val = j at hk ⊢
    cases j with
    | zero =>
      have η₀ := hη 0 (Nat.zero_le J)
      have T₀'' := item4_double_marked_shell T₀' η₀ hc₁ hcΓ
      exact hFirst P δ hδ hδε hFirstCap hκin' hbIn hsIn hV' h0 η₀ (hv 0 (Nat.zero_le J))
        T₀'' hG₀ball c'
    | succ j =>
      have hj : j < J := by omega
      have η := hη (j + 1) (by omega)
      obtain ⟨_, _, hPlain, _⟩ := hGs j hj
      obtain ⟨_, w₀, hn₀, _, hw₀, hM₀, hW₀⟩ := hWide j hj.le
      obtain ⟨v₁, w₁, hn₁, hv₁, hw₁, _, hW₁⟩ := hWide (j + 1) (by omega)
      have hDirect : Nonempty (JetKernelTreeShellControl (P.covarianceDirection (j + 1)) (κ.val * rt)
          (infraredScale D.shell (j + 1)) (P.relativeActivity (j + 1) * c₁)
          (P.relativeActivity (j + 1) * cΓ)) := by
        have h := (hShell j hj).2.2
        cases hl : D.loc
        · rw [hl] at h
          exact h.2
        · rw [hl] at h
          obtain ⟨T⟩ := h.2
          exact ⟨T.shell⟩
      obtain ⟨T⟩ := hDirect
      let T' := item4_double_marked_shell T η hc₁ hcΓ
      apply hBirth P j hj r hP.le (hv (j + 1) (by omega)) hc hd hε.le hε₁ hm η hGram hSelf hBranch
        hEndSmall hTaylorSmall _ (hH j hj) (fun y hy => ⟨(hPlain y hy).choose⟩) T'
        _ w₀ hw₀ (fun i => (hn₀ i).2) hM₀ (fun y hy i => (hW₀ y hy i).2) v₁ w₁ hv₁ hw₁ hn₁ hW₁ c'
      · simpa only [L₂, mul_assoc] using hSineSmall
      · intro hl
        have h := (hShell j hj).2.2
        rw [hl] at h
        obtain ⟨⟨S⟩, ⟨T⟩⟩ := h
        obtain ⟨R, hR, ⟨T, hT⟩, hVars⟩ :=
          P.item4_sineBirthControls_of_scaledBall (Q := Qin) j hj κ.val c₁ cΓ M r hM hr₁ η S T
        refine ⟨R, hR, hVars, ?_⟩
        have hc' : P.relativeActivity (j + 1) / 2 * c = P.relativeActivity (j + 1) * c₁ := by dsimp only [c]; ring
        have hd' : P.relativeActivity (j + 1) / 2 * d = P.relativeActivity (j + 1) * cΓ := by dsimp only [d]; ring
        rw [hc', hd']
        exact ⟨T, hT⟩
  have hFinalPrefix (x : E) (hx : x ∈ ball 0 r) (k : ℕ) (hk : k < J) :
      ‖(u x (k + 1)).2‖ ≤ 1 / 96 ∧
      Nonempty (JetKernelTreeShellControl (g x (k + 1)) κ.val (infraredScale D.shell (k + 1)) (2 * c) (2 * d)) ∧
      (∑' i, wickJoinedNormAt (D.rem (k + 1) ((O k x).term i)) κ.val b
        (infraredScale D.shell (k + 1))) < ⊤ := by
    obtain ⟨R, hR, hG, hLine⟩ := hGs k hk
    obtain ⟨S, _⟩ := hG x hx
    obtain ⟨w, hw, hw₀, _, hVal⟩ := hSmallPrefix k hk
    have hz := (hH k hk x hx).2.2
    have hζ : ‖(1 : ℂ) + (u x (k + 1)).2‖ ≤ 2 := by
      apply (norm_add_le _ _).trans
      rw [norm_one]
      linarith
    refine ⟨hz, ⟨rescalePairing_shellControl (S.lowerRate κ.property.le hκrt) _ 2 (by norm_num) hζ⟩, ?_⟩
    exact (ENNReal.tsum_le_tsum (hVal x hx)).trans_lt (by
      change (∑' i : Item4RootIx k, ENNReal.ofReal (w i)) < ⊤
      rw [← ENNReal.ofReal_tsum_of_nonneg hw₀ hw]
      exact ENNReal.ofReal_lt_top)
  have hFirstCtrl (x : E) (hx : x ∈ ball 0 r) :
      JetKernelTreeShellControl (g x 0) Qin.κ Qin.s (2 * c₁) (2 * cΓ) := by
    rw [hsIn]
    have hBall := P.scaledBall_of_admissible r hr₁ hP.le hε₉₆ hη h0 hRef hPosHist x hx
    exact S₀.perturb T₀ (hη 0 (Nat.zero_le J)) _ ((hBall.2.2.1 0 (Nat.zero_le J)).1)
  have hQin : 1 ≤ Qin.ρ := by linarith only [hbIn, hb]
  refine ⟨hWide, ?_⟩
  apply P.markedEnvelope_of_canonicalSuffixEnvelopes (Qin := Qin) (Qout := Qout) r
    (hκout.symm ▸ κ.property) hsout hv (2 * c) (2 * d)
  · simpa only [hκout, hbout] using hFinalPrefix
  · intro x hx
    exact P.item4_seed_exists_linear_of_prefix x (κ.property.trans_le hκin') hQin hsIn
      κ.val b (2 * c) (2 * d) _ _ κ.property.le hb₀ hP.le h0 δ hδ hV
      (hFirstCtrl x hx) (fun k hk => hFinalPrefix x hx k hk)
  · simp only [hκout, hbout]
    intro k c' n hn
    obtain ⟨v, w, hv₀, hw₀, hn₀, hVal⟩ := hSeed k c'
    exact hSuffix P k.val r (fun x e => (P.seed x e k.val c').term) hv hc hd hε.le hε₁ hm hGram
      hSuffixSmall hH hGs hSmallPrefix v w hv₀ hw₀ hn₀ hVal n hn

/-- The primitive marked operators share a summable envelope in the
normalized activity coordinates. The outer ordinary recursion uses
twice the working degree weight, and the initial endpoint uses twice
the ordinary weight. The constants precede the pencil and its depth.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_markedOperatorReserve_of_endpointBudget (D : KernelChart)
    (κ₀ c₁ cΓ M r : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ (κ : {x : ℝ // 0 < x}) (b e₀ : ℝ),
      κ.val ≤ κ₀ ∧ 1 ≤ b ∧ 0 < e₀ ∧ (1 + r) * e₀ ≤ 1 / 96 ∧
      ∀ {J : ℕ} {Qin Qout : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
        0 ≤ δ → δ ≤ P.activity → 0 < P.activity → P.activity ≤ e₀ →
        κ.val * Real.sqrt (Real.sqrt 2) ≤ Qin.κ →
        2 * (2 * b) ≤ Qin.ρ → Qin.s = infraredScale D.shell 0 →
        wickJoinedNormAt P.V Qin.κ Qin.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
        Qout.κ = κ.val → Qout.ρ = b → Qout.s = infraredScale D.shell (J + 1) →
        (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 → (∀ k ≤ J, 0 < P.relativeActivity k) →
        (∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) →
        JetKernelTreeShellControl (P.basePair 0) Qin.κ (infraredScale D.shell 0) c₁ cΓ →
        JetKernelTreeShellControl (P.covarianceDirection 0) Qin.κ (infraredScale D.shell 0)
          (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
        (∀ k < J,
          let s := infraredScale D.shell (k + 1)
          let η := P.relativeActivity (k + 1)
          let G := P.basePair (k + 1)
          let dG := P.covarianceDirection (k + 1)
          ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
          match D.loc with
          | .taylor =>
            Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
          | .sine =>
            Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
            Nonempty (SineBranchShellControl dG κ.val s (η * c₁) (η * cΓ) M)) →
        let E := Item4EndpointCoordinates D.p Qin J
        let X := JetKernelTreeFullSpace D.p Qout
        let O (k : ℕ) (x : E) :=
          let a := x.pencil P.activity P.relativeActivity P.ratio
          let u := P.history + a.history
          let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
          D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k
        (∀ k ≤ J, ∃ v w : Item4RootIx k → ℝ,
          (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧
          ∀ x ∈ ball (0 : E) r, ∀ i, let t := infraredScale D.shell (k + 1)
            ((O k x).term i).normAt κ.val (2 * b) t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (k + 1) ((O k x).term i)) κ.val (2 * b) t ≤ ENNReal.ofReal (w i)) ∧
        ∃ F T : Item4MarkedIx D J → E → E →L[ℂ] X,
          ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧
            ∀ x ∈ ball (0 : E) r, ∀ i,
              (∀ v, (F i x v).val = P.mark x v i ∧ (T i x v).val = D.rem (J + 1) (P.mark x v i)) ∧
              ‖F i x‖ + ‖T i x‖ ≤ w i := by
  obtain ⟨κ, hk, b, e₀, _, hb, he₀, hAct, _, _, _, _, _, _, _, h⟩ :=
    D.item4_quantitativeOperatorReserve_of_degreeCosts κ₀ c₁ cΓ M r hκ₀ hc₁ hcΓ hM hr hr₁
      (fun _ _ => (0, 0)) (fun _ _ => ⟨le_rfl, le_rfl⟩)
  refine ⟨κ, b, e₀, hk, hb, he₀, hAct, ?_⟩
  intro J Qin Qout P δ hδ hδε hP he hkQ hBQ hs hV hko hbo hso hz hRef hη hv S T hShell
  obtain ⟨hWide, hMark⟩ :=
    h P δ hδ hδε hP he hkQ hBQ hs hV hko hbo hso hz hRef hη hv S T hShell
  refine ⟨fun k hk => ?_, hMark⟩
  obtain ⟨v, w, hn, hv', hw, _, hTerm⟩ := hWide k hk
  exact ⟨v, w, hn, hv', hw, hTerm⟩

end TiltedIsing.Impl.RG.Packet3
