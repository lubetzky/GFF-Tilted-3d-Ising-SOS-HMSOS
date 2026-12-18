-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

/-! # Normal root envelopes along the canonical ordinary prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The entire canonical root prefix shares the same incoming and
outgoing weights. The explicit scalar budget tests use only the
endpoint activity, primitive line and Gram counts and the chosen
remainder cap. The successor keeps the same cap on its trimmed mass. -/
theorem KernelChart.item4RootPrefixEnvelope_of_controlledBall
    (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
    ∃ Cseed C : ℝ, 0 < Cseed ∧ 0 < C ∧
    ∀ (b B M c₁ cΓ : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) (hbB : b < B) (hM : 1 ≤ M)
      (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hτ : Real.sqrt cΓ / b ≤ 6 / 125),
    ∃ C₀ L : ℝ, 0 < C₀ ∧ 0 < L ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r ε m : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity → 0 ≤ ε → ε ≤ 1 → 0 ≤ m →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      (∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) →
      let E := Item4EndpointCoordinates D.p Q J
      let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
      let u (y : E) := P.history + (a y).history
      let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
      let gOld (j : ℕ) (y : E) := (P.basePair j).perturb (P.covarianceDirection j)
        ((a y).1.covariance j)
      let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
      let O (j : ℕ) (y : E) := D.item4AddressedOut (V y) (u y) (g y) j
      let m₀ := 3 * ∑' n : ℕ, C₀ * (δ + P.activity * r) * (b / B) ^ (n + 2)
      let τ := Real.sqrt cΓ / b / (24 / 25)
      let z := (∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (m + L * ε)
      (c₁ / cΓ) * m₀ ≤ 1 →
      Cseed * (2 * m₀ + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m₀ +
        2 * (c₁ / cΓ) * m₀ ^ 2) ≤ m →
      (c₁ / cΓ) * z ≤ 1 →
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) * m +
        C * (4 * jetKernelOneStepSelfConstant * τ ^ 2 * z + 2 * (c₁ / cΓ) * z ^ 2) ≤ m →
      (∀ y ∈ ball 0 r, Nonempty (JetKernelTreeShellControl (g y 0)
        (κ.val * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0) c₁ cΓ)) →
      (∀ k < J, ∀ y ∈ ball 0 r, ‖(u y (k + 1)).1‖ ≤ ε ∧
        ‖(u y (k + 1)).2‖ ≤ ε ∧ ‖(u y (k + 1)).2‖ ≤ 1 / 96) →
      (∀ k < J, ∃ radius : ℝ, 0 ≤ radius ∧
        (∀ y ∈ ball 0 r, ∃ S : JetKernelTreeShellControl (gOld (k + 1) y)
          (κ.val * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell (k + 1)) c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) ∧
        (D.loc = .sine → radius ≤ M * infraredScale D.shell (k + 1) ∧
          ∀ y ∈ ball 0 r, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let s := infraredScale D.shell (k + 1)
            let G (x : Pt) := ‖sineWickCovariance (gOld (k + 1) y).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ.val * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order))) →
      ∀ j ≤ J, ∃ v w : Item4RootIx j → ℝ,
        (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧ (∑' i, w i) ≤ m ∧
        ∀ y ∈ ball 0 r, ∀ i, let t := infraredScale D.shell (j + 1)
          ((O j y).term i).normAt κ.val b t ≤ ENNReal.ofReal (v i) ∧
          wickJoinedNormAt (D.rem (j + 1) ((O j y).term i)) κ.val b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap₁, hcap₁, hStep⟩ := D.item4_positiveShellEnvelope_of_joined
  obtain ⟨cap₀, hcap₀, hFirst⟩ := Item4Pencil.firstRootEnvelope_of_endpointBudget D
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, ?_⟩
  intro κ hκcap
  obtain ⟨C, hC, hStep⟩ := hStep κ.val κ.property (hκcap.trans (min_le_right _ _))
  obtain ⟨Cseed, hCseed, hFirst⟩ := hFirst κ (hκcap.trans (min_le_left _ _))
  refine ⟨Cseed, C, hCseed, hC, ?_⟩
  intro b B M c₁ cΓ hb hB hbB hM hc₁ hcΓ hτ
  have hζ : 1 / Real.sqrt (2 : ℝ) ≤ 18 / 25 := by
    have hh := (item4_positive_counting_degree_margin 1 (by norm_num) b cΓ hτ).1
    norm_num at hh ⊢
    exact hh
  have hSelf : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5 := by linarith
  have hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by linarith
  obtain ⟨L, hL, hStep⟩ := hStep b M hb hM
  obtain ⟨C₀, hC₀, hFirst⟩ := hFirst b B c₁ cΓ hb hB hbB hc₁.le hcΓ hSelf hBranch
  refine ⟨C₀, L, hC₀, hL, ?_⟩
  intro J Q P δ r ε m hδ hr hε hε₀ hε₁ hm hκQ hbQ hQ hP hz₀ hv E a u V gOld g O m₀ τ z
    hSmall₀ hSeed hSmall hBudget hG₀ hHist hGs j hj
  induction j with
  | zero =>
    obtain ⟨v, w, hw₀, hv, hw, hsum, hVal⟩ := hFirst (J := J) P δ r (hv 0 (Nat.zero_le J)) hδ hr hε
      hκQ hbQ hQ hP hz₀ hSmall₀ hG₀
    exact ⟨v, w, hw₀, hv, hw, hsum.trans hSeed, hVal⟩
  | succ k ih =>
    have hkj : k < J := Nat.lt_of_succ_le hj
    obtain ⟨_, w, hw₀, _, hw, hsum, hVal⟩ := ih hkj.le
    let H (y : E) : Hist (k + 1) := fun i => u y i.val
    let K (i : Item4RootIx k) (y : E) := D.rem (k + 1) ((O k y).term i)
    let tag (_ : Item4RootIx k) := false
    obtain ⟨radius, hrad, hS, hline⟩ := hGs k hkj
    obtain ⟨v, w', hv', hw', hw₀', hsum', hOutput⟩ := hStep (ball (0 : E) r)
      H K tag (gOld (k + 1)) (hv (k + 1) hj) hc₁ hcΓ hrad hε₀ hε₁ hm hτ
      (hHist k hkj) hS hline w hw (fun i => (hw₀ i).2) hsum
      (fun y hy i => ⟨D.rem_isIrrelevant _ _, (hVal y hy i).2⟩) hSmall
    refine ⟨v, w', hw₀', hv', hw', hsum'.trans hBudget, ?_⟩
    intro y hy i
    let R : KernelRoots D.p := ⟨Item4RootIx k, fun l => K l y, tag⟩
    let N := (D.rootInput (H y) (R.insert (D.oldLocal (H y)))).contract (g y (k + 1))
    have he : (O (k + 1) y).term i = N.term i :=
      D.item4AddressedOut_succ_term (V y) (u y) (g y) k tag i
    have hh : (N.term i).normAt κ.val b (infraredScale D.shell (k + 2)) ≤ ENNReal.ofReal (v i) ∧
        wickJoinedNormAt (D.rem (k + 2) (N.term i)) κ.val b (infraredScale D.shell (k + 2)) ≤
          ENNReal.ofReal (w' i) := hOutput y hy i
    change ((O (k + 1) y).term i).normAt κ.val b (infraredScale D.shell (k + 2)) ≤ ENNReal.ofReal (v i) ∧
      wickJoinedNormAt (D.rem (k + 2) ((O (k + 1) y).term i)) κ.val b (infraredScale D.shell (k + 2)) ≤
        ENNReal.ofReal (w' i)
    rw [he]
    exact hh

end TiltedIsing.Impl.RG.Packet3
