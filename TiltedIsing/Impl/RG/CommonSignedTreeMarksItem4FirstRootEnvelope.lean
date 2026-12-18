-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ContractEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass

/-! # One normal envelope at all shell-zero root addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Metric
open scoped ENNReal BigOperators

private theorem item4_normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The entire first-shell contraction has one summable pretrim envelope.
This includes the three carry addresses, every unary datum and every
branching datum with its ordered tuple. -/
theorem item4_firstContract_envelope_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} {I Y : Type} (U : Set Y)
    (K : I → Y → JetKernel p) (tag : I → Bool) (g : Y → JetKernelOneStepPairingData p)
    {κ b s c₁ cΓ : ℝ} (hb : 0 < b) (hs : 0 < s) (hκ : 0 ≤ κ)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hSelf : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hG : ∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y)
      (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ))
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (m : ℝ) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * m ≤ 1)
    (hMass : (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m)
    (hK : ∀ y ∈ U, ∀ i n, item4JoinedDegreeMass (K i y) κ b s n ≤ ENNReal.ofReal (A i n)) :
    ∃ w : ContractIx I → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      (∑' i, w i) ≤
        2 * m + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m +
          2 * (c₁ / cΓ) * m ^ 2 ∧
      ∀ y ∈ U, ∀ i, let R : KernelRoots p := ⟨I, fun a => K a y, tag⟩
        (wickJoinedReweight ((R.contract (g y)).term i) κ s).pretrimNorm κ b s ≤
          ENNReal.ofReal (w i) := by
  obtain ⟨wS, wB, hwS, hwB, hsS, hsB, hMs, hMb, hS, hB⟩ :=
    item4_contractedEnvelope_of_degreeEnvelope U K g (fun _ => 1) hb hs hκ hc₁ hcΓ
      (by positivity) hSelf hBranch hG (fun _ _ => by simp) A hA hAs m hm hsmall hMass hK
  let a (i : I) := ∑' n, A i n
  have ha i : 0 ≤ a i := tsum_nonneg (hA i)
  have hfinite := hMass.trans_lt ENNReal.ofReal_lt_top
  have has : Summable a :=
    (ENNReal.summable_toReal hfinite.ne).congr (fun i => ENNReal.toReal_ofReal (ha i))
  have ham : (∑' i, a i) ≤ m := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha has] at hMass
    exact (ENNReal.ofReal_le_ofReal_iff hm).mp hMass
  let wC i := 2 * a i
  let w : ContractIx I → ℝ := Sum.elim wC (Sum.elim wS wB)
  have hwC : Summable wC := has.mul_left 2
  have hW : Summable w := Summable.sum w hwC (Summable.sum (Sum.elim wS wB) hsS hsB)
  refine ⟨w, ?_, hW, ?_, ?_⟩
  · rintro (i | i | i)
    · exact mul_nonneg (by norm_num) (ha i)
    · exact hwS i
    · exact hwB i
  · have hSB := Summable.sum (Sum.elim wS wB) hsS hsB
    have he := Summable.tsum_sum (f := w) hwC hSB
    have hsumSB := Summable.tsum_sum (f := Sum.elim wS wB) hsS hsB
    change (∑' i, w i) = (∑' i, wC i) + (∑' i, Sum.elim wS wB i) at he
    change (∑' i, Sum.elim wS wB i) = (∑' i, wS i) + (∑' i, wB i) at hsumSB
    rw [he, hsumSB]
    dsimp only [wC]
    rw [tsum_mul_left]
    linarith only [mul_le_mul_of_nonneg_left ham (by norm_num : 0 ≤ (2 : ℝ)), hMs, hMb]
  · intro y hy i R
    rcases i with i | i | i
    · change (wickJoinedReweight (K i y) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (2 * a i)
      refine ((wickJoinedReweight (K i y) κ s).pretrimNorm_le_twice_normAt κ b s hb hs).trans ?_
      rw [wickJoinedReweight_normAt _ _ _ _ hs.le, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
      exact mul_le_mul_right
        (item4_finiteJoined_of_degreeEnvelope (K i y) κ b s hs.le (A i) (hA i) (hAs i) (hK y hy i)) _
    · change (wickJoinedReweight (JetKernel.oneStepCanonicalSelf (g y) i.1 (K i.2 y))
        κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wS i)
      simpa only [item4_normalize_one] using hS y hy i
    · change (wickJoinedReweight ((JetKernel.oneStepColorContraction (g y) (i.1 + 2) i.2.1
        (fun l => K (i.2.2 l) y)).smul ((i.1 + 2).factorial : ℂ)⁻¹)
        κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wB i)
      simpa only [item4_normalize_one] using hB y hy i

/-- Apply the fixed trim to a common pretrim envelope. Both the raw
value and the fixed trim are bounded at the outgoing scale. -/
theorem KernelChart.item4_rootEnvelope_of_joinedPretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I Y : Type} (U : Set Y) (K : I → Y → JetKernel D.p) (w : I → ℝ),
          (∀ i, 0 ≤ w i) →
          (∀ y ∈ U, ∀ i, let s := infraredScale D.shell j
            (wickJoinedReweight (K i y) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) →
          ∀ y ∈ U, ∀ i, let t := infraredScale D.shell (j + 1)
            (K i y).normAt κ b t ≤ ENNReal.ofReal (w i) ∧
            wickJoinedNormAt (D.rem (j + 1) (K i y)) κ b t ≤ ENNReal.ofReal (C * w i) := by
  obtain ⟨cap, hcap, ht⟩ := D.rootFamilies_raw_and_rem_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hkc => ?_⟩
  obtain ⟨C, hC, ht⟩ := ht κ hκ hkc
  refine ⟨C, hC, ?_⟩
  intro b hb j hv I Y U K w hw hK y hy i t
  have h := ht b hb j hv (fun _ : Unit => K i y) (w i) (by simpa using hK y hy i)
  simpa using h

/-- The canonical shell-zero root addresses, with both the raw term and
fixed trim, share one summable envelope on the full endpoint ball.
The endpoint profile is geometric in the input degree reserve. -/
theorem Item4Pencil.firstRootEnvelope_of_endpointBudget
    (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
    ∀ (b B c₁ cΓ : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) (hbB : b < B)
      (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
      (hSelf : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5)
      (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1),
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      @JetSamplingKernel.Valid D.sampler D.shell 1 →
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let E := Item4EndpointCoordinates D.p Q J
      let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
      let s := infraredScale D.shell 0
      let g (x : E) := D.item4Pair P.history (P.history + (a x).history)
        P.covarianceDirection (a x).1.covariance
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      (c₁ / cΓ) * (3 * ∑' n, e n) ≤ 1 →
      (∀ x ∈ ball 0 r, Nonempty
        (JetKernelTreeShellControl (g x 0) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      let m := 3 * ∑' n, e n
      ∃ v w : Item4RootIx 0 → ℝ, (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧
        (∑' i, w i) ≤ Ctrim *
          (2 * m + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m +
            2 * (c₁ / cΓ) * m ^ 2) ∧
        ∀ x ∈ ball 0 r, ∀ i,
          let t := infraredScale D.shell 1
          let K := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ)))
            (P.history + (a x).history) (g x) 0).term i
          K.normAt κ.val b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem 1 K) κ.val b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, htrim⟩ := D.item4_rootEnvelope_of_joinedPretrim
  refine ⟨cap, hcap, ?_⟩
  intro κ hκcap
  obtain ⟨C', hC', htrim⟩ := htrim κ.val κ.property hκcap
  refine ⟨C', hC', ?_⟩
  intro b B c₁ cΓ hb hB hbB hc₁ hcΓ hSelf hBranch
  obtain ⟨C, hC, hdegree⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget
    (D := D) κ b B (zero_le_one.trans hb) hB hbB
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hv hδ hr hact hκ hBρ hscale hV hz E a s g e hsmall hG m
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨he, hK⟩ := hdegree (J := J) P δ r hδ hr hact hκ hBρ hscale hV hz
  have he₀ n : 0 ≤ e n := by dsimp only [e]; positivity
  let U (x : E) := D.rootInput (j := 0) (fun i => (P.history + (a x).history) i.val)
    (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
  let K (i : Unit ⊕ Bool) (x : E) := (U x).term i
  let tag : Unit ⊕ Bool → Bool := Sum.elim (fun _ => false) id
  have hsum : (∑' _i : Unit ⊕ Bool, ENNReal.ofReal (∑' n, e n)) ≤
      ENNReal.ofReal (3 * ∑' n, e n) := by
    apply le_of_eq
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card (Unit ⊕ Bool) = 3 := by decide
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  obtain ⟨w, hw₀, hw, hW, hwval⟩ :=
    item4_firstContract_envelope_of_degreeEnvelope (ball (0 : E) r) K tag
      (fun x => g x 0) (zero_lt_one.trans_le hb) hs κ.property.le hc₁ hcΓ hSelf hBranch
      hG (fun _ => e) (fun _ => he₀) (fun _ => he) (3 * ∑' n, e n)
      (mul_nonneg (by norm_num) (tsum_nonneg he₀)) hsmall hsum hK
  let O (x : E) := D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ)))
    (P.history + (a x).history) (g x) 0
  have hpre (x : E) (hx : x ∈ ball 0 r) (i : Item4RootIx 0) :
      (wickJoinedReweight ((O x).term i) κ.val s).pretrimNorm κ.val b s ≤ ENNReal.ofReal (w i) := by
    exact hwval x hx i
  refine ⟨w, fun i => C' * w i, fun i => ⟨hw₀ i, mul_nonneg hC'.le (hw₀ i)⟩,
    hw, hw.mul_left _, ?_, ?_⟩
  · change (∑' i : ContractIx (Unit ⊕ Bool), C' * w i) ≤ _
    exact (hw.hasSum.mul_left C').tsum_eq.le.trans (mul_le_mul_of_nonneg_left hW hC'.le)
  · intro x hx i t
    exact htrim b hb 0 hv (ball (0 : E) r) (fun i x => (O x).term i) w hw₀ hpre x hx i

end TiltedIsing.Impl.RG.Packet3
