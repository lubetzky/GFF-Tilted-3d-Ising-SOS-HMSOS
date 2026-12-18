-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SinePreparedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope

/-! # The positive-shell contracted envelopes on actual prepared inputs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem item4_taylorPreparedBranch_eq_of_fieldUnits
    (D : KernelChart) (hD : D.loc = .taylor) {j k : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p)
    (hζ : 1 + KernelChart.z H ≠ 0)
    (d : JetKernelOneStepColorDatum (k + 2)) (ch : Fin (k + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
    let ζ := 1 + KernelChart.z H
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let O := D.item4UnaryInput H R
    (JetKernel.oneStepColorContraction (rescalePairing g ζ) (k + 2) d
      (fun l => U.term (ch l))).smul ((k + 2).factorial : ℂ)⁻¹ =
      ((JetKernel.oneStepColorContraction g (k + 2) d
        (fun l => O.term (ch l))).smul ((k + 2).factorial : ℂ)⁻¹).normalize ζ := by
  intro ζ U O
  have hprep (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) : U.term i = (O.term i).normalize ζ := by
    rcases i with i | i | i | i
    · apply JetKernel.ext_value
      funext n a x
      change (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n a x =
        ζ⁻¹ ^ (n / 2) * ((ζ⁻¹)⁻¹ ^ (n / 2) *
          (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n a x)
      rw [inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]
    · let N := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
      change N.normalize ζ =
        (if D.loc = .sine then JetKernel.zero D.p else N).normalize ζ
      rw [hD, ite_eq_right (show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h)]
    · let L := D.oldLocal H
      change L.normalize ζ =
        (if D.loc = .sine then JetKernel.zero D.p else L).normalize ζ
      rw [hD, ite_eq_right (show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h)]
    · rfl
  simp only [hprep]
  rw [JetKernel.oneStepColorContraction_fieldUnits g d (fun l => O.term (ch l)) ζ hζ]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.normalize]
  ring

/-- One normal envelope for all contracted rows of the actual positive
shell. The previous remainder mass and the prescribed local budget
are the child activities. The envelope keeps the canonical arity,
complete colours and ordered child tuple on both charts. -/
theorem KernelChart.item4_positivePreparedEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L : ℝ, 0 < L ∧
      ∀ {j : ℕ} {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
        (K : I → Y → JetKernel D.p) (tag : I → Bool) (g : Y → JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ radius ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 ≤ x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (u : Pt) := ‖sineWickCovariance (g y).value a b (l, u) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s u
            Summable G ∧ (∑' u, G u) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        (∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
        let τ := Real.sqrt cΓ / b / (24 / 25)
        let z := G * (x + L * ε)
        (c₁ / cΓ) * z ≤ 1 →
        let J := Unit ⊕ Unit ⊕ Unit ⊕ I
        let W := (JetKernelOneStepCanonicalSelfIndex × J) ⊕
          ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J))
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
        let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
        let O (y : Y) := (V y).contract (rescalePairing (g y) (ζ y))
        ∃ w : W → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
          (∑' i, w i) ≤ 4 * jetKernelOneStepSelfConstant * τ ^ 2 * z + 2 * (c₁ / cΓ) * z ^ 2 ∧
          ∀ y ∈ U, ∀ i, (wickJoinedReweight ((O y).term (.inr i)) κ s).pretrimNorm κ b s ≤
            ENNReal.ofReal (w i) := by
  letI sampler := D.sampler
  obtain ⟨cap, hcap, hSine⟩ := KernelChart.item4_sineNormalBranch_of_colorEnvelope
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk b M hb hM
  obtain ⟨B, hB, hLocal⟩ := D.item4_unaryLocalEnvelope κ b hb
  let C := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  let L := max (3 * B) (48 * C)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 < L := (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  refine ⟨L, hL, ?_⟩
  intro j I Y U H K tag g hv c₁ cΓ radius ε x hc₁ hcΓ hr hε hε₁ hx hτ s ζ hh hS hlines
    m hm hm₀ hmx hK G τ z hsmall J W R V O
  let q : ℝ := 24 / 25
  let a : ℝ := 3 / 4
  have hG : 0 ≤ G := tsum_nonneg (fun _ => by positivity)
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have hz₀ : 0 ≤ z := mul_nonneg hG (add_nonneg hx (mul_nonneg hL.le hε))
  have hrsv := item4_positive_counting_degree_margin 1 (by norm_num) b cΓ hτ
  have hζ (y : Y) (hy : y ∈ U) : ζ y ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ y‖) ≤ q * a := by
    have hz : ‖ζ y - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using (hh y hy).2.2
    have hne : ζ y ≠ 0 := by intro he; rw [he] at hz; norm_num at hz
    exact ⟨hne, (item4_positive_counting_degree_margin (ζ y) hz b cΓ hτ).1⟩
  let m' : J → ℝ := Sum.elim (fun _ => B * ε)
    (Sum.elim (fun _ => B * ε) (Sum.elim (fun _ => B * ε) m))
  have hm' (i : J) : 0 ≤ m' i := by
    rcases i with i | i | i | i
    · exact mul_nonneg hB.le hε
    · exact mul_nonneg hB.le hε
    · exact mul_nonneg hB.le hε
    · exact hm₀ i
  have hsum := item4_positiveCarry_sum m hm (B * ε) 1
  simp only [one_mul] at hsum
  change Summable m' ∧ (∑' i, m' i) = 3 * (B * ε) + ∑' i, m i at hsum
  have hM' : (∑' i, ENNReal.ofReal (m' i)) ≤ ENNReal.ofReal (x + L * ε) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hm' hsum.1, hsum.2]
    apply ENNReal.ofReal_le_ofReal
    have hL' := mul_le_mul_of_nonneg_right (le_max_left (3 * B) (48 * C)) hε
    linarith only [hL', hmx]
  let K' (i : J) (y : Y) := (D.item4UnaryInput (H y) (R y)).term i
  have hK' (y : Y) (hy : y ∈ U) (i : J) :
      wickJoinedNormAt (K' i y) κ b s ≤ ENNReal.ofReal (m' i) := by
    have h := hLocal j (H y) ε hε hε₁ (hh y hy).1 (hh y hy).2.1
    rcases i with i | i | i | i
    · exact h (.inl i)
    · exact h (.inr (.inl i))
    · exact h (.inr (.inr (.inl i)))
    · exact hK y hy i
  obtain ⟨wS, wT, hwS, hwT, hsS, hsT, hMs, hMt, hSelf, hT⟩ :=
    item4_contractedEnvelope_of_joinedEnvelope U K' g ζ (zero_lt_one.trans_le hb) hκ.le
      hc₁.le hcΓ (a := a) (q := q) (by norm_num) (by norm_num) (by norm_num)
      hrsv.2.1 hrsv.2.2 (fun y hy => ⟨(hS y hy).choose⟩) hζ m' hm'
      (x + L * ε) (by positivity) hM' hK' hsmall
  let Bix := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J)
  have hbranch : ∃ wB : Bix → ℝ, (∀ i, 0 ≤ wB i) ∧ Summable wB ∧
      (∑' i, wB i) ≤ 2 * (c₁ / cΓ) * z ^ 2 ∧
      ∀ y ∈ U, ∀ i : Bix, (wickJoinedReweight ((O y).term (.inr (.inr i))) κ s).pretrimNorm κ b s ≤
        ENNReal.ofReal (wB i) := by
    cases hl : D.loc
    · refine ⟨wT, hwT, hsT, hMt, ?_⟩
      intro y hy i
      have he := item4_taylorPreparedBranch_eq_of_fieldUnits D hl (H y) (R y) (g y)
        (hζ y hy).1 i.2.1 i.2.2
      change (wickJoinedReweight ((JetKernel.oneStepColorContraction (rescalePairing (g y) (ζ y))
        (i.1 + 2) i.2.1 (fun l => (V y).term (i.2.2 l))).smul ((i.1 + 2).factorial : ℂ)⁻¹)
        κ s).pretrimNorm κ b s ≤ _
      rw [he]
      exact hT y hy i
    · obtain ⟨C', m'', hC', hm'', hPart, hMass', hFit⟩ :=
        D.item4_sinePreparedColorEnvelope_of_joined U H K tag κ b radius M (C * ε)
          (zero_lt_one.trans_le hb) hr hM (mul_nonneg hC hε) (hlines hl).1
          (fun y hy => by
            have hn := sineLocalCost_le D b hb (H y (Fin.last (j + 1))).1 (KernelChart.z (H y)) ε hε₁
              (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (hh y hy).1))
              (fun w u => (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ w).trans
                ((norm_fst_le _).trans ((norm_snd_le _).trans (hh y hy).1))))
              ((norm_snd_le _).trans ((norm_snd_le _).trans (hh y hy).1)) (hh y hy).2.1
            exact (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hM)).trans_eq (mul_assoc _ _ _).symm)
          m hm₀ x hx (by rw [← ENNReal.ofReal_tsum_of_nonneg hm₀ hm]; exact ENNReal.ofReal_le_ofReal hmx) hK
      have hM'' : (∑' i, ENNReal.ofReal (m'' i)) ≤ ENNReal.ofReal (x + L * ε) := by
        refine hMass'.trans (ENNReal.ofReal_le_ofReal ?_)
        have hL' := mul_le_mul_of_nonneg_right (le_max_right (3 * B) (48 * C)) hε
        linarith only [hL']
      exact hSine κ hκ hk D hl U H K tag g hv (zero_lt_one.trans_le hb) hc₁ hcΓ hr
        (by norm_num : (0 : ℝ) ≤ a) (by norm_num : (0 : ℝ) < q) (by norm_num : q < 1)
        hrsv.2.2 (fun y hy => ⟨(hS y hy).choose, (hS y hy).choose_spec hl⟩) (hlines hl).2
        hζ (fun y hy i => (hK y hy i).trans_lt ENNReal.ofReal_lt_top)
        C' m'' (x + L * ε) hC' hm'' (by positivity) hPart hM'' hFit hsmall
  obtain ⟨wB, hwB, hsB, hMb, hRow⟩ := hbranch
  let w : W → ℝ := Sum.elim wS wB
  have he : (∑' i, w i) = (∑' i, wS i) + ∑' i, wB i := Summable.tsum_sum (f := w) hsS hsB
  refine ⟨w, Summable.sum w hsS hsB, ?_, he.le.trans (add_le_add hMs hMb), ?_⟩
  · rintro (i | i)
    · exact hwS i
    · exact hwB i
  · intro y hy i
    rcases i with i | i
    · change (wickJoinedReweight (JetKernel.oneStepCanonicalSelf (rescalePairing (g y) (ζ y))
        i.1 ((V y).term i.2)) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wS i)
      rw [D.item4_preparedUnary_eq_of_fieldUnits (H y) (R y) (g y) (hζ y hy).1 i.1 i.2]
      exact hSelf y hy i
    · exact hRow y hy i

end TiltedIsing.Impl.RG.Packet3
