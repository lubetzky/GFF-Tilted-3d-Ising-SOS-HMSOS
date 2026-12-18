-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TagTransport

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
import Mathlib.Tactic

/-! # The tagged ordinary remainder recurrence on the canonical pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem item4_tagged_trim_of_pretrim (D : KernelChart) (κ C : ℝ) (hC : 0 ≤ C)
    (b : ℝ) (l : ℕ) {I : Type} (K : I → JetKernel D.p) (m : ℝ)
    (h : (∑' i, (wickJoinedReweight (K i) κ (infraredScale D.shell l)).pretrimNorm κ b
      (infraredScale D.shell l)) ≤ ENNReal.ofReal m)
    (htrim : ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, (wickJoinedReweight (K i) κ (infraredScale D.shell l)).pretrimNorm κ b
        (infraredScale D.shell l) ≤ ENNReal.ofReal (w i)) →
      ∀ i, wickJoinedNormAt (D.rem (l + 1) (K i)) κ b (infraredScale D.shell (l + 1)) ≤
        ENNReal.ofReal (C * w i)) :
    (∑' i, wickJoinedNormAt (D.rem (l + 1) (K i)) κ b (infraredScale D.shell (l + 1))) ≤
      ENNReal.ofReal (C * m) := by
  let F i := (wickJoinedReweight (K i) κ (infraredScale D.shell l)).pretrimNorm κ b
        (infraredScale D.shell l)
  have hf (i : I) : F i ≠ ⊤ := ((ENNReal.le_tsum i).trans_lt (h.trans_lt ENNReal.ofReal_lt_top)).ne
  have hW := htrim (fun i => (F i).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun i => (ENNReal.ofReal_toReal (hf i)).ge)
  refine (ENNReal.tsum_le_tsum hW).trans ?_
  simpa only [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (hf _), ENNReal.tsum_mul_left]
    using mul_le_mul_right h (ENNReal.ofReal C)

private theorem item4_finishTaggedStep (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p)
    {κ b C c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ)
    (hz : ‖KernelChart.z H‖ ≤ 1 / 96) (hI : ∀ i, (R.term i).IsIrrelevant) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (htag : (∑' i : {i : R.Ix // R.initialR i = true},
      wickJoinedNormAt (R.term i.val) κ b (infraredScale D.shell (j + 1))) ≤ ENNReal.ofReal m) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + KernelChart.z H
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let G := rescalePairing g ζ
    let O := U.contract G
    let _A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
    let K (i : O.Ix) := O.term i
    (∑' a : {a : B // O.initialR (.inr (.inr a)) = true},
      (wickJoinedReweight (K (.inr (.inr a.val))) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) →
    (∀ {I : Type} (K : I → JetKernel D.p) (w : I → ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) →
      ∀ i, wickJoinedNormAt (D.rem (j + 2) (K i)) κ b t ≤ ENNReal.ofReal (C * w i)) →
    (∑' i : {i : O.Ix // O.initialR i = true}, wickJoinedNormAt (D.rem (j + 2) (K i.val)) κ b t) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
        C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * (c₁ / cΓ) * x)) * m) ∧
    (∑' i : {i : O.Ix // O.initialR i = true}, (K i.val).normAt κ b t) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
        (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * (c₁ / cΓ) * x)) * m) := by
  intro s t ζ hreserve U G O A B K hB htrim
  obtain ⟨hCarry, hCarryRaw, hSelf⟩ := D.item4_taggedCarry_and_selfPretrim_of_pairing H R hκ
    (zero_lt_one.trans_le hb) hm hz hI htag S hreserve
  let F i := wickJoinedNormAt (D.rem (j + 2) (K i)) κ b t
  let a := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let N := 2 * (c₁ / cΓ) * x
  have hS := item4_tagged_trim_of_pretrim D κ C hC b (j + 1)
    (fun i : {a : A // O.initialR (.inr (.inl a)) = true} => K (.inr (.inl i.val)))
    (L * m) hSelf (htrim _)
  have hB' := item4_tagged_trim_of_pretrim D κ C hC b (j + 1)
    (fun i : {a : B // O.initialR (.inr (.inr a)) = true} => K (.inr (.inr i.val)))
    (N * m) hB (htrim _)
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg S.line_pos.le S.gram_pos.le)) hx
  constructor
  · change (∑' i : {i : O.Ix // O.initialR i = true}, F i.val) ≤
      ENNReal.ofReal ((a + C * (L + N)) * m)
    rw [(U.contract_sum_split G F).2]
    refine (add_le_add (add_le_add hCarry hS) hB').trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg ha hm) (mul_nonneg hC (mul_nonneg hL hm)),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC (mul_nonneg hN hm))]
    congr 1
    ring
  · let normMass (i : O.Ix) := (K i).normAt κ b t
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hHalf : t = s / 2 := infraredScale_succ D.shell (j + 1)
    have hRaw (i : O.Ix) :
        normMass i ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      change (K i).normAt κ b t ≤ _
      rw [hHalf]
      exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (by positivity)).trans
        (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs)
    change (∑' i : {i : O.Ix // O.initialR i = true}, normMass i.val) ≤
      ENNReal.ofReal ((a + (L + N)) * m)
    rw [(U.contract_sum_split G normMass).2]
    let A₀ := {a : A // O.initialR (.inr (.inl a)) = true}
    let B₀ := {a : B // O.initialR (.inr (.inr a)) = true}
    have hSelfRaw : (∑' a : A₀, normMass (.inr (.inl a.val))) ≤ ENNReal.ofReal (L * m) :=
      (ENNReal.tsum_le_tsum (fun a : A₀ => hRaw (.inr (.inl a.val)))).trans hSelf
    have hBranchRaw : (∑' a : B₀, normMass (.inr (.inr a.val))) ≤ ENNReal.ofReal (N * m) :=
      (ENNReal.tsum_le_tsum (fun a : B₀ => hRaw (.inr (.inr a.val)))).trans hB
    exact (add_le_add (add_le_add hCarryRaw hSelfRaw) hBranchRaw).trans_eq (by
      rw [← ENNReal.ofReal_add (mul_nonneg ha hm) (mul_nonneg hL hm),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hN hm)]
      congr 1
      ring)

/-- The one-shell ordinary initial-tagged bound on a moving old-unit
pairing. The carry has a strict dimensional gain, the unary row has a
squared Gram-to-degree ratio, and a branching row costs an additional
ordinary prepared child. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_taggedTrim_step_of_pairing (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {b c₁ cΓ radius : ℝ}, 1 ≤ b → 0 ≤ radius →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ := 1 + KernelChart.z H
        (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) →
        ‖KernelChart.z H‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∀ i, (R.term i).IsIrrelevant) →
        (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
        (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
          ENNReal.ofReal m →
        (D.loc = .taylor → (∑' i, wickJoinedNormAt ((D.taylorMarkInput H R).term i) κ b s) ≤
          ENNReal.ofReal x) →
        (D.loc = .sine → S.HasDisplacementBound radius ∧
          (∀ (l n : JetLeg) (a d : Option (Fin 2)),
            let F (y : Pt) := ‖sineWickCovariance g.value a d (l, y) (n, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s y
            Summable F ∧ (∑' y, F y) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((d.elim 1 (fun _ => radius)) * s ^ n.2.order)) ∧
          (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix,
            ∑ d : sineAddressComponents a, D.sineInputActivity H R a d κ b s radius) ≤ ENNReal.ofReal x) →
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing g ζ)
        (∑' i : {i : O.Ix // O.initialR i = true},
          wickJoinedNormAt (D.rem (j + 2) (O.term i.val)) κ b t) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
              C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * (c₁ / cΓ) * x)) * m) ∧
        (∑' i : {i : O.Ix // O.initialR i = true}, (O.term i.val).normAt κ b t) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
            (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * (c₁ / cΓ) * x)) * m) := by
  obtain ⟨cap₀, hcap₀, htrim⟩ := D.item4_rootEnvelope_of_joinedPretrim
  -- The two charts use the same trim interface. Only the branch input differs.
  cases hD : D.loc
  · refine ⟨cap₀, hcap₀, ?_⟩
    intro κ hκ hk
    obtain ⟨C, hC, htrim⟩ := htrim κ hκ hk
    refine ⟨C, hC, ?_⟩
    intro j H R g hv b c₁ cΓ radius hb hr s t ζ S hz hreserve hI hf x m hx hm hsmall htag hT _ U O
    let Q := D.taylorMarkInput H R
    have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
    have hne : ζ ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, norm_one] at hz'
      norm_num at hz'
    have hU : U = Q.map (JetKernel.normalize ζ) := by
      rw [show Q = D.taylorMarkInput H R from rfl, D.taylorMarkInput_eq H R]
      exact D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hne
    have hQtag := (D.taylorMarkInput_taggedJoinedMass_eq H R κ b s).le.trans htag
    have hBranch := Q.branch_joinedPretrimTaggedMass_of_joined S hκ.le (zero_lt_one.trans_le hb)
      ζ hne hreserve x hx hsmall (hT rfl) m hm hQtag
    have hB :
        (∑' a : {a : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)) //
          O.initialR (.inr (.inr a)) = true},
          (wickJoinedReweight (O.term (.inr (.inr a.val))) κ s).pretrimNorm κ b s) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
      dsimp only [O]
      rw [hU]
      let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → Q.Ix)
      let I := {a : B // (Q.contract g).initialR (.inr (.inr a)) = true}
      let F (a : I) := (wickJoinedReweight
        (((Q.contract g).term (.inr (.inr a.val))).normalize ζ) κ s).pretrimNorm κ b s
      change (∑' a : I, (wickJoinedReweight
        (((Q.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)).term (.inr (.inr a.val)))
          κ s).pretrimNorm κ b s) ≤ _
      refine (tsum_congr (g := F) (fun a => ?_)).le.trans hBranch
      exact congrArg (fun K => (wickJoinedReweight K κ s).pretrimNorm κ b s)
        (Q.contract_fieldUnits g ζ hne (.inr (.inr a.val)))
    exact item4_finishTaggedStep D H R g hκ hb hC.le S hz hI hx hm htag hreserve hB
      (fun K w hw hK i => (htrim b hb (j + 1) hv Set.univ (fun i (_ : Unit) => K i) w hw
        (fun _ _ i => hK i) () (Set.mem_univ ()) i).2)
  · obtain ⟨cap₁, hcap₁, hBranch⟩ := D.sinePreparedBranch_pretrimTaggedMass_of_pairing hD
    refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, ?_⟩
    intro κ hκ hk
    obtain ⟨C, hC, htrim⟩ := htrim κ hκ (hk.trans (min_le_left _ _))
    refine ⟨C, hC, ?_⟩
    intro j H R g hv b c₁ cΓ radius hb hr s t ζ S hz hreserve hI hf x m hx hm hsmall htag _ hS U O
    have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
    have hne : ζ ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, norm_one] at hz'
      norm_num at hz'
    obtain ⟨hDisp, hLine, hMass⟩ := hS rfl
    have hB := hBranch κ hκ (hk.trans (min_le_right _ _)) H R g hv S hDisp hr rfl hb hf hLine
      hne hreserve x m hx hm hsmall hMass htag
    exact item4_finishTaggedStep D H R g hκ hb hC.le S hz hI hx hm htag hreserve hB
      (fun K w hw hK i => (htrim b hb (j + 1) hv Set.univ (fun i (_ : Unit) => K i) w hw
        (fun _ _ i => hK i) () (Set.mem_univ ()) i).2)

end TiltedIsing.Impl.RG.Packet3
