-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePairingBranch

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSelfPretrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchMass
import Mathlib.Tactic

/-! # Positive-shell sine occurrence mass at a varied covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem canonicalSelf_replace_quadratic {p}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel p) (hK : ∀ n : ℕ, 2 < n → ∀ a x, K.value n a x = 0) :
    JetKernel.oneStepCanonicalSelf g z K = JetKernel.oneStepCanonicalSelf g z (JetKernel.zero p) := by
  let d := z.datum
  have hdgt : 2 < (d.family.words 0).length := by
    have ht := d.total_degree
    simp only [Fin.sum_univ_one] at ht
    rw [d.length]
    have hq : 0 < d.pairs := z.pairs_pos
    have hn : 2 ≤ d.external := d.nonconstant
    omega
  have hmask :
      jetKernelOneStepMaskedInput d.family d.mask (fun _ => K) =
        jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.zero p) := by
    funext i a x
    unfold jetKernelOneStepMaskedInput
    have hi : i = 0 := Subsingleton.elim _ _
    split_ifs
    · exact hK _ (hi ▸ hdgt) a x
    · rfl
  apply JetKernel.ext_value
  funext n a x
  change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value n a x =
    (JetKernel.oneStepColorContraction g 1 d (fun _ => JetKernel.zero p)).value n a x
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value, hmask]
  · simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, hmask]

private theorem preparedSelf_mass_replace_quadratic_locals {p}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (hζ : ζ ≠ 0) (R : KernelRoots p)
    (L W Q : JetKernel p)
    (hL : ∀ n : ℕ, 2 < n → ∀ a x, L.value n a x = 0)
    (hW : ∀ n : ℕ, 2 < n → ∀ a x, W.value n a x = 0)
    (f : JetKernel p → ENNReal) :
    let V := ((R.insert L).insert W).insert Q
    let J := ((R.insert (JetKernel.zero p)).insert (JetKernel.zero p)).insert Q
    let O := (V.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)
    let B := JetKernelOneStepCanonicalSelfIndex × V.Ix
    (∑' a : B, f (O.term (.inr (.inl a)))) =
      ∑' a : B, f (((J.contract g).term (.inr (.inl a))).normalize ζ) := by
  intro V J O B
  have he (a : B) : (V.contract g).term (.inr (.inl a)) =
      (J.contract g).term (.inr (.inl a)) := by
    obtain ⟨z, i⟩ := a
    change JetKernel.oneStepCanonicalSelf g z (V.term i) =
      JetKernel.oneStepCanonicalSelf g z (J.term i)
    rcases i with i | i | i | i
    · rfl
    · change JetKernel.oneStepCanonicalSelf g z W =
        JetKernel.oneStepCanonicalSelf g z (JetKernel.zero p)
      exact canonicalSelf_replace_quadratic g z W hW
    · change JetKernel.oneStepCanonicalSelf g z L =
        JetKernel.oneStepCanonicalSelf g z (JetKernel.zero p)
      exact canonicalSelf_replace_quadratic g z L hL
    · rfl
  apply tsum_congr
  intro a
  exact congrArg f ((V.contract_fieldUnits g ζ hζ (.inr (.inl a))).trans
    (congrArg (JetKernel.normalize ζ) (he a)))

private theorem joinedMass_insert_two_zeros {p} (R : KernelRoots p) (Q : JetKernel p)
    (κ b s : ℝ) :
    (∑' i, wickJoinedNormAt
      ((((R.insert (JetKernel.zero p)).insert (JetKernel.zero p)).insert Q).term i) κ b s) =
      (∑' i, wickJoinedNormAt (R.term i) κ b s) + wickJoinedNormAt Q κ b s := by
  let F (K : JetKernel p) := wickJoinedNormAt K κ b s
  have hz : F (JetKernel.zero p) = 0 := by simp [F, wickJoinedNormAt, JetKernel.zero]
  have hinsert (A : KernelRoots p) (K : JetKernel p) :
      (∑' i, F ((A.insert K).term i)) = F K + ∑' i, F (A.term i) := by
    change (∑' i : Unit ⊕ A.Ix, F ((A.insert K).term i)) = _
    have he : (fun i : Unit ⊕ A.Ix => F ((A.insert K).term i)) =
        Sum.elim (fun _ : Unit => F K) (fun i => F (A.term i)) := by
      funext i
      cases i <;> rfl
    rw [he, ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    rfl
  change (∑' i, F ((((R.insert (JetKernel.zero p)).insert (JetKernel.zero p)).insert Q).term i)) =
    (∑' i, F (R.term i)) + F Q
  rw [hinsert, hinsert, hinsert, hz, zero_add, zero_add, add_comm]

/-- The quadratic input leaves vanish in the positive-field unary sector.
The pre-trim bounds retain the old-unit quartic only in the full sum. -/
theorem KernelChart.sineRootInput_self_pretrimMass_of_pairing
    (D : KernelChart) (hD : D.loc = .sine) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    {g : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    ‖ζ - 1‖ ≤ (1 / 96 : ℝ) →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let O := U.contract (rescalePairing g ζ)
    let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    let F (K : JetKernel D.p) := (wickJoinedReweight K κ s).pretrimNorm κ b s
    let L := ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)
    let q := ENNReal.ofReal (b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖)
    (∑' a : A, F (O.term (.inr (.inl a)))) ≤
      L * ((∑' i, wickJoinedNormAt (R.term i) κ b s) + q) := by
  intro s ζ hζ hreserve hR U O A F C q
  let quartic := (H (Fin.last (j + 1))).1.2.2
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  let Q := jetLocalQuartic D.p (ζ ^ 2 * quartic)
  let L := D.oldLocal H
  let W := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let V := ((R.insert L).insert W).insert Q
  let J := ((R.insert (JetKernel.zero D.p)).insert (JetKernel.zero D.p)).insert Q
  have hU : U = V.map (JetKernel.normalize ζ) := by
    change D.rootInput H (R.insert L) = _
    rw [D.rootInput_eq_oldUnitMap H _ hne]
    have hV := (D.oldUnitSineInput_value_eq_sum hD H R 0 (fun i => i.elim0) (fun i => i.elim0)).1
    rw [hV, oldUnitQuartic_eq]
  have hL (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      L.value n a x = 0 := by
    dsimp only [L]
    rw [D.oldLocal_sine_value hD H]
    simp [jetLocalQuadratic, JetKernel.onsite, hn.ne',
      sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
  have hW (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      W.value n a x = 0 := by
    dsimp only [W]
    rw [D.kin_sub_sine_value hD]
    simp [sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
  have hs : 0 < s := P.scale_pos
  have hQ := wickJoinedNormAt_jetLocalQuartic_le D.p (ζ ^ 2 * quartic) κ b s hs
  have hJ (i : J.Ix) : wickJoinedNormAt (J.term i) κ b s < ⊤ := by
    rcases i with i | i | i | i
    · exact hQ.trans_lt ENNReal.ofReal_lt_top
    · change wickJoinedNormAt (JetKernel.zero D.p) κ b s < ⊤
      simp [wickJoinedNormAt, JetKernel.zero]
    · change wickJoinedNormAt (JetKernel.zero D.p) κ b s < ⊤
      simp [wickJoinedNormAt, JetKernel.zero]
    · exact hR i
  have hmass : (∑' i, wickJoinedNormAt (J.term i) κ b s) ≤
      (∑' i, wickJoinedNormAt (R.term i) κ b s) + ENNReal.ofReal (b ^ 4 * ‖ζ ^ 2 * quartic‖) := by
    rw [joinedMass_insert_two_zeros]
    exact add_le_add_right hQ _

  have hmass_eq := preparedSelf_mass_replace_quadratic_locals g ζ hne R L W Q hL hW F
  dsimp only at hmass_eq
  let G (r : KernelRoots D.p) := ∑' a : JetKernelOneStepCanonicalSelfIndex × r.Ix,
    F ((r.contract (rescalePairing g ζ)).term (.inr (.inl a)))
  change G U ≤ _
  rw [hU]
  apply hmass_eq.le.trans
  refine le_trans ?_ (mul_le_mul_right hmass C)
  exact J.self_joinedPretrimMass_of_joined P hκ hb ζ hζ hreserve hJ

/-- Summing the ordinary ordered sine tuples on one explicit covariance.
The displacement contributions are combined before taking norms. -/
theorem KernelChart.sinePreparedBranch_pretrimMass_of_pairing (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
      (g : JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 1 ≤ b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing g ζ)
        let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
        let W (a : B) := (wickJoinedReweight (O.term (.inr (.inr a))) κ s).pretrimNorm κ b s
        (∑' a, W a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htuple⟩ := KernelChart.sinePreparedBranch_tuple_pretrimMass_le_of_pairing
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro j H R g hvalid s c₁ cΓ radius b S hS hr hs hb hR hline ζ hζ hreserve I U O B F x hx hsmall hF W
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  obtain ⟨hQ, _⟩ := D.sineInputActivity_initial_sum_eq_of_joined H R κ b s radius hb'
    S.scale_pos hR
  have hU : U = Q.map (JetKernel.normalize ζ) :=
    (D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ).trans
      (congrArg (fun q => q.map (JetKernel.normalize ζ)) hQ)
  have ht : ∀ (r : ℕ) (a : Fin (r + 2) → Q.Ix),
      (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, F (a i) := by
    intro r a
    have hfin i : F (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top)
    have h := htuple κ hκ hκcap D hD H R g hvalid S hS hr hs hb' hR hline
      hζ hreserve a hfin
    change (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, F (a i) at h
    simpa only [one_div, inv_pow] using h
  have hQtag : (∑' i : {i : Q.Ix // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal x :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective F).trans hF
  have hboth := (Q.map (JetKernel.normalize ζ)).branchSeries_le_of_tuple_mass (rescalePairing g ζ)
    F (c₁ / cΓ) x x (div_nonneg S.line_pos.le S.gram_pos.le) hx hx hsmall hF hQtag
    (fun z => (wickJoinedReweight
      (((Q.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)).term (.inr (.inr z))) κ s).pretrimNorm κ b s)
    ht
  dsimp only [W, B, O]
  rw [hU]
  exact hboth.1

end TiltedIsing.Impl.RG.Packet3
