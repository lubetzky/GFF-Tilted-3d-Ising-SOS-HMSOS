-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineTaggedSelf

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import Mathlib.Tactic

/-! # The untagged budget for the actual sine self-contractions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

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

/-- The joined fixed-trim bound for all actual prepared unary addresses at a
positive sine shell. The two local quadratic addresses have exactly zero
positive-field self-contraction. The quartic is charged at its old-unit
activity, and the spatial children retain their joined mass. -/
theorem KernelChart.sineRootInput_self_joinedMass_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ (H : Hist (j + 1)) (R : KernelRoots D.p) (c₁ cΓ : ℝ),
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          let ζ := 1 + KernelChart.z H
          ‖ζ - 1‖ ≤ (1 / 96 : ℝ) →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          let U := D.rootInput H (R.insert (D.oldLocal H))
          let O := U.contract (D.pair H)
          let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
          let quartic := (H (Fin.last (j + 1))).1.2.2
          (∑' a : A, wickJoinedNormAt (D.rem (j + 2) (O.term (.inr (.inl a)))) κ b t) ≤
            ENNReal.ofReal (C * (Real.sqrt cΓ / b) ^ 2) *
              ((∑' i, wickJoinedNormAt (R.term i) κ b s) + ENNReal.ofReal (b ^ 4 * ‖ζ ^ 2 * quartic‖)) := by
  obtain ⟨cap, hcap, hself⟩ := D.sineContract_self_joinedMass_of_finiteAt hD
  refine ⟨cap, hcap, fun κ hκ hcapκ => ?_⟩
  obtain ⟨C, hC, hself⟩ := hself κ hκ hcapκ
  refine ⟨C, hC, ?_⟩
  intro b hb j hvalid H R c₁ cΓ s t P ζ hζ hreserve hR U O A quartic
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  let Q := jetLocalQuartic D.p (ζ ^ 2 * quartic)
  let L := D.oldLocal H
  let W := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let V := ((R.insert L).insert W).insert Q
  let J := ((R.insert (JetKernel.zero D.p)).insert (JetKernel.zero D.p)).insert Q
  let g := D.oldUnitPair H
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
  have hnorm := (hself b hb (j + 1) hvalid J g c₁ cΓ P ζ hζ hreserve hJ).1
  have hmass_eq := preparedSelf_mass_replace_quadratic_locals g ζ hne R L W Q hL hW
    (fun F => wickJoinedNormAt (D.rem (j + 2) F) κ b t)
  dsimp only at hmass_eq hnorm
  rw [D.rescale_oldUnitPair H hne] at hmass_eq
  let F (r : KernelRoots D.p) := ∑' a : JetKernelOneStepCanonicalSelfIndex × r.Ix,
    wickJoinedNormAt (D.rem (j + 2) ((r.contract (D.pair H)).term (.inr (.inl a)))) κ b t
  change F U ≤ _
  rw [hU]
  exact hmass_eq.le.trans (hnorm.trans (mul_le_mul_right hmass _))

end TiltedIsing.Impl.RG.Packet3
