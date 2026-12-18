-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveContractEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport

/-! # Joined input envelopes for positive-shell unary contractions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- On the sine chart, the prescribed quadratic addresses can be
replaced by zero inside a contracted unary row. Their actual carry and
branching terms use the unchanged prepared input. -/
@[expose] noncomputable def KernelChart.item4UnaryInput (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) : KernelRoots D.p :=
  let L := if D.loc = .sine then JetKernel.zero D.p else D.oldLocal H
  let N := if D.loc = .sine then JetKernel.zero D.p else (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let Q := (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + KernelChart.z H)⁻¹
  ((R.insert L).insert N).insert Q

private theorem item4_canonicalSelf_eq_zero_of_quadratic {p}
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

private theorem item4_unaryOld_eq
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) (z : JetKernelOneStepCanonicalSelfIndex)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
    let O := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    JetKernel.oneStepCanonicalSelf g z (O.term i) =
      JetKernel.oneStepCanonicalSelf g z ((D.item4UnaryInput H R).term i) := by
  intro O
  cases hD : D.loc
  · rcases i with i | i | i | i
    · rfl
    · let N := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
      change JetKernel.oneStepCanonicalSelf g z N =
        JetKernel.oneStepCanonicalSelf g z (if D.loc = .sine then JetKernel.zero D.p else N)
      rw [hD, ite_eq_right (show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h)]
    · let L := D.oldLocal H
      change JetKernel.oneStepCanonicalSelf g z L =
        JetKernel.oneStepCanonicalSelf g z (if D.loc = .sine then JetKernel.zero D.p else L)
      rw [hD, ite_eq_right (show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h)]
    · rfl
  · rcases i with i | i | i | i
    · rfl
    · have hK (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
          ((D.kin (j + 1) (KernelChart.z H)).smul (-1)).value n a x = 0 := by
        rw [D.kin_sub_sine_value hD]
        simp [sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
      have hZ : (D.item4UnaryInput H R).term (.inr (.inl i)) = JetKernel.zero D.p := by
        simp only [KernelChart.item4UnaryInput, hD, ite_true, KernelRoots.insert, Sum.elim_inr, Sum.elim_inl]
      exact (item4_canonicalSelf_eq_zero_of_quadratic g z _ hK).trans
        (congrArg (JetKernel.oneStepCanonicalSelf g z) hZ).symm
    · have hK (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
          (D.oldLocal H).value n a x = 0 := by
        rw [D.oldLocal_sine_value hD H]
        simp [jetLocalQuadratic, JetKernel.onsite, hn.ne',
          sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
      have hZ : (D.item4UnaryInput H R).term (.inr (.inr (.inl i))) = JetKernel.zero D.p := by
        simp only [KernelChart.item4UnaryInput, hD, ite_true, KernelRoots.insert, Sum.elim_inr, Sum.elim_inl]
      exact (item4_canonicalSelf_eq_zero_of_quadratic g z _ hK).trans
        (congrArg (JetKernel.oneStepCanonicalSelf g z) hZ).symm
    · rfl

/-- Termwise field-unit transport of each literal unary address. The
quadratic sine rows vanish because the canonical index has at least
one contracted pair and still has a nonconstant output. -/
theorem KernelChart.item4_preparedUnary_eq_of_fieldUnits
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) (hζ : 1 + KernelChart.z H ≠ 0)
    (z : JetKernelOneStepCanonicalSelfIndex) (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
    let ζ := 1 + KernelChart.z H
    let U := D.rootInput H (R.insert (D.oldLocal H))
    JetKernel.oneStepCanonicalSelf (rescalePairing g ζ) z (U.term i) =
      (JetKernel.oneStepCanonicalSelf g z ((D.item4UnaryInput H R).term i)).normalize ζ := by
  intro ζ U
  let O := D.oldUnitRootInput H (R.insert (D.oldLocal H))
  have hU : U.term i = (O.term i).normalize ζ := by
    rcases i with i | i | i | i
    · apply JetKernel.ext_value
      funext n a x
      change (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n a x =
        ζ⁻¹ ^ (n / 2) * ((ζ⁻¹)⁻¹ ^ (n / 2) *
          (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n a x)
      rw [inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]
    · rfl
    · rfl
    · rfl
  calc
    _ = (JetKernel.oneStepCanonicalSelf g z (O.term i)).normalize ζ := by
      rw [hU]
      exact JetKernel.oneStepColorContraction_fieldUnits g z.datum (fun _ => O.term i) ζ hζ
    _ = _ := congrArg (JetKernel.normalize ζ) (item4_unaryOld_eq D H R g z i)

/-- A uniform dimensionless budget for the three old-unit inputs seen
by a unary row, on either chart. -/
theorem KernelChart.item4_unaryLocalEnvelope (D : KernelChart) (κ b : ℝ) (hb : 1 ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ (j : ℕ) (H : Hist (j + 1)) (ε : ℝ),
      0 ≤ ε → ε ≤ 1 →
      ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
      let R : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
      let A := D.item4UnaryInput H R
      ∀ i, wickJoinedNormAt (A.term i) κ b (infraredScale D.shell (j + 1)) ≤
        ENNReal.ofReal (L * ε) := by
  let U := ‖D.unitJet‖
  have hU : 0 ≤ U := norm_nonneg _
  let L := ((6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4)
  have hL : 0 < L := by dsimp [L]; positivity
  let N := L + 4 * b ^ 4
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro j H ε hε hε₁ hH hz R A i
  let s := infraredScale D.shell (j + 1)
  let v := (H (Fin.last (j + 1))).1
  have hν w : ‖v.1 w‖ ≤ ε := (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hH)
  have hV w l : ‖v.2.1 w l‖ ≤ ε :=
    (norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ w).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans hH)))
  have hQ : ‖v.2.2‖ ≤ ε := (norm_snd_le _).trans ((norm_snd_le _).trans hH)
  cases hl : D.loc
  · have hA : A = D.taylorMarkInput H R := by
      simp only [A, KernelChart.item4UnaryInput, KernelChart.taylorMarkInput, hl,
        show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h, ite_false]
    let F (T : KernelRoots D.p) := ∀ i, wickJoinedNormAt (T.term i) κ b s ≤ ENNReal.ofReal (N * ε)
    suffices F A from this i
    rw [hA]
    intro i
    have hsum := D.taylorMarkInput_joinedMass_le hl H R κ b ε U
      (zero_le_one.trans hb) hε hε₁ hU
      (fun w l => (norm_le_pi_norm _ l).trans (norm_le_pi_norm _ w)) hν hV hQ hz
    change (∑' i, wickJoinedNormAt ((D.taylorMarkInput H R).term i) κ b s) ≤
      ENNReal.ofReal (L * ε) + ∑' _ : Empty, _ at hsum
    simp only [tsum_empty, add_zero] at hsum
    exact ((ENNReal.le_tsum (f := fun i => wickJoinedNormAt
      ((D.taylorMarkInput H R).term i) κ b s) i).trans hsum).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hε))
  · have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hzero : wickJoinedNormAt (JetKernel.zero D.p) κ b s = 0 := by
      simp [wickJoinedNormAt, JetKernel.zero]
    rcases i with i | i | i | i
    · let ζ := 1 + KernelChart.z H
      change wickJoinedNormAt ((jetLocalQuartic D.p v.2.2).normalize ζ⁻¹) κ b s ≤ _
      rw [oldUnitQuartic_eq]
      refine (wickJoinedNormAt_jetLocalQuartic_le D.p (ζ ^ 2 * v.2.2) κ b s hs).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hn : ‖ζ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have hp := pow_le_pow_left₀ (norm_nonneg ζ) hn 2
      rw [norm_mul, norm_pow]
      calc
        _ ≤ b ^ 4 * (2 ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp hQ (norm_nonneg _) (by norm_num)) (by positivity)
        _ ≤ _ := by dsimp only [N]; nlinarith only [mul_nonneg hL.le hε]
    · simp only [A, KernelChart.item4UnaryInput, hl, ite_true, KernelRoots.insert,
        Sum.elim_inr, Sum.elim_inl]
      change wickJoinedNormAt (JetKernel.zero D.p) κ b s ≤ _
      rw [hzero]
      exact zero_le
    · simp only [A, KernelChart.item4UnaryInput, hl, ite_true, KernelRoots.insert,
        Sum.elim_inr, Sum.elim_inl]
      change wickJoinedNormAt (JetKernel.zero D.p) κ b s ≤ _
      rw [hzero]
      exact zero_le
    · exact i.elim

end TiltedIsing.Impl.RG.Packet3
