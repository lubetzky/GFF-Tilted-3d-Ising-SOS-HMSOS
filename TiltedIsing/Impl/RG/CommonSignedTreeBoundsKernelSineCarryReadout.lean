-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryAddresses

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Positive-depth carry convergence and dimensionless sine readouts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem sine_local_magnitude_le (c : JetLocalCoefficients) (x : ℝ)
    (hx : 0 ≤ x) (hn : ∀ w, ‖c.nu w‖ ≤ x)
    (hv : ∀ w a, ‖c.slope w a‖ ≤ x) (hq : ‖c.quartic‖ ≤ x) :
    ‖jetFlowLocalEncode c‖ ≤ x := by
  apply (jetPropagatorMark_encode_norm_le c).trans
  let y : NNReal := ⟨x, hx⟩
  change c.magnitude ≤ y
  unfold JetLocalCoefficients.magnitude
  refine max_le (max_le ?_ ?_) ?_
  · exact Finset.sup_le fun w _ => hn w
  · exact Finset.sup_le fun wa _ => hv wa.1 wa.2
  · exact hq

private theorem sine_inverse_le_two (z : ℂ) (hz : ‖z‖ ≤ 1 / 96) :
    ‖(1 + z)⁻¹‖ ≤ 2 := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  have hh : 0 < ‖1 + z‖ := by linarith
  rw [norm_inv, inv_le_iff_one_le_mul₀ hh]
  linarith

private theorem sine_embed_finiteAt (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (κ b : ℝ) (c : JetLocalCoefficients) :
    (D.embed k c).FiniteAt κ b (infraredScale D.shell k) := by
  obtain ⟨L, _, hL⟩ := D.sineEmbed_normAt_le_at_scale hD k κ b
  exact (hL c).trans_lt ENNReal.ofReal_lt_top

private theorem sine_map_insert {p} (R : KernelRoots p) (K : JetKernel p)
    (f : JetKernel p → JetKernel p) :
    (R.insert K).map f = (R.map f).insert (f K) := by
  unfold KernelRoots.map KernelRoots.insert
  congr 1
  funext i
  cases i <;> rfl

private theorem sine_input_carry_terms (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) :
    let z := KernelChart.z H
    let c := (H (Fin.last (j + 1))).1
    let U := D.rootInput H (R.insert (D.oldLocal H))
    U = (((R.map (JetKernel.normalize (1 + z))).insert
      ((D.embed (j + 1) ⟨c.1, fun w a => c.2.1 w a + z * D.unitJet w a, 0⟩).normalize (1 + z))).insert
      ((D.embed (j + 1) ⟨0, fun w a => -(z * D.unitJet w a), 0⟩).normalize (1 + z))).insert
      (D.embed (j + 2) ⟨0, 0, c.2.2⟩) := by
  intro z c U
  have hL : D.oldLocal H = D.embed (j + 1)
        ⟨c.1, fun w a => c.2.1 w a + z * D.unitJet w a, 0⟩ := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.oldLocal_sine_value hD H]
    simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, c, z]
  have hK : (D.kin (j + 1) z).smul (-1) =
      D.embed (j + 1) ⟨0, fun w a => -(z * D.unitJet w a), 0⟩ := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.kin_sub_sine_value hD]
    simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
  have hQ : jetLocalQuartic D.p c.2.2 = D.embed (j + 2) ⟨0, 0, c.2.2⟩ := by
    apply JetKernel.ext_value
    funext n a x
    simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
      jetLocalQuadratic, JetKernel.onsite]
  dsimp only [U, KernelChart.rootInput]
  rw [ite_eq_right (Nat.succ_ne_zero j), hL, hK, hQ, sine_map_insert, sine_map_insert]

private theorem sine_normalized_carry_fin (D : KernelChart) {j : ℕ}
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) {ζ : ℂ}
    (hζ : ‖ζ - 1‖ ≤ 1 / 96) (R : KernelRoots D.p)
    (hI : ∀ i, (R.term i).IsIrrelevant) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let a := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
    (∑' i, ((R.term i).normalize ζ).normAt κ b t) ≤
        a * ∑' i, wickJoinedNormAt (R.term i) κ b s := by
  intro s t a
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [ht]
  exact (wickNormAt_le_joinedNormAt _ κ b _ hκ (by positivity)).trans
    (wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hζ κ b s hκ hb.le hs)

/-- The incoming prepared family is absolutely summable at a reduced
degree weight. At a fixed scale each local insertion is a finite-norm
embedding, while the propagated addresses are paid by their joined mass. -/
theorem KernelChart.sineRootInput_rawMass_finite (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) {κ b : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hz : ‖KernelChart.z H‖ ≤ 1 / 96)
    (hR : (∑' i, wickJoinedNormAt (R.term i) κ b (infraredScale D.shell (j + 1))) < ⊤) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let s := infraredScale D.shell (j + 1)
    (∑' i, (U.term i).normAt κ (b / 2) s) < ⊤ := by
  intro U s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hinv := sine_inverse_le_two _ hz
  have hbase : (∑' i, ((R.term i).normalize (1 + KernelChart.z H)).normAt κ (b / 2) s) < ⊤ := by
    apply (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hR
    refine (normalize_normAt_le_of_degree_reserve _ _ (by positivity : 0 ≤ b / 2)
      hs.le (by norm_num) hinv).trans ?_
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact wickNormAt_le_joinedNormAt _ _ _ _ hκ hs.le
  rw [show U = _ from sine_input_carry_terms D hD H R]
  simp only [KernelRoots.insert_mass]
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, hbase⟩⟩⟩
  · have he := D.sineEmbed_normalize_shift hD (j + 2) (j + 1)
      ⟨0, 0, (H (Fin.last (j + 1))).1.2.2⟩ 1
    have hn (K : JetKernel D.p) : K.normalize 1 = K := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.normalize]
    simp only [hn, inv_one, one_pow, one_mul, Pi.zero_apply, mul_zero] at he
    rw [he]
    exact sine_embed_finiteAt D hD _ _ _ _
  · rw [D.sineEmbed_normalize_shift hD (j + 1) (j + 1)]
    exact sine_embed_finiteAt D hD _ _ _ _
  · rw [D.sineEmbed_normalize_shift hD (j + 1) (j + 1)]
    exact sine_embed_finiteAt D hD _ _ _ _

/-- The raw outgoing carry is absolutely summable at the output scale.
Its readout mass is uniform in the scale, and every tagged carry has
zero readout. -/
theorem KernelChart.sineRootInput_carry_readout_of_split (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) {κ b ε : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hε : 0 ≤ ε) (hz : ‖KernelChart.z H‖ ≤ 1 / 96)
    (hzε : ‖KernelChart.z H‖ ≤ ε)
    (hν : ∀ w, ‖(H (Fin.last (j + 1))).1.1 w‖ ≤ ε)
    (hv : ∀ w a, ‖(H (Fin.last (j + 1))).1.2.1 w a‖ ≤ ε)
    (hq : ‖(H (Fin.last (j + 1))).1.2.2‖ ≤ ε)
    (hI : ∀ i, (R.term i).IsIrrelevant)
    (hR : (∑' i, wickJoinedNormAt (R.term i) κ b (infraredScale D.shell (j + 1))) < ⊤) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let t := infraredScale D.shell (j + 2)
    let L := 7 + 4 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
    let F (K : JetKernel D.p) := ENNReal.ofReal ‖jetFlowLocalEncode (K.localReadout t)‖
    (∑' i, (U.term i).normAt κ b t) < ⊤ ∧
      (∑' i, F (U.term i)) ≤ ENNReal.ofReal (L * ε) ∧
      (∑' i : {i : U.Ix // U.initialR i = true}, F (U.term i.val)) = 0 := by
  classical
  intro U t L F
  let z := KernelChart.z H
  let ζ : ℂ := 1 + z
  let c := (H (Fin.last (j + 1))).1
  let S := ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hUjet w a : ‖D.unitJet w a‖ ≤ S := Finset.single_le_sum (f := fun wa : Fin 2 × Fin 2 => ‖D.unitJet wa.1 wa.2‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (w, a))
  have hinv := sine_inverse_le_two _ hz
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    dsimp only [ζ, z]
    rwa [add_sub_cancel_left]
  have hRfin : (∑' i, ((R.term i).normalize ζ).normAt κ b t) < ⊤ :=
    (sine_normalized_carry_fin D hκ.le hb hζ R hI).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)
  have hRzero i : F ((R.term i).normalize ζ) = 0 := by
    have hfin := (ENNReal.le_tsum i).trans_lt hRfin
    change ((R.term i).normalize ζ).FiniteAt κ b t at hfin
    simp [F, (hI i).normalize ζ |>.localReadout_eq_zero hfin hκ hb ht t, jetFlowLocalEncode]
  let A : JetLocalCoefficients :=
    ⟨fun w => 2 * (ζ⁻¹ * c.1 w), fun w a => ζ⁻¹ * (c.2.1 w a + z * D.unitJet w a), 0⟩
  let B : JetLocalCoefficients := ⟨0, fun w a => ζ⁻¹ * -(z * D.unitJet w a), 0⟩
  let Q : JetLocalCoefficients := ⟨0, 0, c.2.2⟩
  have hratio : infraredScale D.shell (j + 1) / t = 2 := by
    dsimp only [t]
    rw [infraredScale_succ D.shell (j + 1)]
    have hn : infraredScale D.shell (j + 1) ≠ 0 :=
      (div_pos D.shell.dStar.property (by positivity)).ne'
    field_simp
  have he : U = ((((R.map (JetKernel.normalize ζ)).insert (D.embed (j + 2) A)).insert
      (D.embed (j + 2) B)).insert (D.embed (j + 2) Q)) := by
    let A₀ : JetLocalCoefficients := ⟨c.1, fun w a => c.2.1 w a + z * D.unitJet w a, 0⟩
    let B₀ : JetLocalCoefficients := ⟨0, fun w a => -(z * D.unitJet w a), 0⟩
    have ha : (D.embed (j + 1) A₀).normalize ζ = D.embed (j + 2) A := by
      rw [D.sineEmbed_normalize_shift hD (j + 1) (j + 2) A₀ ζ]
      congr 1
      dsimp only [A₀, A]
      rw [show infraredScale D.shell (j + 1) / infraredScale D.shell (j + 2) = 2 from hratio]
      simp only [Complex.ofReal_ofNat, mul_zero]
    have hb' : (D.embed (j + 1) B₀).normalize ζ = D.embed (j + 2) B := by
      rw [D.sineEmbed_normalize_shift hD (j + 1) (j + 2) B₀ ζ]
      congr 1
      simp [B₀, B, Pi.zero_def]
    have hh : U = ((((R.map (JetKernel.normalize ζ)).insert ((D.embed (j + 1) A₀).normalize ζ)).insert
        ((D.embed (j + 1) B₀).normalize ζ)).insert (D.embed (j + 2) Q)) :=
      sine_input_carry_terms D hD H R
    rw [hh, ha, hb']
  have hprod w a : ‖z * D.unitJet w a‖ ≤ ε * S := by
    rw [norm_mul]
    exact mul_le_mul hzε (hUjet w a) (norm_nonneg _) hε
  have hA : ‖jetFlowLocalEncode A‖ ≤ (6 + 2 * S) * ε := by
    apply sine_local_magnitude_le _ _ (by positivity)
    · intro w
      simp only [A, norm_mul, Complex.norm_ofNat]
      have hh := mul_le_mul hinv (hν w) (norm_nonneg _) (by norm_num)
      nlinarith
    · intro w a
      simp only [A, norm_mul]
      have hh := mul_le_mul hinv ((norm_add_le _ _).trans (add_le_add (hv w a) (hprod w a)))
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    · simpa [A] using (show 0 ≤ (6 + 2 * S) * ε by positivity)
  have hB : ‖jetFlowLocalEncode B‖ ≤ (2 * S) * ε := by
    apply sine_local_magnitude_le _ _ (by positivity)
    · intro w
      simpa [B] using (show 0 ≤ (2 * S) * ε by positivity)
    · intro w a
      change ‖ζ⁻¹ * -(z * D.unitJet w a)‖ ≤ _
      rw [norm_mul, norm_neg]
      exact (mul_le_mul hinv (hprod w a) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · simpa [B] using (show 0 ≤ (2 * S) * ε by positivity)
  have hQ : ‖jetFlowLocalEncode Q‖ ≤ ε := by
    exact sine_local_magnitude_le _ _ hε (by simpa [Q]) (by simpa [Q]) hq
  have hm (C : JetLocalCoefficients) (K : KernelRoots D.p) :
      (∑' i, F ((K.insert (D.embed (j + 2) C)).term i)) =
        ENNReal.ofReal ‖jetFlowLocalEncode C‖ + ∑' i, F (K.term i) := by
    change (∑' i : Unit ⊕ K.Ix, F ((K.insert (D.embed (j + 2) C)).term i)) = _
    have hh : (fun i : Unit ⊕ K.Ix => F ((K.insert (D.embed (j + 2) C)).term i)) =
        Sum.elim (fun _ : Unit => F (D.embed (j + 2) C)) (fun i => F (K.term i)) := by
      funext i
      cases i <;> rfl
    rw [hh, ENNReal.summable.tsum_sum ENNReal.summable]
    simp [F, t, D.sineEmbed_localReadout hD]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · simp only [KernelRoots.insert_mass]
    exact ENNReal.add_lt_top.mpr ⟨sine_embed_finiteAt D hD _ _ _ _,
      ENNReal.add_lt_top.mpr ⟨sine_embed_finiteAt D hD _ _ _ _,
        ENNReal.add_lt_top.mpr ⟨sine_embed_finiteAt D hD _ _ _ _, hRfin⟩⟩⟩
  · rw [hm, hm, hm]
    change _ + (_ + (_ + ∑' i, F ((R.term i).normalize ζ))) ≤ _
    simp only [hRzero, tsum_zero, add_zero]
    calc
      _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal ((2 * S) * ε) + ENNReal.ofReal ((6 + 2 * S) * ε)) :=
        add_le_add (ENNReal.ofReal_le_ofReal hQ)
          (add_le_add (ENNReal.ofReal_le_ofReal hB) (ENNReal.ofReal_le_ofReal hA))
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add hε (by positivity)]
        congr 1
        dsimp only [L, S]
        ring
  · refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    rintro ⟨i, hi⟩
    rcases i with i | i | i | i
    · exact Bool.noConfusion hi
    · exact Bool.noConfusion hi
    · exact Bool.noConfusion hi
    · exact hRzero i

end TiltedIsing.Impl.RG.Packet3
