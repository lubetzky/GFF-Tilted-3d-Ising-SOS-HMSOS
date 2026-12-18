-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import Mathlib.Tactic

/-! # Tests of the standalone printed fibre at the first positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG MeasureTheory
open scoped BigOperators ContDiff

private theorem printedQuartic_tested_integral {j : ℕ} (q : Probe j 4) (w : ℝ) :
    HasSum (fun t : Position => (w : ℂ) *
      (Matrix.of fun i k : Fin 4 =>
        if q.color k = i then packetAt (q.packet k) t else 0).det)
      (localQuartic j w 1 q) := by
  let F (i : Fin 4) := planeFieldAt ((0 : Position), i)
  have h := (preparedParent_wordTest_hasSum_anchors (n := 3) q F).mul_left (w : ℂ)
  have hs : (fun k => (w : ℂ) * wordSymbol F q.color k) = localQuarticSymbol w q.color := by
    funext k
    simp [F, wordSymbol, fieldSymbol, planeFieldAt, positionCharacter, localQuarticSymbol, eq_comm]
  rw [← torusPairing_const_mul, hs] at h
  change HasSum _ (localQuartic j w 1 q) at h
  refine h.congr_fun fun t => ?_
  congr 1
  let A := Matrix.diagonal (fun i : Fin 4 => fermiPhase i t)
  let B := Matrix.of fun i k : Fin 4 => if q.color k = i then packetAt (q.packet k) t else 0
  have he : (Matrix.of fun i k : Fin 4 => fieldTest q k (printedFieldTranslate t (F i))) = A * B := by
    ext i k
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    change fieldTest q k (printedFieldTranslate t (planeFieldAt (0, i))) = _
    rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
    simp [B, fieldTest, planeFieldAt, eq_comm]
  symm
  change (Matrix.of fun i k : Fin 4 => fieldTest q k (printedFieldTranslate t (F i))).det = B.det
  rw [he]
  rw [Matrix.det_mul]
  simp only [A, Matrix.det_diagonal, fermiPhase_product, one_mul]

/-- The printed singleton is the ordinary fine-lattice packet sum.
The inverse Majorana determinant converts its four field units. -/
theorem printedPreparedFresh_chargeFibre_hasSum_anchors {j : ℕ}
    (w : ℝ) (q : Probe j 4) (hq : q.color = id) :
    HasSum (fun t : Position => ((w : ℂ) / 4) *
      ∏ i, packetAt (q.packet i) (t - chartCellSite i 0))
      (∑ γ : Fin 4 → Fin 4, localQuartic j w 1 (preparedParentChargeProbe q γ)) := by
  classical
  let p (t : Position) (i : Fin 4) := packetAt (q.packet i) (t - chartCellSite i 0)
  let B := Matrix.of fun γ i : Fin 4 => chartMajoranaInverseEntry γ i
  refine (hasSum_sum (s := Finset.univ) fun γ _ =>
    printedQuartic_tested_integral (preparedParentChargeProbe q γ) w).congr_fun fun t => ?_
  have ht (γ : Fin 4 → Fin 4) : (Matrix.of fun a i : Fin 4 =>
      if (preparedParentChargeProbe q γ).color i = a then
        packetAt ((preparedParentChargeProbe q γ).packet i) t else 0) =
      Matrix.of (fun a i => if γ i = a then B a i * p t i else 0) := by
    ext a i
    simp only [Matrix.of_apply, preparedParentChargeProbe, hq, id_eq, preparedParentChargePacket_at]
    split_ifs with hi
    · simp [B, p, hi]
    · rfl
  simp_rw [ht, ← Finset.mul_sum]
  have hdet : ∑ γ : Fin 4 → Fin 4,
      (Matrix.of fun a i : Fin 4 => if γ i = a then B a i * p t i else 0).det =
      (B * Matrix.diagonal (p t)).det := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_sum, Finset.sum_eq_single (fun i => σ i)]
    · simp [Matrix.mul_diagonal]
    · intro γ _ hγ
      have hn : ∃ i, γ i ≠ σ i := by
        by_contra! he
        exact hγ (funext he)
      obtain ⟨i, hi⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    · simp
  rw [hdet, Matrix.det_mul, Matrix.det_diagonal, show B.det = 1 / 4 from chartMajoranaInverseEntry_det]
  ring

/-- The actual standalone chart quartic agrees with the full printed
fibre in the low-form convention. The test uses both physical starts
and the prescribed quartic carried by the trivial tree. -/
theorem printedPreparedFresh_fibre_eq_normalized (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (q : Probe (j + 2) 4) (hq : q.color = id) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) ((s (Fin.last _)).1 : ℂ)
    K.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * preparedParentSampledForestFibre D a j s 1 q (GN.trivial j) := by
  intro K
  have hR : chartCellSamplingRadius D (j + 2) ≤ chartCellSamplingRadius D (j + 1) := by
    unfold chartCellSamplingRadius
    rw [show infraredScale D (j + 2) = infraredScale D (j + 1) / 2 from
      infraredScale_succ D (j + 1), max_eq_left (by omega : 1 ≤ j + 1),
      max_eq_left (by omega : 1 ≤ j + 2), pow_succ (2 : ℝ) (j + 1)]
    apply max_le_max
    · linarith [show 0 < infraredScale D (j + 1) from div_pos D.dStar.property (by positivity)]
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [show (0 : ℝ) < 2 ^ (j + 1) by positivity])
  let w := (s (Fin.last _)).1
  have h := printedPreparedFresh_lowForm_eq_evenAnchors D (by omega : 1 ≤ j + 1)
    (by omega : 1 ≤ j + 2) hR (w : ℂ) q hq
  have hn := (printedPreparedFresh_chargeFibre_hasSum_anchors w q hq).tsum_eq
  have he := printedPrepared_packet_anchors_eq_two_even_of_le_four (n := 3)
    (by omega : 1 ≤ j + 2) (by decide) q (fun i => -chartCellSite i 0)
  dsimp only at he
  simp only [neg_add_eq_sub] at he
  rw [tsum_mul_left, he] at hn
  have hs : preparedParentSampledForestFibre D a j s 1 q (GN.trivial j) =
      ∑ γ : Fin 4 → Fin 4, localQuartic (j + 2) w 1 (preparedParentChargeProbe q γ) := rfl
  rw [h, hs, ← hn, printedPreparedFibreFactor_four]
  ring

/-- The first positive shell in the convention that multiplies the
chart low form by the external factorial. -/
theorem printedPreparedFresh_shellOne_fibre_factor (D : InfraredShellData)
    (a w z : ℝ) (q : Probe 2 4) (hq : q.color = id) :
    let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
    let s : ShellHistory 1 := ![(0, 0), (w, z)]
    24 * K.lowForm 2 (preparedParentCellProbe D q) =
      preparedParentSampledForestFibre D a 0 s 1 q (GN.trivial 0) := by
  intro K s
  have h := printedPreparedFresh_fibre_eq_normalized D a 0 s q hq
  change K.lowForm 2 (preparedParentCellProbe D q) = _ at h
  rw [h, printedPreparedFibreFactor_four]
  ring

private noncomputable def freshUndoOffset {j : ℕ} (b : Packet j) (x : Position) : Packet j where
  density p := positionCharacter (-p) x * b.density p
  smooth := by
    apply ContDiff.mul _ b.smooth
    unfold positionCharacter
    apply ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.neg.mul contDiff_const).add (contDiff_snd.neg.mul contDiff_const))).mul
      contDiff_const
  supported := by
    intro p hp
    apply b.supported
    intro he
    exact hp (by simp [he])

private theorem freshUndoOffset_at {j : ℕ} (b : Packet j) (x t : Position) :
    packetAt (freshUndoOffset b x) (t - x) = packetAt b t := by
  unfold packetAt
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  change positionCharacter (-p) (t - x) * (positionCharacter (-p) x * b.density p) = _
  rw [← mul_assoc, ← preparedParent_positionCharacter_add_site, sub_add_cancel]

/-- Regression for the former doubled convention at the standalone
output address, using ordinary smooth active tests. -/
theorem printedPreparedFresh_shellOne_fibre_mismatch (D : InfraredShellData)
    (a w z : ℝ) (hw : w ≠ 0) :
    ∃ q : Probe 2 4, q.color = id ∧
      (preparedParentPrintedQuarticKernel D 1 (w : ℂ)).lowForm 2 (preparedParentCellProbe D q) ≠
        2 * preparedParentSampledForestFibre D a 0 ![(0, 0), (w, z)] 1 q (GN.trivial 0) := by
  classical
  obtain ⟨p, hp⟩ := localQuartic_exists_probe_of_ne_zero 2 (w := w) hw
  let q : Probe 2 4 := ⟨id, fun i => freshUndoOffset (p.packet i) (chartCellSite i 0)⟩
  refine ⟨q, rfl, ?_⟩
  let S := ∑' t : Position, ∏ i, packetAt (p.packet i) t
  have hS : S ≠ 0 := by
    let M := Matrix.of fun i k : Fin 4 => if p.color k = i then (1 : ℂ) else 0
    have h := (printedQuartic_tested_integral p w).tsum_eq
    have he (t : Position) : (Matrix.of fun i k : Fin 4 =>
        if p.color k = i then packetAt (p.packet k) t else 0) =
        M * Matrix.diagonal (fun k => packetAt (p.packet k) t) := by
      ext i k
      rw [Matrix.mul_diagonal]
      simp only [M, Matrix.of_apply]
      split_ifs <;> simp
    simp_rw [he, Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc, tsum_mul_left] at h
    exact fun hzero => hp (by simpa only [show (∑' t : Position, ∏ i, packetAt (p.packet i) t) =
      0 from hzero, mul_zero] using h.symm)
  have hn := (printedPreparedFresh_chargeFibre_hasSum_anchors w q rfl).tsum_eq
  simp_rw [tsum_mul_left, show ∀ (i : Fin 4) (t : Position),
    packetAt (q.packet i) (t - chartCellSite i 0) = packetAt (p.packet i) t from
      fun i t => freshUndoOffset_at (p.packet i) (chartCellSite i 0) t] at hn
  have hf : preparedParentSampledForestFibre D a 0 ![(0, 0), (w, z)] 1 q (GN.trivial 0) ≠ 0 := by
    change (∑ γ : Fin 4 → Fin 4, localQuartic 2 w 1 (preparedParentChargeProbe q γ)) ≠ 0
    rw [← hn]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast hw) (by norm_num)) hS
  have he := printedPreparedFresh_shellOne_fibre_factor D a w z q rfl
  intro h
  dsimp only at he
  rw [h] at he
  exact hf (by linear_combination he / 47)

end TiltedIsing.Impl.Reference.GMT17Printed
