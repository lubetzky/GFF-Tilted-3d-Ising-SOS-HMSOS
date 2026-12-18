-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSecondBranchPrinted
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchPreparation
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBalancedFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchRawMass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlateau
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import Mathlib.Tactic

/-! # The prepared second positive-shell branching fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem receiving_lowForm_eq_zero_of_unbalanced (D : InfraredShellData) {l : ℕ}
    (K : JetKernel chartCellFermi) (d : ℕ) (q : Probe l (2 * (d + 1)))
    (h : ¬ InfraredBalancedLabels q.color) :
    K.lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
  let φ (i : Fin (2 * (d + 1))) := preparedParentCellPacket D (q.packet i) (q.color i)
  have hForm : K.lowForm (2 * d) (preparedParentCellProbe D q) =
      K.lowForm (2 * d) (jetLowSelectLabels q.color φ) := by
    simp only [φ, K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm,
      preparedParentCellProbe_select_value D q]
  rw [hForm, K.lowForm_selectLabels]
  have hK (m : Fin (2 * d + 2) → JetMultiIndex) (x : Fin (2 * d + 2) → Position) :
      K.value (2 * d + 2) (fun i => (q.color i, m i)) x = 0 :=
    K.support _ _ (fun hh => h hh.2.2) x
  simp only [hK, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

private theorem prepared_fibre_mass_of_pretrim {I : Type} (D : InfraredShellData)
    (j : ℕ) (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hpre : (∑' i, (wickJoinedReweight (K i) κ (infraredScale D j)).pretrimNorm κ b
      (infraredScale D j)) < ⊤) :
    ∃ k : ℝ, 0 < k ∧
      (∑' i, (printedPreparedReceivingRepresentative D (j + 1) (K i)).normAt k b
        (infraredScale D (j + 1))) < ⊤ := by
  obtain ⟨cap, hcap, H⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  let k := min κ cap
  have hk : 0 < k := lt_min hκ hcap
  obtain ⟨T, _, HT⟩ := H k hk (min_le_right _ _)
  let u := infraredScale D j
  let t := infraredScale D (j + 1)
  have hu : 0 < u := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let N (i : I) := (wickJoinedReweight (K i) k u).pretrimNorm k b u
  have hN : (∑' i, N i) < ⊤ :=
    (ENNReal.tsum_le_tsum fun i => joinedPretrim_mono (K i) hu.le (min_le_left _ _)).trans_lt hpre
  have hP (i : I) : (printedPreparedReceivingRepresentative D (j + 1) (K i)).normAt k b t ≤
      ENNReal.ofReal T * N i :=
    (wickNormAt_le_joinedNormAt _ k b t hk.le ht.le).trans
      ((HT b hb j (K i) ((ENNReal.le_tsum i).trans_lt hN)).2.1)
  refine ⟨k, hk, (ENNReal.tsum_le_tsum hP).trans_lt ?_⟩
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN

/-- At receiver three the actual normalized and subtracted addresses of
a branching tag have the signed printed prepared value in every tested
degree. Their sum and the sampled child agree on the entire closed
receiving plateau. The inherited children may themselves be branches. -/
theorem printedPreparedShellTwo_branch_prepared_hasSum_and_lowEquivalent (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r →
      (∀ l ≤ 2, |w l| < r ∧ |z l| ≤ 1 / 96) → |z 3| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 1),
      (∀ i (τ : ShellTree 0), trees i ≠ .inr (.inl τ)) →
      let R := printedPreparedReceivingRoots D a w z 1
      let s : ShellHistory 2 := fun i => (w i.val, z i.val)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let U := R.insert (preparedParentPrintedQuarticKernel D 2 (w 2))
      let O := U.contract g
      let τ : ShellTree 2 := .inr ⟨k, trees⟩
      let I := {v : O.Ix // printedPreparedOutputTree (printedPreparedShellTwoTree D a w z) v = .inr τ}
      let A (v : I) := printedPreparedReceivingRepresentative D 3
        ((O.term v.val).normalize (1 + (z 3 : ℂ)))
      (∀ (d : ℕ) (q : Probe 3 (2 * (d + 1))),
        HasSum (fun v : I => (A v).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 2, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 2 s 0 p).flatMap (prepareWord (z 3))) d γ))) ∧
      (JetKernel.tsum A).LowEquivalent (chartCellSamplingRadius D 3)
        (printedPreparedSampledChildKernel D a 2 s (w 3) (z 3) (.inr τ)) := by
  obtain ⟨rF, hrF, HF⟩ := printedPreparedShellTwo_branch_hasSum_printed_of_guardedPrefix D
  obtain ⟨κ, b, C, ε, c₁, cΓ, hκ, hb, hC, hε, _, hc₁, hcΓ, hreserve, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  let J := (c₁ / cΓ) * C
  have hJ : 0 < J := mul_pos (div_pos hc₁ hcΓ) hC
  let r := min rF (min ε (1 / (1 + J)))
  have hr : 0 < r := lt_min hrF (lt_min hε (by positivity))
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hp hz₃ k trees htrees R s g U O τ I A
  let W (l : ℕ) := if l ≤ 2 then w l else 0
  let Z (l : ℕ) := if l ≤ 2 then z l else 0
  have hw (l : ℕ) : |W l| ≤ r := by
    by_cases hl : l ≤ 2
    · simpa only [W, ite_eq_left hl] using (hp l hl).1.le
    · simpa only [W, ite_eq_right hl, abs_zero] using hr.le
  have hz (l : ℕ) : |Z l| ≤ 1 / 96 := by
    by_cases hl : l ≤ 2
    · simpa only [Z, ite_eq_left hl] using (hp l hl).2
    · simp only [Z, ite_eq_right hl, abs_zero]
      norm_num
  have hs : (fun i : Fin 3 => (W i.val, Z i.val)) = s := by
    funext i
    have hi : i.val ≤ 2 := by omega
    simp only [W, Z, s, ite_eq_left hi]
  have hR : printedPreparedReceivingRoots D a W Z 1 = R :=
    printedPreparedReceivingRoots_congr_prefix D a 1
      (fun _ h => ite_eq_left (by omega)) (fun _ h => ite_eq_left h)
  have hW : W 2 = w 2 := ite_eq_left le_rfl
  have hzero : Z 0 = 0 := by simpa [Z] using hz₀
  have H := HM r hr.le ((min_le_right _ _).trans (min_le_left _ _)) a W Z ha.le hzero hw hz 1
  have hMass := H.1
  change (∑' i, wickJoinedNormAt (((printedPreparedReceivingRoots D a W Z 1).insert
    (preparedParentPrintedQuarticKernel D 2 (W 2))).term i) κ b (infraredScale D 2)) ≤
      ENNReal.ofReal (C * r) at hMass
  rw [hR, hW] at hMass
  obtain ⟨S⟩ := H.2.2.1
  change JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory (fun i : Fin 3 => (W i, Z i))))
    (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D 2) c₁ cΓ at S
  rw [hs] at S
  have hsmall : (c₁ / cΓ) * (C * r) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + J)).mp
      ((min_le_right rF (min ε (1 / (1 + J)))).trans (min_le_right _ _))
    rw [← mul_assoc]
    change J * r ≤ 1
    nlinarith only [h, hr.le]
  let ζ : ℂ := 1 + (z 3 : ℂ)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz₃
  have hnζ : ζ ≠ 0 := by
    intro he
    norm_num [he] at hζ
  obtain ⟨hPre, hRawMass⟩ := printedPreparedBranch_rawReceivingMass_of_joinedMass D 2 R
    (preparedParentPrintedQuarticKernel D 2 (w 2)) g S hκ.le (zero_lt_one.trans_le hb) ζ hnζ hζ
    (hreserve ζ hζ) (mul_nonneg hC.le hr.le) hsmall hMass (printedPreparedShellTwoTree D a w z) trees
  let K (v : I) := (O.term v.val).normalize ζ
  have hpre : (∑' v : I, (wickJoinedReweight (K v) κ (infraredScale D 2)).pretrimNorm κ b
      (infraredScale D 2)) < ⊤ := hPre
  have hnorm : (∑' v : I, (K v).normAt κ b (infraredScale D 3)) < ⊤ := hRawMass
  have hbound (i : Fin 3) : ‖((s i).2 : ℂ)‖ ≤ 1 / 96 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hp i (by omega)).2
  have hZ (i : Fin 3) : 1 + (s i).2 ≠ 0 := by
    have hi := hbound i
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    intro he
    rw [show (s i).2 = -1 by linarith only [he]] at hi
    norm_num at hi
  have hD (i : Fin 3) : dressingDefined i.val (s i).2 := by
    intro p _ he
    have hi := chartDressing_norm_lower ((hbound i).trans (by norm_num)) i.val p
    have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val p : ℂ) = 0 := by exact_mod_cast he
    rw [hc, norm_zero] at hi
    norm_num at hi
  have hlast : ‖((s (Fin.last 2)).2 : ℂ)‖ < 1 := (hbound _).trans_lt (by norm_num)
  have hraw := HF a w z hw₀ hz₀ (ha.trans_le (min_le_left _ _))
    (fun l hl => ⟨((hp l hl).1.trans_le (min_le_left _ _)), (hp l hl).2⟩) trees htrees
  have hprepared := printedPreparedReceiving_hasSum_of_rawFibre D a (z 3) s τ hZ hD hlast
    (fun v : I => O.term v.val) hκ hb hpre hnorm hraw
  refine ⟨hprepared, ?_⟩
  obtain ⟨κ', hκ', hmass⟩ := prepared_fibre_mass_of_pretrim D 2 K hκ hb hpre
  let t := infraredScale D 3
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let L := printedPreparedSampledChildKernel D a 2 s (w 3) (z 3) (.inr τ)
  have hL : L.FiniteAt 0 b t := printedPreparedSampledChildKernel_finiteAt_zero D a 2 s hZ hD
    (w 3) (z 3) (.inr τ) b t
  apply printedPrepared_chartFibre_lowEquivalent_of_probeHasSum D (by decide) A L
    hκ'.le (zero_lt_one.trans_le hb) ht hmass hL
  intro d q
  by_cases hq : InfraredBalancedLabels q.color
  · rw [printedPreparedSampledInherited_lowForm_eq_printedFibre_of_balanced D a s hZ hD τ
      (w 3) (z 3) d q hq]
    exact hprepared d q
  · simp only [receiving_lowForm_eq_zero_of_unbalanced D _ d q hq]
    exact hasSum_zero

end TiltedIsing.Impl.Reference.GMT17Printed
