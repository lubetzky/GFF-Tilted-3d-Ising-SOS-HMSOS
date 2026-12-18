-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadraticStencil
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketSupport
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # The quadratic subtraction tested on positive-shell packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

private abbrev treeQuadraticSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def treeQuadraticSwapProbe {l : ℕ} (q : Probe l 2) : Probe l 2 :=
  ⟨q.color ∘ treeQuadraticSwap, q.packet ∘ treeQuadraticSwap⟩

private noncomputable def sineDensity (α : Fin 2 → Fin 4) (f : Fin 4 → Momentum → ℂ)
    (p : FreeMomenta 1) : ℂ :=
  positionCharacter (p 0) (chartCellSite (α 1) 0 - chartCellSite (α 0) 0) *
    ∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
      printedQuadraticSineJet (f c) (p 0)

private theorem sineDensity_pairing_swap {l : ℕ} (q : Probe l 2) (f : Fin 4 → Momentum → ℂ) :
    conservingPairing (treeQuadraticSwapProbe q) (sineDensity (treeQuadraticSwapProbe q).color f) =
      -conservingPairing q (sineDensity q.color f) := by
  unfold conservingPairing
  rw [← mul_neg, ← integral_neg]
  congr 1
  rw [← integral_neg_eq_self
    (fun p => sineDensity (treeQuadraticSwapProbe q).color f p *
      conservingWeight (treeQuadraticSwapProbe q) p) volume]
  apply integral_congr_ae
  filter_upwards with p
  have hχ : positionCharacter (-p 0) (chartCellSite (q.color 0) 0 - chartCellSite (q.color 1) 0) =
      positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) := by
    simp only [char_sub_position, neg_neg, mul_comm]
  have hW : conservingWeight (treeQuadraticSwapProbe q) (-p) = conservingWeight q p := by
    simp [conservingWeight, Fin.prod_univ_two, quadratic_conserving_tuple, treeQuadraticSwapProbe, mul_comm]
  rw [hW]
  simp only [sineDensity, treeQuadraticSwapProbe, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Pi.neg_apply, hχ, printedQuadraticSineJet, Prod.fst_neg, Prod.snd_neg,
    Real.sin_neg, Complex.ofReal_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib,
    neg_mul, mul_comm (chartMajoranaInverseEntry _ (q.color 1))]

private theorem stencil_kind_zero (D : InfraredShellData) {l : ℕ}
    (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) (q : Probe l 2)
    (h : ∀ w : Fin 2, q.color ≠ jetQuadraticLabels w ∧
      q.color ≠ jetQuadraticLabels w ∘ treeQuadraticSwap) :
    (preparedParentPrintedQuadraticStencil D l c v).lowForm 0 (preparedParentCellProbe D q) = 0 := by
  have hz (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
      (preparedParentPrintedQuadraticStencil D l c v).value 2 (fun i => (q.color i, m i)) x = 0 := by
    unfold preparedParentPrintedQuadraticStencil preparedParentQuadraticRow
    change jetAntisymmetrize _ 2 (fun i => (q.color i, m i)) x = 0
    unfold jetAntisymmetrize
    have hcases : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = treeQuadraticSwap := by decide
    have hs (π : Equiv.Perm (Fin 2)) (w : Fin 2) :
        (fun i => (q.color i, m i)) ∘ π ≠ jetQuadraticWord w JetMultiIndex.zero := by
      intro hπ
      have hc : q.color = jetQuadraticLabels w ∘ π.symm := by
        funext i
        have hh := congrArg Prod.fst (congrFun hπ (π.symm i))
        have hv (j : Fin 2) : (jetQuadraticWord w JetMultiIndex.zero j).1 = jetQuadraticLabels w j := by
          fin_cases j <;> rfl
        simpa only [Function.comp_apply, π.apply_symm_apply, hv] using hh
      rcases hcases π with rfl | rfl
      · exact (h w).1 hc
      · exact (h w).2 (by simpa [treeQuadraticSwap] using hc)
    simp only [jetRestoreRelative]
    simp [hs]
  let K := preparedParentPrintedQuadraticStencil D l c v
  let φ (i : Fin 2) := preparedParentCellPacket D (q.packet i) (q.color i)
  have hForm : K.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (jetLowSelectLabels q.color φ) := by
    simp only [φ, K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm,
      preparedParentCellProbe_select_value D q]
  change K.lowForm 0 (preparedParentCellProbe D q) = _
  rw [hForm, K.lowForm_selectLabels]
  simp [K, hz]

private theorem folded_positive_packet_mem (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    {p : Momentum} (hp : p ∈ allowedModes l) :
    momentumNorm (p.1 + p.2, p.1 - p.2) ≤ chartCellSamplingRadius D l := by
  have hfold : chartCellMomentum (p.1 + p.2, p.1 - p.2) = p := by
    apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  have hn := active_packet_norm hl hp
  have hneg : momentumNorm (-p) = momentumNorm p := by simp [momentumNorm]
  rw [chartCellMomentum_norm, hfold, hneg, preparedParent_samplingRadius_eq_folded D hl, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg 2)

private theorem stencil_ordered_pairing (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ)
    (f : Fin 4 → Momentum → ℂ) (ζ : ℂ) (w : Fin 2) (q : Probe l 2)
    (hc : q.color = jetQuadraticLabels w)
    (hJ : (preparedParentPrintedQuadraticStencil D l c v).FiniteAt κ b (infraredScale D l))
    (hbox : ∀ p : Momentum, momentumNorm p ≤ chartCellSamplingRadius D l →
      (preparedParentPrintedQuadraticStencil D l c v).symbol 1 (jetQuadraticLabels w) (fun _ => p) =
        Complex.exp (((chartCellMomentum p).1 : ℂ) * Complex.I) *
        ((2 * ζ) * ∑ i : Fin 4,
          (chartMajoranaInverseEntry i (jetBlackLabel w) * chartMajoranaInverseEntry i (jetWhiteLabel w)) *
            printedQuadraticSineJet (f i) (chartCellMomentum p))) :
    (preparedParentPrintedQuadraticStencil D l c v).lowForm 0 (preparedParentCellProbe D q) =
      (printedPreparedFibreFactor 2 * ζ) * conservingPairing q (sineDensity q.color f) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, l = j + 1 := ⟨l - 1, by omega⟩
  let l := j + 1
  let J := preparedParentPrintedQuadraticStencil D l c v
  have ht : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  have hjet (m : Fin 2 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 2 → Position) :
      J.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0 := by
    dsimp only [J, preparedParentPrintedQuadraticStencil]
    rw [preparedParentQuadraticRow_value, ite_eq_right hm]
  let T : Probe l 2 := ⟨fun _ => 0, q.packet⟩
  have hT := preparedParent_quadratic_lowForm_eq_torusPairing D hl J w hjet
    (hJ.pinned_summable hκ hb ht 0 (jetQuadraticWord w JetMultiIndex.zero)) q hc
  change _ = torusPairing T _ at hT
  rw [hT, preparedParent_diagonal_torusPairing_eq_conservingPairing T 0 rfl]
  change conservingPairing q (preparedParentQuadraticDensity J w ∘ conservingMomenta) = _
  unfold conservingPairing
  rw [mul_left_comm (printedPreparedFibreFactor 2 * ζ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p 0 ∈ allowedModes l
  · let p' : Momentum := ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2)
    have hfold : chartCellMomentum p' = p 0 := by
      apply Prod.ext <;> dsimp [p', chartCellMomentum] <;> ring
    have hsite : chartCellSite (jetWhiteLabel w) 0 - chartCellSite (jetBlackLabel w) 0 = e₁ := by
      fin_cases w <;> rfl
    rw [Function.comp_apply, quadratic_conserving_tuple, ← hfold,
      preparedParentQuadraticDensity_conserving J w p' hjet,
      hbox p' (folded_positive_packet_mem D hl hp)]
    simp only [sineDensity, hc, ← hfold, jetQuadraticLabels, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsite, positionCharacter, e₁, Int.cast_one, Int.cast_zero, mul_zero, mul_one, add_zero]
    ring
  · have hz : (q.packet 1).density (p 0) = 0 := by
      by_contra hh
      exact hp ((q.packet 1).supported hh)
    simp [conservingWeight, Fin.prod_univ_two, show conservingMomenta p 1 = p 0 by rfl, hz]

/-- The aggregate chart stencil and the signed physical subtraction have
the same pairing on every balanced quadratic packet at the receiver. -/
theorem printedPreparedTree_quadraticStencil_pairing_of_raw (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (K : JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hK : K.FiniteAt κ b (infraredScale D (j + 1)))
    (hform : ∀ q : Probe (j + 1) 2,
      K.lowForm 0 (preparedParentCellProbe D q) = rescaleEven z 0 *
        (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          torusPairing (preparedParentChargeProbe q γ) (printedPreparedTreeQuadraticSymbol a j s τ γ)))
    (q : Probe (j + 1) 2) (hq : InfraredBalancedLabels q.color) :
    let t := infraredScale D (j + 1)
    let v := K.localReadout t
    let J := preparedParentPrintedQuadraticStencil D (j + 1) (fun w => (t : ℂ) * v.nu w) v.slope
    J.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (preparedParentCellProbe D q) -
        printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 0 γ) := by
  intro t v J
  let F := printedPreparedTreeQuadraticSymbol a j s τ
  let f (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p, p]
  let ζ := rescaleEven z 0
  let β := printedPreparedFibreFactor 2
  obtain ⟨cap, hcap, hfinite⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  have hJ : J.FiniteAt cap 1 t := hfinite D (j + 1) cap 1 hcap.le le_rfl _ _
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hordered (w : Fin 2) (Q : Probe (j + 1) 2) (hc : Q.color = jetQuadraticLabels w) :
      J.lowForm 0 (preparedParentCellProbe D Q) =
        (β * ζ) * conservingPairing Q (sineDensity Q.color f) := by
    apply stencil_ordered_pairing D (by omega) hcap.le zero_lt_one _ _ _ _ w Q hc hJ
    intro p hp
    rw [printedPreparedTree_quadraticStencil_symbol_of_raw D a z j s τ hZ hD K w p hp
      (fun m => hK.pinned_summable hκ hb ht 0 (fun i => (jetQuadraticLabels w i, m i)))
      (fun Q _ => hform Q)]
    congr 1
    let d (c : Fin 4) := chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)
    have hd (c : Fin 4) := (printedPreparedTreeQuadraticSymbol_sineJet a j s τ hZ hD c).1
    have hx : Differentiable ℝ (fun y : ℝ => (y, (0 : ℝ))) := by fun_prop
    have hy : Differentiable ℝ (fun y : ℝ => ((0 : ℝ), y)) := by fun_prop
    have hdf (c : Fin 4) : DifferentiableAt ℝ (fun y : ℝ => f c (y, 0)) 0 ∧
        DifferentiableAt ℝ (fun y : ℝ => f c (0, y)) 0 :=
      ⟨((hd c).comp hx).differentiableAt, ((hd c).comp hy).differentiableAt⟩
    have hsum : Differentiable ℝ (fun p => ∑ c, d c * f c p) :=
      Differentiable.fun_sum (fun c _ => (hd c).const_mul (d c))
    change printedQuadraticSineJet (fun p => (2 * ζ) * ∑ c, d c * f c p) (chartCellMomentum p) = _
    rw [quadraticSineJet_mul _ _ ⟨(hsum.comp hx).differentiableAt, (hsum.comp hy).differentiableAt⟩,
      quadraticSineJet_sum Finset.univ _ (fun c _ => ⟨(hdf c).1.const_mul _, (hdf c).2.const_mul _⟩)]
    exact congrArg ((2 * ζ) * ·)
      (Finset.sum_congr rfl fun c _ => quadraticSineJet_mul _ _ (hdf c) _)
  have hpair : J.lowForm 0 (preparedParentCellProbe D q) =
      (β * ζ) * conservingPairing q (sineDensity q.color f) := by
    by_cases ho : ∃ w, q.color = jetQuadraticLabels w
    · obtain ⟨w, hw⟩ := ho
      exact hordered w q hw
    by_cases hr : ∃ w, q.color = jetQuadraticLabels w ∘ treeQuadraticSwap
    · obtain ⟨w, hw⟩ := hr
      have hc : (treeQuadraticSwapProbe q).color = jetQuadraticLabels w := by
        funext i
        change q.color (treeQuadraticSwap i) = _
        rw [hw]
        simp [treeQuadraticSwap]
      have h := hordered w (treeQuadraticSwapProbe q) hc
      rw [show preparedParentCellProbe D (treeQuadraticSwapProbe q) =
        (fun i => preparedParentCellProbe D q (treeQuadraticSwap i)) from rfl,
        J.lowForm_permute, sineDensity_pairing_swap] at h
      have hsign : (Equiv.Perm.sign treeQuadraticSwap : ℂ) = -1 := by simp [treeQuadraticSwap]
      rw [hsign] at h
      linear_combination -h
    have hf : infraredLabelFlavor (q.color 0) ≠ infraredLabelFlavor (q.color 1) := by
      intro he
      have hn : ¬ jetCrossQuadratic (fun i => (q.color i, JetMultiIndex.zero)) := by
        intro hh
        apply hh.2
        intro i k
        fin_cases i <;> fin_cases k
        · rfl
        · exact he
        · exact he.symm
        · rfl
      rcases jetQuadratic_balanced_not_cross_cases q.color hq hn with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ho ⟨w, hw⟩
      · apply hr
        refine ⟨w, hw.trans ?_⟩
        funext i
        fin_cases i <;> rfl
    rw [stencil_kind_zero D _ _ q (fun w => ⟨fun hw => ho ⟨w, hw⟩, fun hw => hr ⟨w, hw⟩⟩)]
    simp [sineDensity, quadraticInverse_mul_eq_zero_of_cross q.color hf, conservingPairing]
  have hs := treeQuadratic_subtraction_pairing a z j s τ hZ hD q
  change ζ * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
    (∑ γ, torusPairing (preparedParentChargeProbe q γ)
      (printedPreparedTreePreparedQuadraticSymbol a z j s τ γ)) =
    ζ * conservingPairing q (sineDensity q.color f) at hs
  have hp (γ : Fin 2 → Fin 4) :
      (∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 0 γ)) =
        torusPairing (preparedParentChargeProbe q γ)
          (printedPreparedTreePreparedQuadraticSymbol a z j s τ γ) := by
    exact printedPreparedTreePreparedQuadraticSymbol_pairing a z j s τ hZ hD
      (preparedParentChargeProbe q γ)
  simp only [hp]
  rw [hpair, hform]
  dsimp only [β, ζ, F] at hs ⊢
  linear_combination -(printedPreparedFibreFactor 2) * hs

end TiltedIsing.Impl.Reference.GMT17Printed
