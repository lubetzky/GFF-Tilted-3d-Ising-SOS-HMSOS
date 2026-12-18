-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalStep
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import Mathlib.Tactic

/-! # Charge balance in the printed scalar readout -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- Keep the site offset of the folded probe while selecting a single
diagonal Majorana color, without its change-of-basis coefficient. -/
noncomputable def printedQuadraticOffsetProbe {l : ℕ} (q : Probe l 2) (c : Fin 4) : Probe l 2 where
  color := fun _ => c
  packet i :=
    { density := fun p => positionCharacter p (chartCellSite (q.color i) 0) * (q.packet i).density p
      smooth := by
        have hp : ContDiff ℝ ∞ (fun p : Momentum => positionCharacter p (chartCellSite (q.color i) 0)) := by
          unfold positionCharacter
          apply ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
          exact (Complex.ofRealCLM.contDiff.comp
            ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))).mul contDiff_const
        exact hp.mul (q.packet i).smooth
      supported := fun p hp => (q.packet i).supported (right_ne_zero_of_mul hp) }

private theorem printedQuadratic_mixed_of_step {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (q : Probe (j + 2) 2) (hq : q.color 0 ≠ q.color 1) : V 0 q = 0 := by
  have h (τ : GN (j + 1) 0) : Functional.treeValue a (j + 1) s 0 τ q = 0 := by
    rcases τ with (h | τ)
    · exact (by decide : (0 : ℕ) ≠ 1) h.down |>.elim
    · unfold Functional.treeValue
      simp_rw [mixed_inner_torusPairing_zero (j + 1) q hq, tsum_zero]
  simpa only [h, tsum_zero] using (hV.2 0 q).tsum_eq.symm

private theorem printedQuadratic_diagonalCharge_of_step {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (q : Probe (j + 2) 2) (c : Fin 4) :
    V 0 (preparedParentChargeProbe q (fun _ => c)) =
      (∏ i, chartMajoranaInverseEntry c (q.color i)) * V 0 (printedQuadraticOffsetProbe q c) := by
  let Q := preparedParentChargeProbe q (fun _ => c)
  let P := printedQuadraticOffsetProbe q c
  have hPair (F : (Fin 2 → Momentum) → ℂ) :
      torusPairing Q F = (∏ i, chartMajoranaInverseEntry c (q.color i)) * torusPairing P F := by
    let k (p : FreeMomenta 1) := torusConservingMomenta P.color p
    let C := ∏ i, chartMajoranaInverseEntry c (q.color i)
    have he (p : FreeMomenta 1) :
        F (k p) * (∏ i, (Q.packet i).density (k p i)) =
          C * (F (k p) * ∏ i, (P.packet i).density (k p i)) := by
      have hc (i : Fin 2) : (Q.packet i).density (k p i) =
          chartMajoranaInverseEntry c (q.color i) * (P.packet i).density (k p i) := rfl
      simp only [hc, Finset.prod_mul_distrib, C]
      ring
    unfold torusPairing
    change _ * (∫ p, F (k p) * ∏ i, (Q.packet i).density (k p i)) = _
    simp_rw [he, integral_const_mul]
    change _ * (C * _) = C * (_ * _)
    ring
  apply (hV.2 0 Q).unique
  apply ((hV.2 0 P).mul_left _).congr_fun
  intro τ
  rcases τ with (h | τ)
  · exact (by decide : (0 : ℕ) ≠ 1) h.down |>.elim
  · unfold Functional.treeValue
    simp_rw [show Q.color = P.color from rfl, hPair, tsum_mul_left]

private theorem printedQuadraticCharge_sum_of_step {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (q : Probe (j + 2) 2) :
    (∑ γ : Fin 2 → Fin 4, V 0 (preparedParentChargeProbe q γ)) =
      ∑ c : Fin 4, (∏ i, chartMajoranaInverseEntry c (q.color i)) *
        V 0 (printedQuadraticOffsetProbe q c) := by
  classical
  let W (γ : Fin 2 → Fin 4) := V 0 (preparedParentChargeProbe q γ)
  let e : Fin 4 ≃ {γ : Fin 2 → Fin 4 // γ 0 = γ 1} :=
    ⟨fun c => ⟨fun _ => c, rfl⟩, fun γ => γ.val 0, fun _ => rfl,
      fun γ => Subtype.ext (funext fun i => by fin_cases i <;> simp [γ.property])⟩
  change (∑ γ, W γ) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : Fin 2 → Fin 4 => γ 0 = γ 1) W]
  have hz : (∑ γ ∈ Finset.univ.filter (fun γ : Fin 2 → Fin 4 => ¬γ 0 = γ 1), W γ) = 0 :=
    Finset.sum_eq_zero fun γ hγ => printedQuadratic_mixed_of_step hV _
      (Finset.mem_filter.mp hγ).2
  rw [hz, add_zero]
  have hh : (∑ γ ∈ Finset.univ.filter (fun γ : Fin 2 → Fin 4 => γ 0 = γ 1), W γ) =
      ∑ γ : {γ : Fin 2 → Fin 4 // γ 0 = γ 1}, W γ.val :=
    Finset.sum_subtype _ (by simp) _
  rw [hh, ← e.sum_comp]
  exact Finset.sum_congr rfl fun c _ => printedQuadratic_diagonalCharge_of_step hV q c

private theorem printedQuadraticOffsetProbe_zero {j : ℕ} (q : Probe j 2)
    (h : q.color = fun _ => 0) (c : Fin 4) :
    printedQuadraticOffsetProbe q c = ⟨fun _ => c, q.packet⟩ := by
  have hpacket (P Q : Packet j) (h : P.density = Q.density) : P = Q := by
    cases P
    cases Q
    cases h
    rfl
  have hp : (printedQuadraticOffsetProbe q c).packet = q.packet := by
    funext i
    apply hpacket
    have hsite : chartCellSite (q.color i) 0 = 0 := by rw [h]; rfl
    funext p
    simp [printedQuadraticOffsetProbe, hsite, positionCharacter]
  change (⟨fun _ => c, (printedQuadraticOffsetProbe q c).packet⟩ : Probe j 2) = _
  rw [hp]

/-- The all-black sector of the chart is zero by charge balance.
For the printed step, the inverse Majorana coefficients of that sector
therefore identify the two diagonal Majorana tests of the same chirality.
In the black–white sector the two tests add with the white offset retained. -/
theorem printedQuadratic_eq_cellChargeForm_of_step (D : InfraredShellData) {a : ℝ}
    {j : ℕ} {s : ShellHistory (j + 1)} {V : Action (j + 2)}
    (hV : Functional.Step a (j + 1) s V) (K : JetKernel chartCellFermi)
    (hform : ∀ q : Probe (j + 2) 2, K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, V 0 (preparedParentChargeProbe q γ))
    (q : Probe (j + 2) 2) (hq : q.color = jetQuadraticLabels 0) :
    K.lowForm 0 (preparedParentCellProbe D q) =
      V 0 (printedQuadraticOffsetProbe q 0) / 4 := by
  have hs (p : Fin 2 → Packet (j + 2)) :
      V 0 ⟨fun _ => 2, p⟩ = V 0 ⟨fun _ => 0, p⟩ := by
    let Q : Probe (j + 2) 2 := ⟨fun _ => 0, p⟩
    have hK : K.lowForm 0 (preparedParentCellProbe D Q) = 0 := by
      let ψ (i : Fin 2) := preparedParentCellPacket D (Q.packet i) (Q.color i)
      have hform' : K.lowForm 0 (preparedParentCellProbe D Q) =
          K.lowForm 0 (jetLowSelectLabels Q.color ψ) := by
        simp only [K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm, preparedParentCellProbe_select_value D Q, ψ]
      rw [hform', JetKernel.lowForm_selectLabels]
      have hv (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
          K.value 2 (fun i => (Q.color i, m i)) x = 0 :=
        K.support _ _ (by simp [Q, InfraredBalancedLabels]) x
      simp [hv]
    rw [hform, printedQuadraticCharge_sum_of_step hV, Fin.sum_univ_four] at hK
    simp only [printedQuadraticOffsetProbe_zero Q rfl, Fin.prod_univ_two] at hK
    norm_num [Q, printedPreparedFibreFactor_two, chartMajoranaInverseEntry, chartMajoranaEntry,
      infraredLabelFlavor, Complex.star_def, Complex.I_mul_I, Complex.I_sq] at hK
    have hI : (-Complex.I / 2) * (-Complex.I / 2) = -1 / 4 := by
      ring_nf
      norm_num [Complex.I_sq]
    rw [hI] at hK
    linear_combination -4 * hK
  rw [hform, printedQuadraticCharge_sum_of_step hV, Fin.sum_univ_four]
  have he : V 0 (printedQuadraticOffsetProbe q 2) = V 0 (printedQuadraticOffsetProbe q 0) :=
    hs ((printedQuadraticOffsetProbe q 0).packet)
  rw [he]
  simp only [Fin.prod_univ_two, hq]
  norm_num [printedPreparedFibreFactor_two, chartMajoranaInverseEntry, chartMajoranaEntry,
    jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Complex.star_def,
    Complex.I_mul_I, Complex.I_sq]
  ring_nf
  norm_num [Complex.I_sq]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
