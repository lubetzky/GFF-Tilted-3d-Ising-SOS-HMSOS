-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedSectorSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedSectorSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
import Mathlib.Tactic

/-! # Match the signed shell-one branch at one input valence vector -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The printed sum on one complete input valence vector, with physical
translations at inherited vertices and cell translations at fresh vertices. -/
@[expose] noncomputable def printedPreparedDegreePointSumOn {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ) (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (degree : Fin (r + 2) → ℕ) (q : Probe l (2 * (d + 1))) : ℂ :=
  let P (i : Fin (r + 2)) :=
    PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1) × Position
  let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
  ∑' p : ∀ i, P i,
    weight * printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) degree
      (fun u => (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)).2)
      (fun u => (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)).1)
      q ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).1.val.2.coefficient)
      (fun i => if (trees i).isLeft then chartCellDisplacement (p i).2 else (p i).2)

/-- The printed sum on one complete input valence vector, with physical
translations at inherited vertices and cell translations at fresh vertices. -/
@[expose] noncomputable def printedPreparedDegreePointSum {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ) (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (degree : Fin (r + 2) → ℕ) (q : Probe (j + 2) (2 * (d + 1))) : ℂ :=
  printedPreparedDegreePointSumOn D a s w z trees degree q

/-- The printed sum on one complete input valence vector, with physical
translations at inherited vertices and cell translations at fresh vertices. -/
@[expose] noncomputable def printedPreparedShellOneDegreePointSum {r d : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (trees : Fin (r + 2) → Unit ⊕ ShellTree 0)
    (degree : Fin (r + 2) → ℕ) (q : Probe 2 (2 * (d + 1))) : ℂ :=
  printedPreparedDegreePointSum D a (fun _ => (bareCoordinate a, 0)) w z trees degree q

/-- A finite menu of tested sectors can be commuted with its absolutely
summable placement series and the finite menu of input permutations. -/
private theorem finite_sum_rows_eq_of_pointwise {I J X : Type*} [Fintype I] [Fintype J]
    (F : I → J → X → ℂ) (G : X → ℂ)
    (hs : ∀ i σ, Summable (F i σ)) (h : ∀ σ x, ∑ i, F i σ x = G x) :
    (∑ i, ∑ σ, ∑' x, F i σ x) = (Fintype.card J : ℂ) * ∑' x, G x := by
  classical
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ, ∑' x, ∑ i, F i σ x :=
      Finset.sum_congr rfl fun σ _ => (Summable.tsum_finsetSum fun i _ => hs i σ).symm
    _ = _ := by simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On one valence vector the contraction of the sampled children is the
corresponding complete signed printed branch sum. The ordered child
averages contribute the incoming factorials, and the exterior test
contributes exactly the outgoing factorial. -/
theorem printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients_of_packet_le {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1))
    (hz : ‖KernelChart.z h‖ < 1) (hzh : KernelChart.z h = z)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S₀ : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    (degree : Fin (r + 2) → ℕ) (hjl : j + 1 ≤ l)
    (q : Probe l (2 * (d + 1))) :
    let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    (∑ S : PrintedPreparedBranchSector degree d,
      ((JetKernel.oneStepColorContraction g (r + 2) S.val L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
        printedPreparedDegreePointSumOn D a s w z trees degree q := by
  classical
  intro sectorFintype L g
  let A := PrintedPreparedBranchSector degree d
  let B (S : A) :=
    {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
      S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0}
  let (S : A) : Fintype (B S) := inferInstanceAs (Fintype
    {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
      S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0})
  let Perms := (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1)))
  let P (i : Fin (r + 2)) :=
    PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1) × Position
  let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
  let start (p : ∀ i, P i) (i : Fin (r + 2)) :=
    if (trees i).isLeft then chartCellDisplacement (p i).2 else (p i).2
  let leg (p : ∀ i, P i) (u : PlaneSlot degree) :=
    branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)
  let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
    printedFieldTranslate (start p u.1) (planeFieldAt (leg p u))
  let coeff (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
  let ins : ℂ := ((r + 2).factorial : ℂ)⁻¹
  let ext : ℂ := printedPreparedFibreFactor (2 * (d + 1))
  let count : ℂ := ∏ i, ((2 * (degree i + 1)).factorial : ℂ)
  let I := Σ S : A, Equiv.Perm (Fin S.val.external) × B S
  let atom (u : I) (σ : Perms) (p : ∀ i, P i) :=
    let τ := fun i => (σ i).symm
    let T := Equiv.sigmaCongrRight τ
    printedPreparedBranchOccurrenceRow D h u.1 τ u.2.1
      (u.2.2.val ∘ printedPreparedBranchSlots u.1 ∘ T.symm) (F p) q
  let point (u : I) (σ : Perms) (p : ∀ i, P i) :=
    (weight * coeff p) * ∑' v, atom u σ p v
  let print (p : ∀ i, P i) :=
    weight * printedPreparedPointForestRowOn (j := j + 1) D (KernelChart.z h) degree
      (fun u => (leg p u).2) (fun u => (leg p u).1) q (coeff p) (start p)
  have hL (i : Fin (r + 2)) : (L i).FiniteAt Q.κ Q.ρ Q.s := by
    rw [hκ]
    exact printedPreparedSampledChildKernel_finiteAt_zero D a j s
      hZ hD w z (trees i) Q.ρ Q.s
  have hc (S : A) (π : Equiv.Perm (Fin S.val.external)) (β : B S) :=
    printedPreparedMixed_sectorPacket_eq_signedPoints_of_coefficients_of_packet_le D a s hZ hD w z h hz trees hFull S π hjl q β.val β.property
  have hs (u : I) (σ : Perms) : Summable (point u σ) := by
    let X := Fin (u.1.val.pairs + u.1.val.pairs + u.1.val.external) → Fin 2 → ℤ
    let G (y : (∀ i, P i) × X) := (weight * coeff y.1) * atom u σ y.1 y.2
    have H : Summable G := ((hc u.1 u.2.1 u.2.2).1 σ).of_norm
    have HT := H.hasSum.prod_fiberwise (fun p => (H.prod_factor p).hasSum)
    refine HT.summable.congr fun p => ?_
    change (∑' v : X, (weight * coeff p) * atom u σ p v) =
      (weight * coeff p) * ∑' v : X, atom u σ p v
    exact tsum_mul_left
  have hpoint (σ : Perms) (p : ∀ i, P i) : (∑ u : I, point u σ p) = print p := by
    have H := printedPreparedPointForestRow_eq_datumChargeSums_of_packet_le D (Nat.succ_pos j)
      h hz degree (fun u => (leg p u).2) (fun u => (leg p u).1)
      (fun i => (σ i).symm) hjl q (coeff p) (start p)
    dsimp only at H
    unfold print
    rw [H]
    change (∑ u : Σ S : A, Equiv.Perm (Fin S.val.external) × B S, point u σ p) = _
    rw [sum_sigma_prod_complex]
    simp only [Finset.mul_sum, point, atom, F, mul_assoc]
    rfl
  have hcard : (Fintype.card Perms : ℂ) = count := by
    simp only [Perms, count, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  have hcount : count ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (2 * (degree i + 1)))
  have hcontract (S : A) :
      ((JetKernel.oneStepColorContraction g (r + 2) S.val L).smul ins).lowForm
          (2 * d) (preparedParentCellProbe D q) =
      (ext * ins * count⁻¹) * ∑ π : Equiv.Perm (Fin S.val.external),
        ∑ β : B S, ∑ σ : Perms, ∑' p, point ⟨S, π, β⟩ σ p := by
    let U := S.val
    let ψ (k : Fin U.external) := preparedParentCellProbe D q
      ((finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))) k)
    let row := printedPreparedBranchPacketRow g L U ψ
    have H := printedPreparedBranch_lowForm_eq_packetRows g Q S₀ L hL U
      S.property.2 (preparedParentCellProbe D q)
      (preparedParentCellProbe_summableFirst D (by omega) q)
    have hf : (∏ i, (((U.family.words i).length.factorial : ℕ) : ℂ)) = count := by
      simp only [count, U, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
    have he : ((JetKernel.oneStepColorContraction g (r + 2) U L).smul ins).lowForm
        (2 * d) (preparedParentCellProbe D q) =
        (ext * ins * count⁻¹) * ∑ π, (U.family.wickSign * (Equiv.Perm.sign π : ℂ)) *
          ∑' v, row π v := by
      have H' := H.2
      rw [hf] at H'
      simp only [ins, ext, printedPreparedFibreFactor, Nat.mul_add, Nat.mul_one] at H' ⊢
      rw [H']
      simp only [row, ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by ac_rfl
    rw [he]
    apply congrArg ((ext * ins * count⁻¹) * ·)
    refine Finset.sum_congr rfl fun π _ => ?_
    have hp := printedPreparedMixed_sectorPacket_tsum_eq_chargeRows D a s w z h trees S π q
      (H.1 π)
    change (∑' v, row π v) = ∑ β : B S, ∑' x : _ → Fin 2 → ℤ,
      row π (fun k => ((β.val k, JetMultiIndex.zero), (x k 0, x k 1))) at hp
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have ht := (hc S π β).2
    refine ht.trans ?_
    refine Finset.sum_congr rfl fun σ _ => tsum_congr fun p => ?_
    change (∑' v, (weight * coeff p) * atom ⟨S, π, β⟩ σ p v) =
      (weight * coeff p) * ∑' v, atom ⟨S, π, β⟩ σ p v
    exact tsum_mul_left
  have hsum := finite_sum_rows_eq_of_pointwise point print hs hpoint
  rw [hcard] at hsum
  have he : (∑ S : A, ∑ π : Equiv.Perm (Fin S.val.external), ∑ β : B S,
      ∑ σ : Perms, ∑' p, point ⟨S, π, β⟩ σ p) =
      count * ∑' p, print p := by
    have hf := sum_sigma_prod_complex
      (fun v : Σ S : A, Equiv.Perm (Fin S.val.external) × B S => ∑ σ, ∑' p, point v σ p)
    exact hf.symm.trans hsum
  change (∑ S : A, ((JetKernel.oneStepColorContraction g (r + 2) S.val L).smul ins).lowForm
    (2 * d) (preparedParentCellProbe D q)) = ext * _
  conv_lhs => arg 2; ext S; rw [hcontract S]
  rw [← Finset.mul_sum, he]
  have hnorm : (ext * ins * count⁻¹) * (count * ∑' p, print p) =
      ext * (ins * ∑' p, print p) := by
    rw [mul_assoc (ext * ins), ← mul_assoc count⁻¹, inv_mul_cancel₀ hcount, one_mul, mul_assoc ext]
  rw [hnorm]
  apply congrArg (ext * ·)
  rw [← tsum_mul_left]
  unfold printedPreparedDegreePointSumOn
  apply tsum_congr
  intro p
  rw [show ins * print p = weight * (ins * printedPreparedPointForestRowOn (j := j + 1) D (KernelChart.z h)
        degree (fun u => (leg p u).2) (fun u => (leg p u).1) q (coeff p) (start p)) by
    unfold print
    ac_rfl]
  rw [hzh]
  unfold printedPreparedPointForestRowOn
  simp only [mul_assoc]
  rfl

/-- On one valence vector the contraction of the sampled children is the
corresponding complete signed printed branch sum. The ordered child
averages contribute the incoming factorials, and the exterior test
contributes exactly the outgoing factorial. -/
theorem printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1))
    (hz : ‖KernelChart.z h‖ < 1) (hzh : KernelChart.z h = z)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S₀ : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    (degree : Fin (r + 2) → ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    (∑ S : PrintedPreparedBranchSector degree d,
      ((JetKernel.oneStepColorContraction g (r + 2) S.val L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
        printedPreparedDegreePointSum D a s w z trees degree q :=
  printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients_of_packet_le D a s hZ hD w z h hz hzh
    Q S₀ hκ trees hFull degree (Nat.le_succ _) q

/-- On one valence vector the contraction of the sampled children is the
corresponding complete signed printed branch sum. The ordered child
averages contribute the incoming factorials, and the exterior test
contributes exactly the outgoing factorial. -/
theorem printedPreparedShellOne_degreeLowForms_eq_printedPoints {r d : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (h : Hist 1)
    (hz : ‖KernelChart.z h‖ < 1) (hzh : KernelChart.z h = z)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S₀ : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree 0)
    (degree : Fin (r + 2) → ℕ) (q : Probe 2 (2 * (d + 1))) :
    let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a 0 s w z (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    (∑ S : PrintedPreparedBranchSector degree d,
      ((JetKernel.oneStepColorContraction g (r + 2) S.val L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
        printedPreparedShellOneDegreePointSum D a w z trees degree q := by
  intro sectorFintype s L g
  exact printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients D a s
    (by simp [s]) (by simp [s, dressingDefined]) w z h hz hzh Q S₀ hκ trees
    (fun i => printedPreparedSampledTopChild_fullCoefficient D a w z (trees i)) degree q

end TiltedIsing.Impl.Reference.GMT17Printed
