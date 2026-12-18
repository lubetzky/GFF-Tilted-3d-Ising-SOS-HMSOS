-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledForest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBlockSwap
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # The degree support of two fresh quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann

private theorem binaryCumulant_zero_of_no_pairs {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 2) (q + q + n)) (hq : q = 0)
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C = 0 := by
  subst q
  have hc : gaussianReplicaConnectedMoment
      (fun i => a.owner (Fin.castAdd n (Fin.castAdd 0 i)))
      (fun i => a.owner (Fin.castAdd n (Fin.natAdd 0 i))) C = 0 :=
    gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex _ _ C 0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [renormalizedVertexCumulant, a.physical_cumulant id id (renormalizedExternalVectors n) C heven,
    Matrix.submatrix_id_id, hc, mul_zero, zero_smul, map_zero]

/-- A canonical colour datum for two fresh quartics can only contribute
with two quartic inputs and a positive number of fast pairs. All
nonconstant output degrees outside two, four and six therefore vanish
in every position and label, before any norm or placement sum. -/
theorem printedPreparedFreshBinary_value_zero_of_wrong_degree
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : Fin 2 → ℂ)
    (A : JetKernelOneStepColorDatum 2)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position)
    (hn : (∃ i, A.degree i ≠ 2) ∨ (n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 6)) :
    (JetKernel.oneStepColorContraction ((chartTwoStartUnitCandidate D).pair h) 2 A
      (fun i => preparedParentPrintedQuarticKernel D j (w i))).value n α x = 0 := by
  let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
  let K (i : Fin 2) := preparedParentPrintedQuarticKernel D j (w i)
  by_cases he : n = A.external
  swap
  · change (JetKernel.oneStepColorContraction g 2 A K).value n α x = 0
    unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    change (if h : n = A.external then _ else 0) = 0
    exact dite_eq_right he
  subst n
  change (JetKernel.oneStepColorContraction g 2 A K).value A.external α x = 0
  rw [JetKernel.oneStepColorContraction_value g 2 A K α x]
  by_cases hd : ∃ i, A.degree i ≠ 2
  · obtain ⟨i, hi⟩ := hd
    have hlen : (A.family.words i).length ≠ 4 := by rw [A.length]; omega
    have hz (y) : jetKernelOneStepInputProduct A.family
        (jetKernelOneStepMaskedInput A.family A.mask K) y = 0 := by
      unfold jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold jetKernelOneStepMaskedInput
      split
      · exact freshQuartic_degree D j (w i) _ _ _ hlen
      · rfl
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hz]
  · push Not at hd
    have hcount := A.total_degree
    simp only [hd, Fin.sum_univ_two] at hcount
    have hmin := A.nonconstant
    change 2 ≤ A.external at hmin
    have hq : A.pairs = 0 := by
      rcases hn with h | ⟨h₂, h₄, h₆⟩
      · obtain ⟨i, hi⟩ := h
        exact (hi (hd i)).elim
      · omega
    have hz (C : Matrix (Fin A.pairs) (Fin A.pairs) ℂ) :
        renormalizedVertexCumulant A.family C = 0 :=
      binaryCumulant_zero_of_no_pairs A.family hq (fun i => (A.length i).symm ▸ A.even i) C
    have hh (b : Fin A.external → JetLeg) (y : Fin A.external → Position) :
        jetKernelOneStepContraction A.family g.value
          (jetKernelOneStepMaskedInput A.family A.mask K) b y = 0 := by
      unfold jetKernelOneStepContraction
      trans ∑' _ : Fin (A.pairs + A.pairs) → JetLeg × Position, (0 : ℂ)
      · apply tsum_congr
        intro z
        exact mul_eq_zero_of_right _ (hz (jetKernelOneStepCovariance g.value z))
      · exact tsum_zero
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro π _
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (hh (α ∘ π) (x ∘ π)))

private theorem freshBinary_sampledSymbol_eq_zero (D : InfraredShellData)
    {j d : ℕ} (hd : 3 ≤ d) (h : Hist j) (w : Fin 2 → ℝ) (t : Fin 2 → Position)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    preparedParentSampledForestSymbol D h (fun i => localWord (w i) (t i)) c k = 0 := by
  classical
  unfold preparedParentSampledForestSymbol
  dsimp only
  simp only [one_ne_zero, ite_false, zero_add]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro e _
  apply mul_eq_zero_of_left
  let d' (i : Fin 2) := ((localWord (w i) (t i)).get (v i)).1
  let A : PlaneWickDatum 2 d := ⟨d', e, fun _ => (0, 0)⟩
  have hdeg (i : Fin 2) : d' i = 1 := by
    have he : v i = ⟨0, by simp [localWord]⟩ := Fin.ext (by
      have hi := (v i).isLt
      change (v i).val < 1 at hi
      change (v i).val = 0
      omega)
    unfold d'
    rw [he]
    rfl
  have hslots : (planeSlots A.degree).length = 8 := by
    rw [show A.degree = fun _ => 1 from funext hdeg]
    rfl
  have hlen := barePrinted_slotLength A
  rw [hslots] at hlen
  have hempty : (planeInternalSlots A).isEmpty = true :=
    List.isEmpty_iff_length_eq_zero.mpr (by omega)
  change preparedParentSampledFastWeight D h A α _ = 0
  unfold preparedParentSampledFastWeight
  rw [ite_eq_left hempty]

/-- At the actual tag with two fresh children, the complete tested fibre
agrees with the printed fibre in every even degree above six. At degree
eight the retained complement is empty, so the two-child connected
term vanishes on both sides. -/
theorem printedPreparedOutputTree_freshBinary_hasSum_of_high_degree
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (d : ℕ) (hd : 3 ≤ d) (q : Probe (j + 2) (2 * (d + 1))) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let O := (R.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    let τ : ShellTree (j + 1) := .inr ⟨0, fun _ => .inl ()⟩
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr τ} =>
      (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a j s d q (.inr τ)) := by
  intro K O τ
  have hPrinted : preparedParentSampledForestFibre D a j s d q (.inr τ) = 0 := by
    unfold preparedParentSampledForestFibre
    apply Finset.sum_eq_zero
    intro γ _
    trans ∑' _ : τ.Positions (j + 1), (0 : ℂ)
    · apply tsum_congr
      intro p
      have he : τ.sampledForestSymbol D a j s p d γ = fun _ => 0 := by
        funext k
        change preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s)
            (Fin.cases (localWord (s (Fin.last (j + 1))).1 0)
              (fun i => localWord (s (Fin.last (j + 1))).1 (0 + (p.2 i).1))) γ k = 0
        simp only [zero_add]
        let v : Fin 2 → Position := Fin.cases 0 (fun i => (p.2 i).1)
        have hword : Fin.cases (localWord (s (Fin.last (j + 1))).1 0)
            (fun i => localWord (s (Fin.last (j + 1))).1 ((p.2 i).1)) =
            fun i => localWord (s (Fin.last (j + 1))).1 (v i) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [hword]
        exact freshBinary_sampledSymbol_eq_zero D hd _ _ v γ k
      rw [he]
      simp [torusPairing]
    · exact tsum_zero
  rw [hPrinted, mul_zero]
  let E := branchAddressEquiv child (fun _ : Fin 2 => (Sum.inl () : Unit ⊕ ShellTree j))
  apply E.symm.hasSum_iff.mp
  apply (show HasSum (fun _ : _ => (0 : ℂ)) 0 from hasSum_zero).congr_fun
  intro u
  let h := preparedParentCellFiniteHistory s
  let U := R.insert K
  let g := (chartTwoStartUnitCandidate D).pair h
  change ((JetKernel.oneStepColorContraction g 2 u.1 (fun i => U.term (u.2 i).val)).smul
    (((2 : ℕ).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q) = 0
  have hv (i : Fin 2) : U.term (u.2 i).val = K := by
    rcases u.2 i with ⟨b, hb⟩
    rcases b with b | b
    · cases b
      rfl
    · cases hb
  have hz (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
      (JetKernel.oneStepColorContraction g 2 u.1 (fun _ => K)).value (2 * d + 2) α x = 0 :=
    printedPreparedFreshBinary_value_zero_of_wrong_degree D (j + 1) h
      (fun _ => (s (Fin.last (j + 1))).1) u.1 _ α x (Or.inr ⟨by omega, by omega, by omega⟩)
  simp only [funext hv, JetKernel.lowForm, JetKernel.smul, hz, zero_mul, tsum_zero,
    Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
