-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSelectionEquiv
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedOccurrenceRow
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # The complete sampled row at an original prepared-point placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At a fixed tuple of original prepared words and their physical
translations, the complete printed signed forest is the sum of the
sampled chart rows. Each retained selection with balanced fast blocks
appears once at every specified order of the incoming words. The
remaining spatial sum at each datum has the fixed-word sampling
majorant. -/
theorem printedPreparedPointForestRow_eq_chartOccurrence_sum_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (degree : Fin (r + 2) → ℕ) (majorana : PlaneSlot degree → Fin 4)
    (offset : PlaneSlot degree → Position)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    let T := Equiv.sigmaCongrRight σ
    let F (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    printedPreparedPointForestRowOn (j := j) D (KernelChart.z h) degree majorana offset q c x =
      c * ∑ α : PlaneSlot degree → Fin 4,
        ∑' p : {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
          p.1.originalBlack = fun u => (α (T u)).val % 2 == 0},
          ∑' v, printedPreparedBranchOccurrenceRow D h p.val.1 σ p.val.2 α F q v := by
  classical
  intro T F
  unfold printedPreparedPointForestRowOn
  dsimp only
  apply congrArg (c * ·)
  apply Finset.sum_congr rfl
  intro α _
  let black (u : PlaneSlot degree) := (α u).val % 2 == 0
  let P (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : PlaneWickDatum (r + 2) d :=
    ⟨degree, R, fun _ => (0, 0)⟩
  let B : Set (Fin (2 * (d + 1)) ↪ PlaneSlot degree) := {R |
    ((planeInternalSlots (P R)).filter fun i => black i == false).length =
      ((planeInternalSlots (P R)).filter fun i => black i == true).length}
  let f (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    preparedParentChargeFastWeight (P R) j (KernelChart.z h) α F *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (R i)) (F (R i)))
  have hsupp : Function.support f ⊆ B := by
    intro R hR
    by_contra hbal
    have hImbalance : ((planeInternalSlots (P R)).filter black).length ≠
        ((planeInternalSlots (P R)).filter fun i => !black i).length := by
      intro hr
      apply hbal
      change ((planeInternalSlots (P R)).filter fun i => black i == false).length =
        ((planeInternalSlots (P R)).filter fun i => black i == true).length
      simpa only [beq_false, beq_true] using hr.symm
    apply hR
    unfold f
    rw [preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz]
    have hz' := preparedParentChargePfaffian_eq_zero_of_fastImbalance
      (P R) j (KernelChart.z h) hz α F hImbalance
    simp only [hz', mul_zero, ite_self, zero_mul]
  let E := printedPreparedBranch_permutedSelectionEquiv (d := d) (by omega : 0 < r + 2) degree black T
  change (∑ R, f R) = _
  calc
    _ = ∑' R, f R := (tsum_fintype f).symm
    _ = ∑' R : B, f R.val := (tsum_subtype_eq_of_support_subset hsupp).symm
    _ = ∑' p, f (E p).val := (E.tsum_eq (fun R : B => f R.val)).symm
    _ = _ := ?_
  apply tsum_congr
  intro p
  rw [show (E p).val = (p.val.1.retainedEmbedding p.val.2).trans T.toEmbedding from
    printedPreparedBranch_permutedSelectionEquiv_apply _ _ _ _ p]
  exact (printedPreparedBranch_selected_hasSum_completeOccurrenceRow_of_radius_le
    D hj h hz p.val.1 σ p.val.2 α F p.property
    ((antitone_nat_of_succ_le (preparedParent_samplingRadius_succ_le D)) hjl) q).tsum_eq.symm

/-- At a fixed tuple of original prepared words and their physical
translations, the complete printed signed forest is the sum of the
sampled chart rows. Each retained selection with balanced fast blocks
appears once at every specified order of the incoming words. The
remaining spatial sum at each datum has the fixed-word sampling
majorant. -/
theorem printedPreparedPointForestRow_eq_chartOccurrence_sum {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (degree : Fin (r + 2) → ℕ) (majorana : PlaneSlot degree → Fin 4)
    (offset : PlaneSlot degree → Position)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    let T := Equiv.sigmaCongrRight σ
    let F (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    printedPreparedPointForestRow D (KernelChart.z h) degree majorana offset q c x =
      c * ∑ α : PlaneSlot degree → Fin 4,
        ∑' p : {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
          p.1.originalBlack = fun u => (α (T u)).val % 2 == 0},
          ∑' v, printedPreparedBranchOccurrenceRow D h p.val.1 σ p.val.2 α F q v :=
  printedPreparedPointForestRow_eq_chartOccurrence_sum_of_packet_le D hj h hz degree majorana offset σ
    (Nat.le_succ _) q c x

/-- The printed branching fibre has the chart-indexed signed expression
after summing its original point words and physical anchors. All
permutations identify the same retained packets and still use the
prescribed positive-shell quartic independently of the predecessor
readout. The outer placement series uses the fixed-tree D4 majorant. -/
theorem printedPreparedBranch_hasSum_chartOccurrences {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (q : Probe (j + 2) (2 * (d + 1))) :
    let here := s (Fin.last (j + 1))
    let h := preparedParentCellFiniteHistory s
    let P := ∀ i, PrintedPreparedBranchPoint a j (s ∘ Fin.castSucc) here.1 here.2 (children i)
    let degree (p : P) (i : Fin (r + 2)) := branchPointDegree (p i)
    let row (p : P) (x : Fin (r + 2) → Position) :=
      let count := ∏ i, (((2 * (degree p i + 1)).factorial : ℕ) : ℂ)
      count⁻¹ * ∑ σ : ((i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree p i + 1)))),
        let T := Equiv.sigmaCongrRight σ
        let F (u : PlaneSlot (degree p)) :=
          printedFieldTranslate (x u.1) (planeFieldAt (branchPointLeg (p u.1) u.2))
        ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient) *
          ∑ α : PlaneSlot (degree p) → Fin 4,
            ∑' v : {v : (Σ S : PrintedPreparedBranchSector (degree p) d, Equiv.Perm (Fin S.val.external)) //
              v.1.originalBlack = fun u => (α (T u)).val % 2 == 0},
              ∑' y, printedPreparedBranchOccurrenceRow D h v.val.1 σ v.val.2 α F q y
    HasSum (fun u : P × ((Fin (r + 1) → Position) × Position) =>
      row u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)))
      (preparedParentSampledForestFibre D a j s d q (.inr (.inr ⟨r, children⟩))) := by
  classical
  intro here h P degree row
  rw [printedPreparedBranch_sampledFibre_eq_evenStarts D a s hZ hD hz children q]
  have hf := printedPreparedBranch_hasSum_of_originalPoints (r := r) (j := j) (d := d)
    D a (s ∘ Fin.castSucc) (fun i => hZ i.castSucc) (fun i => hD i.castSucc)
      here.1 here.2 hz children q
  refine hf.congr_fun fun u => ?_
  let x : Fin (r + 2) → Position := Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)
  let X := (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree u.1 i + 1)))
  let count : ℂ := ∏ i, (((2 * (degree u.1 i + 1)).factorial : ℕ) : ℂ)
  have he (σ : X) := (printedPreparedPointForestRow_eq_chartOccurrence_sum D (Nat.succ_pos j) h
    (show ‖KernelChart.z h‖ < 1 from hz) (degree u.1)
    (fun v => (branchPointLeg (u.1 v.1) v.2).2)
    (fun v => (branchPointLeg (u.1 v.1) v.2).1)
    σ q ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (u.1 i).2.coefficient) x).symm
  have hcount : (Fintype.card X : ℂ) = count := by
    simp only [X, count, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  have hn : count ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (2 * (degree u.1 i + 1)))
  dsimp only [row, x] at he ⊢
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
