-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedDegreeMatch
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeConservation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedDatumOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # Charge conservation on the incoming sampling plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The masks count the same fast black and white slots at every
retained permutation. After the complete input words balance, the
retained charge word balances before any exterior sum. -/
theorem PrintedPreparedBranchSector.retainedBalanced {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (α : PlaneSlot degree → Fin 4)
    (hmask : S.originalBlack = fun u => (α u).val % 2 == 0)
    (hchild : ∀ i, InfraredBalancedLabels (fun k => α ⟨i, k⟩)) :
    InfraredBalancedLabels (α ∘ S.retainedEmbedding π) := by
  let black (u : PlaneSlot degree) := (α u).val % 2 == 0
  let T : Equiv.Perm (PlaneSlot degree) := Equiv.refl _
  let e := printedPreparedBranch_permutedSelectionEquiv (d := d) S.val.arity_pos degree black T
  let v : {p : (Σ Q : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin Q.val.external)) //
      p.1.originalBlack = black ∘ T} := ⟨⟨S, π⟩, hmask⟩
  have hv := (e v).property
  change ((planeInternalSlots (⟨degree, (e v).val, fun _ => 0⟩ : PlaneWickDatum r d)).filter
      (fun i => black i == false)).length =
    ((planeInternalSlots (⟨degree, (e v).val, fun _ => 0⟩ : PlaneWickDatum r d)).filter
      (fun i => black i == true)).length at hv
  have he : (e v).val = S.retainedEmbedding π := by
    rw [printedPreparedBranch_permutedSelectionEquiv_apply]
    exact Function.Embedding.ext fun _ => rfl
  rw [he] at hv
  exact printedPrepared_retainedBalanced_of_childBalance
    ⟨degree, S.retainedEmbedding π, fun _ => 0⟩ α hchild
    (by simpa only [beq_false, beq_true] using hv)

/-- The inadmissible charge test vanishes on every sampled chart row,
even when the packets occupy the full incoming plateau. The input
product and the retained labels are inspected before summing
permutations, positions, or any connected moment. -/
theorem printedPreparedBranchPacketRow_eq_zero_of_unbalanced {r d l : ℕ}
    (D : InfraredShellData) (g : JetKernelOneStepPairingData chartCellFermi)
    (K : Fin r → JetKernel chartCellFermi)
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe l (2 * (d + 1)))
    (hq : ¬ InfraredBalancedLabels q.color)
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → JetLeg × Position) :
    let c : Fin S.val.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    printedPreparedBranchPacketRow g K S.val (fun k => preparedParentCellProbe D q (c k)) π v = 0 := by
  classical
  intro c
  let A := S.val
  let E := printedPreparedBranchSlots S
  let α (u : PlaneSlot degree) : Fin 4 := (v (E u)).1.1
  let input := jetKernelOneStepMaskedInput A.family A.mask K
  unfold printedPreparedBranchPacketRow
  by_cases hp : jetKernelOneStepInputProduct A.family input v = 0
  · rw [hp, zero_mul, zero_mul]
  have hlen (i : Fin r) : 2 * (degree i + 1) = (A.family.words i).length := by
    rw [A.length]
    change 2 * (degree i + 1) = S.val.degree i + 2
    simp only [S.property.1, Nat.mul_add, Nat.mul_one]
  let e (i : Fin r) : Fin (2 * (degree i + 1)) ≃ Fin (A.family.words i).length :=
    finCongr (hlen i)
  have hword (i : Fin r) (k : Fin (2 * (degree i + 1))) :
      (A.family.words i).get (e i k) = E ⟨i, k⟩ := rfl
  have hJ (i : Fin r) :
      input i (fun k => (v ((A.family.words i).get k)).1)
        (fun k => (v ((A.family.words i).get k)).2) ≠ 0 := by
    intro h
    exact hp (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hmask (i : Fin r) : A.mask i (fun k => (v ((A.family.words i).get k)).1) := by
    by_contra h
    exact hJ i (ite_eq_right h)
  have hB (i : Fin r) :
      InfraredBalancedLabels (fun k => (v ((A.family.words i).get k)).1.1) := by
    by_contra h
    apply hJ i
    rw [show input = jetKernelOneStepMaskedInput A.family A.mask K from rfl,
      jetKernelOneStepMaskedInput, ite_eq_left (hmask i)]
    exact (K i).support _ _ (fun hn => h hn.2.2) _
  have hCast {m n : ℕ} (h : m = n) (b : Fin n → Fin 4) :
      InfraredBalancedLabels (b ∘ finCongr h) ↔ InfraredBalancedLabels b := by
    subst n
    rfl
  have hchild (i : Fin r) : InfraredBalancedLabels (fun k => α ⟨i, k⟩) := by
    let labels (k : Fin (A.family.words i).length) := (v ((A.family.words i).get k)).1.1
    have h : (fun k => α ⟨i, k⟩) = labels ∘ e i := by
      funext k
      change α ⟨i, k⟩ = (v ((A.family.words i).get (e i k))).1.1
      rw [hword i k]
    rw [h]
    exact (hCast _ labels).mpr (hB i)
  have hm : S.originalBlack = fun u => (α u).val % 2 == 0 := by
    funext u
    obtain ⟨i, k⟩ := u
    have hu := hmask i (e i k)
    change (v ((A.family.words i).get (e i k))).1.1.val % 2 = 0 ↔
      A.color i (Fin.cast (A.length i) (e i k)) = true at hu
    rw [hword i k] at hu
    exact Bool.eq_iff_iff.mpr (hu.symm.trans beq_iff_eq.symm)
  have hout := S.retainedBalanced π α hm hchild
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show q.color ≠ α ∘ S.retainedEmbedding π from
    fun h => hq (h.symm ▸ hout))
  let k : Fin A.external := π.symm (c.symm i)
  let u := Fin.natAdd (A.pairs + A.pairs) k
  have hci : c (π k) = i := by simp [k]
  have he : S.retainedEmbedding π i = E.symm u := rfl
  have hint : α (S.retainedEmbedding π i) = (v u).1.1 := by
    rw [he]
    exact congrArg (fun b => (v b).1.1) (E.apply_symm_apply u)
  have hz : JetLowFamily.jetValue (preparedParentCellProbe D q) (c (π k)) (v u).1 (v u).2 = 0 := by
    rw [hci]
    change q.color i ≠ α (S.retainedEmbedding π i) at hi
    rw [hint] at hi
    simpa only [JetLowFamily.jetValue, preparedParentCellProbe, ite_eq_right hi, jetShellSite] using
      freshPacket_zero_value D l (v u).1.1 (v u).1.2 (v u).2
  let φ : JetLowFamily (chartCellSamplingRadius D l) A.external :=
    fun k => preparedParentCellProbe D q (c k)
  have hprod :
      (∏ j : Fin A.external, JetLowFamily.jetValue φ (π j)
          (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) hz
  change _ * (∏ j : Fin A.external, JetLowFamily.jetValue φ (π j) _ _) = 0
  rw [hprod, mul_zero]

/-- On the incoming plateau, the complete signed point sum in one
valence sector vanishes on an unbalanced outgoing charge word.
The original positions are summed by the fixed-valence majorant. -/
theorem printedPreparedDegreePointSumOn_eq_zero_of_coefficients {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (hzh : KernelChart.z h = z)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    (degree : Fin (r + 2) → ℕ) (hjl : j + 1 ≤ l)
    (q : Probe l (2 * (d + 1))) (hq : ¬ InfraredBalancedLabels q.color) :
    printedPreparedDegreePointSumOn D a s w z trees degree q = 0 := by
  let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
  let g := (chartTwoStartUnitCandidate D).pair h
  let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
  have H := printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients_of_packet_le
    D a s hZ hD w z h hz hzh Q S hκ trees hFull degree hjl q
  change (∑ A : PrintedPreparedBranchSector degree d,
      ((JetKernel.oneStepColorContraction g (r + 2) A.val L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) = _ at H
  have hzrow (A : PrintedPreparedBranchSector degree d) :
      ((JetKernel.oneStepColorContraction g (r + 2) A.val L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
    let K := (JetKernel.oneStepColorContraction g (r + 2) A.val L).smul
      ((r + 2).factorial : ℂ)⁻¹
    let φ (i : Fin (2 * (d + 1))) := preparedParentCellPacket D (q.packet i) (q.color i)
    have hForm : K.lowForm (2 * d) (preparedParentCellProbe D q) =
        K.lowForm (2 * d) (jetLowSelectLabels q.color φ) := by
      simp only [φ, K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm,
        preparedParentCellProbe_select_value D q]
    change K.lowForm (2 * d) (preparedParentCellProbe D q) = 0
    rw [hForm, K.lowForm_selectLabels]
    have hK (m : Fin (2 * d + 2) → JetMultiIndex) (x : Fin (2 * d + 2) → Position) :
        K.value (2 * d + 2) (fun i => (q.color i, m i)) x = 0 :=
      K.support _ _ (fun hh => hq hh.2.2) x
    simp only [hK, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_eq_zero (fun A _ => hzrow A)] at H
  have hF : printedPreparedFibreFactor (2 * (d + 1)) ≠ 0 := by
    unfold printedPreparedFibreFactor
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
  exact (mul_eq_zero.mp H.symm).resolve_left hF

end TiltedIsing.Impl.Reference.GMT17Printed
