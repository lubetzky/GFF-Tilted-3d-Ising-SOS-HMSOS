-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchSpatialOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPointProduct
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildPhysicalStarts
import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # Original points and chart positions for a sampled unary child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem unaryReplica_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    gaussianReplicaConnectedMoment (fun _ => (0 : Fin 1)) (fun _ => 0) M = M.det := by
  have hP (P : Setoid (Fin 1)) : P = ⊤ := by
    apply Setoid.ext
    intro i j
    cases Subsingleton.elim i j
    simp
  have hM (P : Setoid (Fin 1)) :
      gaussianReplicaMatrix P (fun _ => 0) (fun _ => 0) M = M := by
    ext i j
    simp [gaussianReplicaMatrix]
  rw [gaussianReplicaConnectedMoment, Finset.sum_eq_single (⊤ : Setoid (Fin 1))]
  · rw [wickPartitionCoefficient, IncidenceAlgebra.mu_self, hM]
    norm_num
  · intro P _ hne
    exact (hne (hP P)).elim
  · simp

/-- The selected fast determinant times the retained packet on an ordered
unary input tuple. The three slot maps specify the actual pair and packet
order independently of the order used to enumerate the child's fields. -/
@[expose] noncomputable def printedPreparedUnarySampledPositionTest
    {j l m n N : ℕ} (D : InfraredShellData) (h : Hist (j + 1))
    (α : Fin (n + 1) → Fin 4) (b w : Fin m → Fin (n + 1))
    (r : Fin N → Fin (n + 1)) (q : Probe l N) (x : Fin (n + 1) → Position) : ℂ :=
  let g := ((chartTwoStartUnitCandidate D).pair h).value
  let L (i : Fin (n + 1)) : JetLeg × Position := ((α i, JetMultiIndex.zero), x i)
  (Matrix.of fun i k => g (L (b i)) (L (w k))).det *
    ∏ i, (preparedParentCellProbe D q).jetValue i (L (r i)).1 (L (r i)).2

/-- For a retained packet and directed fast blocks, all original points of
an inherited child and their sampled lattice positions may be interchanged.
Each of the two physical cosets is controlled by the fixed-valence D4
point majorant before their sums are joined. -/
theorem printedPreparedSampledUnary_jointPoint_summable {j l m n d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1) (τ : ShellTree j)
    (α : Fin (n + 1) → Fin 4) (black white : Fin m → Fin (n + 1))
    (retained : Fin (d + 1) → Fin (n + 1))
    (ha : ∀ i, (α (black i)).val % 2 = 0) (hb : ∀ i, (α (white i)).val % 2 = 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1)) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) n × Position
    let X := Fin (n + 1) → Position
    let parent := printedPreparedUnarySampledPositionTest D h α black white retained q
    let f (p : P) (x : X) := parent x *
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun k => branchPointLeg p.1.val (Fin.cast p.1.property.symm k))
        α p.1.val.2.coefficient p.2 x
    Summable (fun v : P × X => f v.1 v.2) ∧
      (∑' p, ∑' x, f p x) = ∑' x, ∑' p, f p x := by
  intro P X parent f
  let E := (Equiv.funUnique (Fin 1) P).symm.prodCongr
    (Equiv.funUnique (Fin 1) X).symm
  let row (b : Fin 2) (v : P × X) :=
    f (v.1.1, childPhysicalStart b + chartCellDisplacement v.1.2) v.2
  have hrow (b : Fin 2) : Summable (fun v => ‖row b v‖) := by
    have H := printedPreparedSampledBranch_tsum_by_chartPositions_of_packet_le
      (r := 1) D a s hZ hD w z h hz
      (fun _ => .inr τ) (fun _ => n) (fun _ => childPhysicalStart b) (fun _ => α)
      (fun i => ⟨0, black i⟩) (fun i => ⟨0, white i⟩) (fun i => ⟨0, retained i⟩)
      ha hb hjl q
    apply (H.1.comp_injective E.injective).congr
    rintro ⟨p, x⟩
    let atom := printedPreparedUnpinnedPointRow D (j + 1)
      (fun k => branchPointLeg p.1.val (Fin.cast p.1.property.symm k))
      α p.1.val.2.coefficient (childPhysicalStart b + chartCellDisplacement p.2) x
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let L (i : Fin (n + 1)) : JetLeg × Position := ((α i, JetMultiIndex.zero), x i)
    let M := Matrix.of fun i k => g (L (black i)) (L (white k))
    let T := ∏ i, (preparedParentCellProbe D q).jetValue i (L (retained i)).1 (L (retained i)).2
    change ‖(gaussianReplicaConnectedMoment (fun _ => (0 : Fin 1)) (fun _ => 0) M * T) *
      (∏ _ : Fin 1, atom)‖ = ‖(M.det * T) * atom‖
    rw [unaryReplica_eq_det, Fin.prod_univ_one]
  let anchors : (Fin 2 × P) ≃ P :=
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodComm (Fin 2) _).prodCongr (Equiv.refl _))).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr preparedParentCellAnchorEquiv))
  let e : (Fin 2 × (P × X)) ≃ P × X :=
    (Equiv.prodAssoc _ _ _).symm.trans (anchors.prodCongr (Equiv.refl _))
  have h : Summable (fun v : Fin 2 × (P × X) => ‖row v.1 v.2‖) :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, Summable.of_finite⟩
  have hs : Summable (fun v : P × X => f v.1 v.2) := by
    apply e.summable_iff.mp
    apply h.of_norm.congr
    rintro ⟨b, ⟨⟨p,t⟩, x⟩⟩
    change f (p, childPhysicalStart b + chartCellDisplacement t) x =
      f (p, preparedParentCellAnchorEquiv (b,t)) x
    rw [childPhysicalStart_add]
  exact ⟨hs, (Summable.tsum_comm (f := f) hs).symm⟩

/-- The all-charge child coefficient substitutes into a directed unary
determinant and its retained packet. At each incoming permutation its
original placement and chart position summations are interchanged before
restoring the exterior sign. -/
theorem printedPreparedSampledUnary_fixedCharge_tsum_of_fullCoefficient {j l m k d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1) (τ : ShellTree j)
    (hC : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (α : Fin (2 * (k + 1)) → Fin 4) (black white : Fin m → Fin (2 * (k + 1)))
    (retained : Fin (d + 1) → Fin (2 * (k + 1)))
    (ha : ∀ i, (α (black i)).val % 2 = 0) (hb : ∀ i, (α (white i)).val % 2 = 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1)) :
    let X := Fin (2 * (k + 1)) → Position
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    let C (x : X) := (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
      (2 * (k + 1)) (fun i => (α i, JetMultiIndex.zero)) x
    let parent := printedPreparedUnarySampledPositionTest D h α black white retained q
    let row (π : Equiv.Perm (Fin (2 * (k + 1)))) (p : P) (x : X) :=
      parent x * printedPreparedUnpinnedPointRow D (j + 1)
        (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i)) (α ∘ π)
        p.1.val.2.coefficient p.2 (x ∘ π)
    (∑' x, parent x * C x) =
      ∑ π, (π.sign : ℂ) * ∑' p, ∑' x, row π p x := by
  intro X P C parent row
  have hrow (π : Equiv.Perm (Fin (2 * (k + 1)))) :
      Summable (fun u : P × X => row π u.1 u.2) := by
    have hs := (printedPreparedSampledUnary_jointPoint_summable (n := 2 * k + 1)
      D a s hZ hD w z h hz τ (α ∘ π) (π.symm ∘ black) (π.symm ∘ white)
      (π.symm ∘ retained)
      (fun i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha i)
      (fun i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hb i)
      hjl q).1
    let E := (Equiv.refl P).prodCongr (jetOccurrencePermute (A := Position) π)
    apply (hs.comp_injective E.injective).congr
    intro u
    have htest :
        printedPreparedUnarySampledPositionTest D h (α ∘ π) (π.symm ∘ black) (π.symm ∘ white)
            (π.symm ∘ retained) q (u.2 ∘ π) = parent u.2 := by
      simp only [printedPreparedUnarySampledPositionTest, parent, Function.comp_apply,
        Equiv.apply_symm_apply]
    let atom := printedPreparedUnpinnedPointRow D (j + 1)
      (fun i => branchPointLeg u.1.1.val (Fin.cast u.1.1.property.symm i)) (α ∘ π)
      u.1.1.val.2.coefficient u.1.2 (u.2 ∘ π)
    change printedPreparedUnarySampledPositionTest D h (α ∘ π) (π.symm ∘ black) (π.symm ∘ white)
      (π.symm ∘ retained) q (u.2 ∘ π) * atom = parent u.2 * atom
    rw [htest]
  have houter (π : Equiv.Perm (Fin (2 * (k + 1)))) :
      Summable (fun x => (π.sign : ℂ) * ∑' p, row π p x) :=
    ((hrow π).prod_symm.hasSum.prod_fiberwise
      (fun x => ((hrow π).prod_symm.prod_factor x).hasSum)).summable.mul_left _
  have hpoint (x : X) : parent x * C x = ∑ π, (π.sign : ℂ) * ∑' p, row π p x := by
    have h := hC k α x
    simp only [Sum.isLeft, Bool.false_eq_true, ite_false, one_mul] at h
    change C x = _ at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [mul_left_comm, ← tsum_mul_left]
  calc
    _ = ∑' x : X, ∑ π, (π.sign : ℂ) * ∑' p, row π p x := tsum_congr hpoint
    _ = ∑ π, ∑' x : X, (π.sign : ℂ) * ∑' p, row π p x :=
      Summable.tsum_finsetSum (fun π _ => houter π)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π _
      rw [tsum_mul_left, Summable.tsum_comm (f := row π) (hrow π)]

end TiltedIsing.Impl.Reference.GMT17Printed
