-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchChartFubini
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchCoefficients
import Mathlib.Tactic

/-! # Swap original placements and complete chart positions at a sampled branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private def preparedSampledBranch_unpin {r : ℕ} (n : Fin r → ℕ) (I : Fin r → Type) :
    ((∀ i, I i × (Position × (Fin (n i) → Position))) × (Fin r → Position)) ≃
      ((∀ i, I i × Position) × (∀ i, Fin (n i + 1) → Position)) where
  toFun v :=
    (fun i => ((v.1 i).1, (v.1 i).2.1 + v.2 i),
      fun i k => Fin.cons (α := fun _ => Position) 0 (v.1 i).2.2 k + v.2 i)
  invFun v :=
    (fun i => ((v.1 i).1, ((v.1 i).2 - v.2 i 0, fun k => v.2 i k.succ - v.2 i 0)),
      fun i => v.2 i 0)
  left_inv v := by
    apply Prod.ext
    · funext i
      simp
    · funext i
      simp
  right_inv v := by
    apply Prod.ext
    · funext i
      simp
    · funext i k
      refine Fin.cases ?_ (fun l => ?_) k <;> simp

/-- The actual signed branch admits the interchange from the original
point and start sums to the complete chart positions. This version
fixes the valences, the fast and retained slots and one physical
coset per child. Each unpinned row uses the original phases and can
be summed independently at fixed chart positions. -/
theorem printedPreparedSampledBranch_tsum_by_chartPositions_of_packet_le {r m d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (start : Fin r → Position) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (black white : Fin m → Σ i, Fin (n i + 1))
    (retained : Fin (d + 1) → Σ i, Fin (n i + 1))
    (ha : ∀ i, (α (black i).1 (black i).2).val % 2 = 0)
    (hb : ∀ i, (α (white i).1 (white i).2).val % 2 = 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1)) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) × Position
    let X := ∀ i, Fin (n i + 1) → Position
    let L (x : X) (b : Σ i, Fin (n i + 1)) := ((α b.1 b.2, JetMultiIndex.zero), x b.1 b.2)
    let parent (x : X) :=
      gaussianReplicaConnectedMoment (fun i => (black i).1) (fun i => (white i).1)
        (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
          (L x (black i)) (L x (white k))) *
        ∏ i, (preparedParentCellProbe D q).jetValue i (L x (retained i)).1 (L x (retained i)).2
    let f (p : ∀ i, P i) (x : X) := parent x * ∏ i,
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
        (α i) (p i).1.val.2.coefficient (start i + chartCellDisplacement (p i).2) (x i)
    let C (x : X) (i : Fin r) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) (start i) (α i)
        (fun k => x i k.succ - x i 0) *
        renormalizedLatticeCharacter
          (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) ∧
      (∑' p, ∑' x, f p x) = ∑' x, parent x * ∏ i, C x i := by
  intro P X L parent f C
  let I (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i)
  let phase (u : Fin r → Position) := ∏ i, renormalizedLatticeCharacter
    (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (u i)
  have hphase (u : Fin r → Position) : ‖phase u‖ ≤ 1 := by
    simp only [phase, norm_prod, renormalizedLatticeCharacter_norm, Finset.prod_const_one, le_refl]
  let E := preparedSampledBranch_unpin n I
  have hmajorant := (printedPreparedSampledBranch_chart_summable_of_packet_le D a s hZ hD w z h hz
    children n start α black white retained ha hb hjl q (fun _ => phase) (fun _ => hphase)).1
  have hh : Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) := by
    apply E.summable_iff.mp
    apply hmajorant.congr
    rintro ⟨p, u⟩
    let y (i : Fin r) (k : Fin (n i + 1)) :=
      Fin.cons (α := fun _ => Position) 0 (p i).2.2 k + u i
    let G (i : Fin r) :=
      printedPreparedChildCoefficientRow D a j s w z (children i) (n i) (start i) (α i) (p i)
    let U (i : Fin r) := printedPreparedUnpinnedPointRow D (j + 1)
      (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
      (α i) (p i).1.val.2.coefficient (start i + chartCellDisplacement ((p i).2.1 + u i)) (y i)
    let M := gaussianReplicaConnectedMoment (fun i => (black i).1) (fun i => (white i).1)
      (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
        (L y (black i)) (L y (white k)))
    let T := ∏ i, (preparedParentCellProbe D q).jetValue i (L y (retained i)).1 (L y (retained i)).2
    have hi : U = fun i => G i * renormalizedLatticeCharacter
        (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (u i) :=
      funext fun i => printedPreparedUnpinnedPointRow_translate D (j + 1) _ (α i) _
        (start i) (p i).2.1 (u i) _
    have hp : (∏ i, U i) = (∏ i, G i) * phase u := by
      rw [hi, Finset.prod_mul_distrib]
    change ‖(∏ i, G i) * phase u * M * T‖ = ‖(M * T) * ∏ i, U i‖
    rw [hp]
    congr 1
    ring
  refine ⟨hh, (Summable.tsum_comm (f := f) hh.of_norm).symm.trans (tsum_congr fun x => ?_)⟩
  have hC (i : Fin r) : HasSum (fun v : P i => printedPreparedUnpinnedPointRow D (j + 1)
      (fun k => branchPointLeg v.1.val (Fin.cast v.1.property.symm k)) (α i)
      v.1.val.2.coefficient (start i + chartCellDisplacement v.2) (x i)) (C x i) :=
    printedPreparedChildCoefficient_hasSum_unpinned D a j s hZ hD w z
      (children i) (n i) (start i) (α i) (x i)
  exact ((hasSum_ordered_product _ _ hC).mul_left (parent x)).tsum_eq

/-- The actual signed branch admits the interchange from the original
point and start sums to the complete chart positions. This version
fixes the valences, the fast and retained slots and one physical
coset per child. Each unpinned row uses the original phases and can
be summed independently at fixed chart positions. -/
theorem printedPreparedSampledBranch_tsum_by_chartPositions {r m d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (start : Fin r → Position) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (black white : Fin m → Σ i, Fin (n i + 1))
    (retained : Fin (d + 1) → Σ i, Fin (n i + 1))
    (ha : ∀ i, (α (black i).1 (black i).2).val % 2 = 0)
    (hb : ∀ i, (α (white i).1 (white i).2).val % 2 = 1)
    (q : Probe (j + 2) (d + 1)) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) × Position
    let X := ∀ i, Fin (n i + 1) → Position
    let L (x : X) (b : Σ i, Fin (n i + 1)) := ((α b.1 b.2, JetMultiIndex.zero), x b.1 b.2)
    let parent (x : X) :=
      gaussianReplicaConnectedMoment (fun i => (black i).1) (fun i => (white i).1)
        (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
          (L x (black i)) (L x (white k))) *
        ∏ i, (preparedParentCellProbe D q).jetValue i (L x (retained i)).1 (L x (retained i)).2
    let f (p : ∀ i, P i) (x : X) := parent x * ∏ i,
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
        (α i) (p i).1.val.2.coefficient (start i + chartCellDisplacement (p i).2) (x i)
    let C (x : X) (i : Fin r) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) (start i) (α i)
        (fun k => x i k.succ - x i 0) *
        renormalizedLatticeCharacter
          (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) ∧
      (∑' p, ∑' x, f p x) = ∑' x, parent x * ∏ i, C x i :=
  printedPreparedSampledBranch_tsum_by_chartPositions_of_packet_le D a s hZ hD w z h hz children n start α
    black white retained ha hb (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
