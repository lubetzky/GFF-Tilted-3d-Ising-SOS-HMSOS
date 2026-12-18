-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchSpatialOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchCoefficients
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildPhysicalStarts
import Mathlib.Tactic

/-! # Sum the actual checkerboard starts at a fixed branching selection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Reindex the full physical translations of the inherited children
by both checkerboard starts, keeping fresh translations on the even
coset. The signed position integral uses the complete child sums
with the original fast matching and slow packets. -/
theorem printedPreparedSampledBranch_hasSum_mixedStarts_of_packet_le {r m d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (α : ∀ i, Fin (n i + 1) → Fin 4)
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
      (if (children i).isLeft then 2 else 1) *
        printedPreparedUnpinnedPointRow D (j + 1)
          (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
          (α i) (p i).1.val.2.coefficient
          (if (children i).isLeft then chartCellDisplacement (p i).2 else (p i).2) (x i)
    let C (x : X) (i : Fin r) (start : Position) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) start (α i)
        (fun k => x i k.succ - x i 0)
    let χ (x : X) (i : Fin r) := renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) ∧
      HasSum (fun p => ∑' x, f p x)
        (∑' x, parent x * ∏ i,
          (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i) := by
  classical
  intro P X L parent f C χ
  let B := Fin r → Fin 2
  let b (p : ∀ i, P i) : B := fun i =>
    if (children i).isLeft then 0 else (preparedParentCellAnchorEquiv.symm (p i).2).1
  let t (p : ∀ i, P i) (i : Fin r) : Position :=
    if (children i).isLeft then (p i).2 else (preparedParentCellAnchorEquiv.symm (p i).2).2
  let start (side : B) (i : Fin r) := childPhysicalStart (side i)
  let weight : ℂ := ∏ i : Fin r, (if (children i).isLeft then 2 else 1)
  let F (side : B) (v : (∀ i, P i) × X) := weight * (parent v.2 * ∏ i,
    printedPreparedUnpinnedPointRow D (j + 1)
      (fun k => branchPointLeg (v.1 i).1.val (Fin.cast (v.1 i).1.property.symm k))
      (α i) (v.1 i).1.val.2.coefficient
      (start side i + chartCellDisplacement (v.1 i).2) (v.2 i))
  have hF (side : B) : Summable (fun v => ‖F side v‖) := by
    have H := ((printedPreparedSampledBranch_tsum_by_chartPositions_of_packet_le D a s hZ hD w z h hz
      children n (start side) α black white retained ha hb hjl q).1).mul_left ‖weight‖
    refine H.congr fun v => ?_
    exact (norm_mul weight _).symm
  have hB : Summable (fun v : B × ((∀ i, P i) × X) => ‖F v.1 v.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hF, (hasSum_fintype _).summable⟩
  let E (v : (∀ i, P i) × X) : B × ((∀ i, P i) × X) :=
    (b v.1, (fun i => ((v.1 i).1, t v.1 i), v.2))
  have hstart (p : ∀ i, P i) (i : Fin r) :
      start (b p) i + chartCellDisplacement (t p i) =
        (if (children i).isLeft then chartCellDisplacement (p i).2 else (p i).2) := by
    by_cases hi : (children i).isLeft
    · simp [b, t, start, hi, childPhysicalStart]
    · simp only [b, t, start, if_neg hi, ← childPhysicalStart_add, Prod.mk.eta,
        Equiv.apply_symm_apply]
  have hinj : Function.Injective E := by
    intro v u hE
    apply Prod.ext
    · funext i
      have hi := congrArg (fun p => (p.2.1 i).1) hE
      have hb' := congrArg (fun p => p.1 i) hE
      have ht' := congrArg (fun p => (p.2.1 i).2) hE
      apply Prod.ext
      · exact hi
      change (v.1 i).2 = (u.1 i).2
      by_cases hc : (children i).isLeft
      · simpa only [E, t, if_pos hc] using ht'
      · have H := congrArg₂ (fun side u => childPhysicalStart side + chartCellDisplacement u)
          hb' ht'
        exact (by simpa only [E, start, hstart, if_neg hc] using H)
    · exact congrArg (fun p => p.2.2) hE
  have he (v : (∀ i, P i) × X) : F (E v).1 (E v).2 = f v.1 v.2 := by
    simp only [E, F, f, hstart, Finset.prod_mul_distrib, weight]
    ring
  have hs : Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) :=
    (hB.comp_injective hinj).congr fun v => congrArg norm (he v)
  refine ⟨hs, ?_⟩
  have hsum := hs.of_norm.hasSum.prod_fiberwise (fun p =>
    (hs.of_norm.prod_factor p).hasSum)
  have hcol (x : X) := printedPreparedSampledBranch_hasSum_childCoefficients D a j s hZ hD
    w z children n α x (parent x)
  have htotal : (∑' v : (∀ i, P i) × X, f v.1 v.2) =
      ∑' x, parent x * ∏ i,
        (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i := by
    rw [hs.of_norm.tsum_prod, (Summable.tsum_comm (f := f) hs.of_norm).symm]
    exact tsum_congr fun x => (hcol x).tsum_eq
  exact htotal ▸ hsum

/-- Reindex the full physical translations of the inherited children
by both checkerboard starts, keeping fresh translations on the even
coset. The signed position integral uses the complete child sums
with the original fast matching and slow packets. -/
theorem printedPreparedSampledBranch_hasSum_mixedStarts {r m d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (α : ∀ i, Fin (n i + 1) → Fin 4)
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
      (if (children i).isLeft then 2 else 1) *
        printedPreparedUnpinnedPointRow D (j + 1)
          (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
          (α i) (p i).1.val.2.coefficient
          (if (children i).isLeft then chartCellDisplacement (p i).2 else (p i).2) (x i)
    let C (x : X) (i : Fin r) (start : Position) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) start (α i)
        (fun k => x i k.succ - x i 0)
    let χ (x : X) (i : Fin r) := renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun k => (α i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) ∧
      HasSum (fun p => ∑' x, f p x)
        (∑' x, parent x * ∏ i,
          (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i) :=
  printedPreparedSampledBranch_hasSum_mixedStarts_of_packet_le D a s hZ hD w z h hz children n α
    black white retained ha hb (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
