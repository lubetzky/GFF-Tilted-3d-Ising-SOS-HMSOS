-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRows
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Restoring the physical translation of a sampled child coefficient -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem sampledPoint_cellPhase (γ α : Fin 4) (u : Position) :
    fermiPhase γ (chartCellDisplacement u) * chartMajoranaInverseEntry γ α =
      chartMajoranaInverseEntry γ α *
        renormalizedLatticeCharacter
          (infraredSignedMomentum α (chartCellFermi (infraredLabelFlavor α))) u := by
  by_cases h : (infraredLabelFlavor α).val = γ.val % 2
  · let δ := (infraredLabelFlavor α).castLE (by decide : 2 ≤ 4)
    have hδ : (⟨γ.val % 2, by omega⟩ : Fin 4) = δ := Fin.ext h.symm
    have hs : chartCellSite α u = chartCellSite α 0 + chartCellDisplacement u := by
      simpa only [zero_add] using chartCellSite_add α 0 u
    have hc := chartCellWeight_add α 0 u
    rw [zero_add, chartCellWeight, chartCellWeight, hs] at hc
    change fermiPrefactor δ * fermiPhase δ (chartCellSite α 0 + chartCellDisplacement u) =
      (fermiPrefactor δ * fermiPhase δ (chartCellSite α 0)) * _ at hc
    rw [fermiPhase_add, ← mul_assoc] at hc
    have hn : fermiPrefactor δ * fermiPhase δ (chartCellSite α 0) ≠ 0 := by
      apply mul_ne_zero
      · have hp (i : Fin 4) : fermiPrefactor i ≠ 0 := by
          fin_cases i <;> norm_num [fermiPrefactor, Complex.I_ne_zero]
        exact hp δ
      · exact Complex.exp_ne_zero _
    have hp := mul_left_cancel₀ hn hc
    rw [chartPhase_cellDisplacement, hδ, hp, mul_comm]
  · simp [chartMajoranaInverseEntry, chartMajoranaEntry, h]

/-- The unpinned ordered coefficient row retains the full physical
translation. Its fields are the same zero-jet samples as the
occurrences in the signed branching contraction. -/
@[expose] noncomputable def printedPreparedUnpinnedPointRow {n : ℕ}
    (D : InfraredShellData) (j : ℕ) (leg : Fin (n + 1) → Leg)
    (α : Fin (n + 1) → Fin 4) (c : ℂ) (t : Position)
    (x : Fin (n + 1) → Position) : ℂ :=
  c * ∏ i, preparedParentSampledFastField D j (α i)
    (printedFieldTranslate t (planeFieldAt (leg i))) ![(x i).1, (x i).2]

private theorem unpinnedSampledPoint_translate (D : InfraredShellData) (j : ℕ)
    (α : Fin 4) (v : Leg) (start t u x : Position) :
    preparedParentSampledFastField D j α
      (printedFieldTranslate (start + chartCellDisplacement (t + u)) (planeFieldAt v))
      ![(x + u).1, (x + u).2] =
    preparedParentSampledFastField D j α
      (printedFieldTranslate (start + chartCellDisplacement t) (planeFieldAt v))
      ![x.1, x.2] *
      renormalizedLatticeCharacter
        (infraredSignedMomentum α (chartCellFermi (infraredLabelFlavor α))) u := by
  rw [sampledTranslatedPoint_eq, sampledTranslatedPoint_eq]
  have hdisp : chartCellDisplacement (t + u) = chartCellDisplacement t + chartCellDisplacement u := by
    unfold chartCellDisplacement
    apply Prod.ext <;> simp <;> ring
  have hsub : chartChargeCoordinate α (v.1 + start) + rgIntegerDisplacement (t + u) -
        rgIntegerDisplacement (x + u) =
      chartChargeCoordinate α (v.1 + start) + rgIntegerDisplacement t - rgIntegerDisplacement x := by
    unfold rgIntegerDisplacement
    apply Prod.ext <;> simp [Int.cast_add] <;> ring
  rw [hsub, hdisp, ← add_assoc, fermiPhase_add]
  rw [mul_assoc (fermiPhase v.2 (start + chartCellDisplacement t))
    (fermiPhase v.2 (chartCellDisplacement u)) (chartMajoranaInverseEntry v.2 α),
    sampledPoint_cellPhase]
  ring

/-- Translation of the full ordered sampled word has the cell Fermi
character. This holds before taking absolute values and before
the exterior average. -/
theorem printedPreparedUnpinnedPointRow_translate {n : ℕ}
    (D : InfraredShellData) (j : ℕ) (leg : Fin (n + 1) → Leg)
    (α : Fin (n + 1) → Fin 4) (c : ℂ) (start t u : Position)
    (x : Fin (n + 1) → Position) :
    printedPreparedUnpinnedPointRow D j leg α c (start + chartCellDisplacement (t + u))
      (fun i => x i + u) =
    printedPreparedUnpinnedPointRow D j leg α c (start + chartCellDisplacement t) x *
      renormalizedLatticeCharacter
        (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) u := by
  unfold printedPreparedUnpinnedPointRow
  simp only [unpinnedSampledPoint_translate, Finset.prod_mul_distrib, jetWordMomentum,
    renormalizedLatticeCharacter_sum, mul_assoc]

private theorem unpinnedSampledPoint_repinned {n : ℕ}
    (D : InfraredShellData) (j : ℕ) (leg : Fin (n + 1) → Leg)
    (α : Fin (n + 1) → Fin 4) (c : ℂ) (start t : Position)
    (x : Fin (n + 1) → Position) :
    printedPreparedUnpinnedPointRow D j leg α c (start + chartCellDisplacement t) x =
    printedPreparedPinnedPointRow D j start leg α c
        (t - x 0, fun i => x i.succ - x 0) *
      renormalizedLatticeCharacter
        (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) (x 0) := by
  let y := Fin.cons (α := fun _ => Position) 0 (fun i => x i.succ - x 0)
  have hy : (fun i => y i + x 0) = x := by
    funext i
    exact Fin.cases (zero_add _) (fun i => sub_add_cancel (x i.succ) (x 0)) i
  have h := printedPreparedUnpinnedPointRow_translate D j leg α c start (t - x 0) (x 0) y
  rw [sub_add_cancel, hy] at h
  exact h

/-- The weighted sum of unpinned original samples on one physical
coset is the restored ordered coefficient at the same positions.
The lattice-character factor is kept outside the signed sum. -/
theorem printedPreparedChildCoefficient_hasSum_unpinned
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ) (start : Position)
    (α : Fin (n + 1) → Fin 4) (x : Fin (n + 1) → Position) :
    HasSum (fun v : PrintedPreparedChildSector a j s w z t n × Position =>
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
        α v.1.val.2.coefficient (start + chartCellDisplacement v.2) x)
      (printedPreparedChildCoefficient D a j s w z t n start α (fun i => x i.succ - x 0) *
        renormalizedLatticeCharacter
          (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) (x 0)) := by
  let P := PrintedPreparedChildSector a j s w z t n
  let f := printedPreparedChildCoefficientRow D a j s w z t n start α
  let y (i : Fin n) := x i.succ - x 0
  let e : P × Position ≃ P × Position := (Equiv.refl P).prodCongr (Equiv.subRight (x 0))
  have h := (printedPreparedChildCoefficient_summable D a j s hZ hD w z t n start α).1
  have hrow : Summable (fun v : P × Position => f (v.1, (v.2, y))) := by
    apply Summable.of_norm
    exact h.comp_injective (fun _ _ hv =>
      congrArg (fun q : P × (Position × (Fin n → Position)) => (q.1, q.2.1)) hv)
  have H := hrow.hasSum.mul_right
    (renormalizedLatticeCharacter (jetWordMomentum chartCellFermi
      (fun i => (α i, JetMultiIndex.zero))) (x 0))
  have H' := e.hasSum_iff.mpr H
  exact H'.congr_fun fun v => unpinnedSampledPoint_repinned D (j + 1) _ α _ start v.2 x

end TiltedIsing.Impl.Reference.GMT17Printed
