-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchCoefficients
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildPhysicalStarts
import Mathlib.Tactic

/-! # Incoming ordered tests of an inherited prepared child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped MeasureTheory

/-- A low function evaluated on the actual translated printed point,
with the Majorana coefficient for its prescribed charge. -/
@[expose] noncomputable def preparedParentCellPointTest {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (v : Leg) (t : Position) : ℂ :=
  let y := chartChargeCoordinate α (v.1 + t)
  (fermiPhase v.2 t * chartMajoranaInverseEntry v.2 α) * φ.value ⟨y.1, y.2⟩

private theorem preparedParentCellPointTest_hasSum (D : InfraredShellData) (j : ℕ) (α : Fin 4)
    (φ : JetLowFunction (chartCellSamplingRadius D (j + 1)) α)
    (v : Leg) (t : Position) :
    HasSum (fun x : Position =>
      preparedParentSampledFastField D (j + 1) α
        (printedFieldTranslate t (planeFieldAt v)) ![x.1, x.2] *
          φ.value ⟨(x.1 : ℝ), (x.2 : ℝ)⟩)
      (preparedParentCellPointTest φ v t) := by
  let R := chartCellSamplingRadius D (j + 1)
  let y := chartChargeCoordinate α (v.1 + t)
  have hπ : 2 * R < Real.pi := by linarith [chartCellSamplingRadius_lt D (j + 1)]
  have H := (φ.jet_sampling_circularRadius (chartCellSamplingRadius_pos D (j + 1))
    le_rfl hπ JetMultiIndex.zero ⟨y.1, y.2⟩).mul_left
      (fermiPhase v.2 t * chartMajoranaInverseEntry v.2 α)
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  refine H.congr_fun fun x => ?_
  let u := (x 0, x 1)
  have h := sampledTranslatedPoint_eq D (j + 1) α v t 0 u
  have hzero : chartCellDisplacement 0 = 0 := rfl
  have hdisp : rgIntegerDisplacement (0 : Position) = 0 := by
    change ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ)) = _
    simp
  simp only [hzero, hdisp, add_zero] at h
  symm
  change (fermiPhase v.2 t * chartMajoranaInverseEntry v.2 α) *
    (shellInverseFourierInterpolation (jetCircularSamplingCutoff R)
      (y - ((x 0 : ℝ), (x 1 : ℝ))) *
      (φ.jet JetMultiIndex.zero).value ⟨(x 0 : ℝ), (x 1 : ℝ)⟩) =
    preparedParentSampledFastField D (j + 1) α
      (printedFieldTranslate t (planeFieldAt v)) ![u.1, u.2] *
      φ.value ⟨(x 0 : ℝ), (x 1 : ℝ)⟩
  simp only [h, JetLowFunction.jet_zero, u, rgIntegerDisplacement, y, R, mul_assoc]

private def incomingPointAnchorEquiv (n : ℕ) :
    ((Position × (Fin n → Position)) × Position) ≃ (Position × (Fin (n + 1) → Position)) where
  toFun v := (v.1.1 + v.2,
    fun i => Fin.cons (α := fun _ => Position) 0 v.1.2 i + v.2)
  invFun v := ((v.1 - v.2 0, fun i => v.2 i.succ - v.2 0), v.2 0)
  left_inv v := by
    apply Prod.ext <;> simp
  right_inv v := by
    apply Prod.ext
    · simp
    · funext i
      exact Fin.cases (by simp) (fun k => by simp) i

private theorem incomingChild_coset_summable {P : Type*} (D : InfraredShellData)
    (j n : ℕ) (α : Fin (n + 1) → Fin 4)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) (n + 1))
    (hφ : φ.SummableFirst) (leg : P → Fin (n + 1) → Leg) (c : P → ℂ)
    (hc : Summable (fun p => ‖c p‖)) (start : Position) :
    let X := Fin (n + 1) → Position
    let q (i : Fin (n + 1)) (x : Position) := φ.jetValue i (α i, JetMultiIndex.zero) x
    let f (p : P × Position) (x : X) :=
      printedPreparedUnpinnedPointRow D (j + 1) (leg p.1) α (c p.1) p.2 x * ∏ i, q i (x i)
    Summable (fun v : (P × Position) × X =>
      ‖f (v.1.1, start + chartCellDisplacement v.1.2) v.2‖) := by
  intro X q f
  let M (i : Fin n) := ∫ k, ‖(φ i.succ (α i.succ)).density k‖ ∂(φ i.succ (α i.succ)).spectralMeasure
  let B := ∏ i, M i
  have hM (x : X) : ‖∏ i : Fin n, q i.succ (x i.succ)‖ ≤ B := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    simpa only [q, JetLowFamily.jetValue, JetLowFunction.jet_zero] using
      (φ i.succ (α i.succ)).norm_value_le ⟨(x i.succ).1, (x i.succ).2⟩
  let e := ((Equiv.prodAssoc P (Position × (Fin n → Position)) Position).trans
    ((Equiv.refl P).prodCongr (incomingPointAnchorEquiv n))).trans
      (Equiv.prodAssoc P Position X).symm
  let C (v : P × (Position × (Fin n → Position))) :=
    printedPreparedPinnedPointRow D (j + 1) start (leg v.1) α (c v.1) v.2
  have hC : Summable fun v => ‖C v‖ :=
    printedPreparedPinnedPointRow_summable_of_pointMass D (j + 1) start leg α c hc
  have hQ : Summable (fun v : Position => ‖q 0 v‖) := hφ (α 0, JetMultiIndex.zero)
  have H : Summable (fun v : (P × (Position × (Fin n → Position))) × Position =>
      ‖C v.1‖ * ‖q 0 v.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun v => hQ.mul_left ‖C v‖, ?_⟩
    simpa only [tsum_mul_left] using hC.mul_right (∑' v, ‖q 0 v‖)
  have hmajorant : Summable fun v : (P × (Position × (Fin n → Position))) × Position =>
      (‖C v.1‖ * ‖q 0 v.2‖) * B := H.mul_right _
  apply e.summable_iff.mp
  apply hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v
  let x : X := fun i => Fin.cons (α := fun _ => Position) 0 v.1.2.2 i + v.2
  change ‖f (v.1.1, start + chartCellDisplacement (v.1.2.1 + v.2)) x‖ ≤ _
  have hf : printedPreparedUnpinnedPointRow D (j + 1) (leg v.1.1) α (c v.1.1)
      (start + chartCellDisplacement v.1.2.1)
      (Fin.cons (α := fun _ => Position) 0 v.1.2.2) = C v.1 := rfl
  dsimp only [f]
  rw [printedPreparedUnpinnedPointRow_translate, hf, Fin.prod_univ_succ,
    norm_mul, norm_mul, renormalizedLatticeCharacter_norm, mul_one, norm_mul]
  have hx : x 0 = v.2 := zero_add _
  rw [hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM x) (by positivity)

/-- A fixed-valence inherited point series can be tested on the entire
incoming sampling plateau. Each permutation is performed before the
position sum. The majorant uses the original prepared points and the
first low function's lattice sum, so it also applies when the tested
charge word has unequal numbers of black and white occurrences. -/
theorem printedPreparedInheritedChild_ordered_hasSum
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) (n + 1))
    (hφ : φ.SummableFirst) (π : Equiv.Perm (Fin (n + 1))) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) n
    let X := Fin (n + 1) → Position
    let leg (p : P) (i : Fin (n + 1)) := branchPointLeg p.val (Fin.cast p.property.symm (π i))
    let c (p : P) := p.val.2.coefficient
    let q (i : Fin (n + 1)) (x : Position) := φ.jetValue i (α i, JetMultiIndex.zero) x
    let f (p : P × Position) (x : X) :=
      printedPreparedUnpinnedPointRow D (j + 1) (leg p.1) α (c p.1) p.2 x * ∏ i, q i (x i)
    Summable (fun v : (P × Position) × X => ‖f v.1 v.2‖) ∧
      HasSum (fun p : P × Position => c p.1 * ∏ i,
        preparedParentCellPointTest (φ i (α i)) (leg p.1 i) p.2)
        (∑' x, ∑' p : P × Position, f p x) := by
  classical
  intro P X leg c q f
  have hc : Summable (fun p : P => ‖c p‖) :=
    childSector_pointMass a j s hZ hD w z (.inr τ) n
  have hcoset (b : Fin 2) : Summable (fun v : (P × Position) × X =>
      ‖f (v.1.1, childPhysicalStart b + chartCellDisplacement v.1.2) v.2‖) :=
    incomingChild_coset_summable D j n α φ hφ leg c hc (childPhysicalStart b)
  have hs : Summable (fun v : (P × Position) × X => ‖f v.1 v.2‖) := by
    let e' := ((Equiv.prodAssoc (Fin 2) P Position).symm.trans
      ((Equiv.prodComm (Fin 2) P).prodCongr (Equiv.refl Position))).trans
        ((Equiv.prodAssoc P (Fin 2) Position).trans
          ((Equiv.refl P).prodCongr preparedParentCellAnchorEquiv))
    let E := (Equiv.prodAssoc (Fin 2) (P × Position) X).symm.trans
      (e'.prodCongr (Equiv.refl X))
    apply E.summable_iff.mp
    refine ((summable_prod_of_nonneg (fun v : Fin 2 × ((P × Position) × X) =>
      norm_nonneg (f (v.2.1.1, childPhysicalStart v.1 + chartCellDisplacement v.2.1.2)
        v.2.2))).mpr ⟨hcoset, (hasSum_fintype _).summable⟩).congr ?_
    intro v
    change _ = ‖f (v.2.1.1, preparedParentCellAnchorEquiv (v.1, v.2.1.2)) v.2.2‖
    rw [childPhysicalStart_add]
  refine ⟨hs, ?_⟩
  have hrow (p : P × Position) : HasSum (f p) (c p.1 * ∏ i,
      preparedParentCellPointTest (φ i (α i)) (leg p.1 i) p.2) := by
    have H (i : Fin (n + 1)) := preparedParentCellPointTest_hasSum D j (α i) (φ i (α i)) (leg p.1 i) p.2
    refine ((hasSum_ordered_product _ _ H).mul_left (c p.1)).congr_fun fun x => ?_
    simp only [f, printedPreparedUnpinnedPointRow, Finset.prod_mul_distrib, q,
      JetLowFamily.jetValue, JetLowFunction.jet_zero, mul_assoc]
  have H := hs.of_norm.hasSum.prod_fiberwise hrow
  rw [hs.of_norm.tsum_prod, (Summable.tsum_comm (f := f) hs.of_norm).symm] at H
  exact H

end TiltedIsing.Impl.Reference.GMT17Printed
