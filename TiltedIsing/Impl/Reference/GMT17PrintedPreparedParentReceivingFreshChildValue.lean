-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
import Mathlib.Tactic

/-! # The sampled fresh child before the chart's charge restriction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem freshPoint_spec {a w z : ℝ} {j : ℕ} {s : ShellHistory j}
    (p : PrintedPreparedBranchPoint a j s w z (.inl ())) :
    p.2.coefficient = (w : ℂ) ∧
      ∀ i, branchPointLeg p i = (0, Fin.cast
        (congrArg (fun d => 2 * (d + 1)) (branchPoint_fresh_degree p)) i) := by
  rcases p with ⟨⟨⟩, ⟨i, x⟩⟩
  have hi : i = ⟨0, by change 0 < 1; decide⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
  subst i
  have he (k : Fin 4) : (x k).val = (0, k) :=
    (Finsupp.mem_support_single _ _ _).mp (x k).property |>.1
  constructor
  · unfold TreeWordPointIndex.coefficient
    change (w : ℂ) * (∏ k : Fin 4, planeFieldAt (0, k) (x k).val) = _
    simp only [he, planeFieldAt, Finsupp.single_eq_same, Finset.prod_const_one, mul_one]
  · intro k
    change (x k).val = (0, k)
    exact he k

private def freshPointEquiv (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) :
    PrintedPreparedChildSector a j s w z (.inl ()) 3 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨(), ⟨⟨0, by change 0 < 1; decide⟩, fun k => ⟨(0, k), by
    change (0, k) ∈ (planeFieldAt (0, k)).support
    exact Finsupp.mem_support_iff.mpr (by
      change (Finsupp.single ((0 : Position), k) (1 : ℂ)) (0, k) ≠ 0
      rw [Finsupp.single_eq_same]
      exact one_ne_zero)⟩⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, ⟨i, x⟩⟩, _⟩
    have hi : i = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
    subst i
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        funext k
        apply Subtype.ext
        exact ((Finsupp.mem_support_single _ _ _).mp (x k).property).1.symm
  right_inv := by intro; rfl

private theorem fresh_pointRow (D : InfraredShellData) (j : ℕ) (w : ℝ)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Position) (t : Position) :
    printedPreparedUnpinnedPointRow D (j + 1) (fun i : Fin 4 => (0, i)) α w
      (chartCellDisplacement t) x =
      ((w : ℂ) * ∏ i, chartMajoranaInverseEntry i (α i)) *
        ∏ i, preparedParentCellSample (chartCellSamplingRadius D (j + 1))
          (preparedParentChargeCellSite (α i) (chartCellDisplacement t)) ![(x i).1, (x i).2] := by
  unfold printedPreparedUnpinnedPointRow
  simp only [printedFieldTranslate_at, zero_add]
  simp only [preparedParentSampledFastField, planeFieldAt, Finsupp.smul_single',
    mul_one, Finsupp.sum_single_index, zero_mul]
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rw [fermiPhase_product, one_mul]

private theorem fresh_rows_summable (D : InfraredShellData) (j : ℕ) (w : ℝ)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Position) :
    Summable (fun t : Position => printedPreparedUnpinnedPointRow D (j + 1)
      (fun i : Fin 4 => (0, i)) α w (chartCellDisplacement t) x) := by
  let f (t : Position) := printedPreparedPinnedPointRow D (j + 1) 0
    (fun i : Fin 4 => (0, i)) α w (t, fun i : Fin 3 => x i.succ - x 0)
  have hf : Summable f := by
    let E (t : Position) : Unit × (Position × (Fin 3 → Position)) :=
      ((), (t, fun i => x i.succ - x 0))
    have hE : Function.Injective E := fun _ _ he =>
      congrArg (fun p : Unit × (Position × (Fin 3 → Position)) => p.2.1) he
    have h := printedPreparedPinnedPointRow_summable_of_pointMass D (j + 1) 0
      (fun (_ : Unit) (i : Fin 4) => (0, i)) α (fun _ => (w : ℂ)) (hasSum_fintype _).summable
    exact (h.comp_injective hE).of_norm
  refine (((Equiv.subRight (x 0)).summable_iff.mpr hf).mul_right
    (renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) (x 0))).congr fun t => ?_
  have h := unpinnedSampledPoint_repinned D (j + 1)
    (fun i : Fin 4 => (0, i)) α (w : ℂ) 0 t x
  rw [zero_add] at h
  exact h.symm

/-- Grouping the original fresh points on the even coset retains the
determinant of the inverse Majorana basis prior to the chart's balance
restriction. In particular, repeated labels give zero. -/
theorem printedPreparedFreshSampled_sum_permutations (D : InfraredShellData)
    (j : ℕ) (w : ℝ) (α : Fin 4 → Fin 4) (x : Fin 4 → Position) :
    (∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℂ) *
      ∑' t : Position, printedPreparedUnpinnedPointRow D (j + 1)
        (fun i : Fin 4 => (0, i)) (α ∘ π) w (chartCellDisplacement t) (x ∘ π)) =
      (∑' t : Position,
        ((w : ℂ) * (Matrix.of fun i k : Fin 4 => chartMajoranaInverseEntry i (α k)).det) *
          ∏ i, preparedParentCellSample (chartCellSamplingRadius D (j + 1))
            (preparedParentChargeCellSite (α i) (chartCellDisplacement t)) ![(x i).1, (x i).2]) := by
  classical
  let G (π : Equiv.Perm (Fin 4)) (t : Position) :=
    (Equiv.Perm.sign π : ℂ) * printedPreparedUnpinnedPointRow D (j + 1)
      (fun i : Fin 4 => (0, i)) (α ∘ π) w (chartCellDisplacement t) (x ∘ π)
  have hG (π : Equiv.Perm (Fin 4)) : Summable (G π) :=
    (fresh_rows_summable D j w (α ∘ π) (x ∘ π)).mul_left _
  simp_rw [← tsum_mul_left]
  change (∑ π, ∑' t, G π t) = _
  rw [← Summable.tsum_finsetSum (fun π _ => hG π)]
  apply tsum_congr
  intro t
  let f (i : Fin 4) := preparedParentCellSample (chartCellSamplingRadius D (j + 1))
    (preparedParentChargeCellSite (α i) (chartCellDisplacement t)) ![(x i).1, (x i).2]
  simp only [G, fresh_pointRow, Function.comp_apply]
  change (∑ π : Equiv.Perm (Fin 4), _ * ((_ * _) * ∏ i, f (π i))) = _
  simp_rw [Equiv.prod_comp _ f]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.det_transpose, Matrix.det_apply']
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by simp only [Matrix.transpose_apply, Matrix.of_apply]; ring

/-- Only the four-leg sector is present in the sampled fresh child. -/
theorem printedPreparedSampledFresh_value_of_degree_ne
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position) (hn : n ≠ 4) :
    (printedPreparedSampledChildKernel D a j s w z (.inl ())).value n α x = 0 := by
  apply JetKernel.ofRelative_support_pred _ _ (fun {m} _ => m = 4) (by intros; rfl) ?_
    n α x hn
  intro m b y hm
  have : IsEmpty (PrintedPreparedChildSector a j s w z (.inl ()) m × Position) := by
    refine ⟨fun p => hm ?_⟩
    have h := p.1.property
    rw [branchPoint_fresh_degree p.1.val] at h
    exact h.symm
  simp [printedPreparedSampledChildRelative, printedPreparedChildCoefficient]

private theorem fresh_det_eq_zero_of_unbalanced (α : Fin 4 → Fin 4)
    (hα : ¬ InfraredBalancedLabels α) :
    (Matrix.of fun i k : Fin 4 => chartMajoranaInverseEntry i (α k)).det = 0 := by
  have h : ¬ Function.Injective α := by
    intro hi
    let π := Equiv.ofBijective α ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, rfl⟩)
    exact hα ((jetBalanced_comp jetQuarticWord π).mpr jetQuarticWord_balanced)
  obtain ⟨u, v, he, huv⟩ := Function.not_injective_iff.mp h
  exact Matrix.det_zero_of_column_eq huv (fun i => by simp only [Matrix.of_apply, he])

/-- The fresh sampled chart coefficient is exactly the even-start
determinant, including the factor two for the paid second start. The
original signed permutation sum vanishes on the unbalanced words
before application of the chart's balance restriction. -/
theorem printedPreparedSampledFresh_value_four
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (α : Fin 4 → Fin 4) (x : Fin 4 → Position) :
    let K := printedPreparedSampledChildKernel D a j s w z (.inl ())
    K.value 4 (fun i => (α i, JetMultiIndex.zero)) x =
      2 * ∑' t : Position,
        ((w : ℂ) * (Matrix.of fun i k : Fin 4 => chartMajoranaInverseEntry i (α k)).det) *
          ∏ i, preparedParentCellSample (chartCellSamplingRadius D (j + 1))
            (preparedParentChargeCellSite (α i) (chartCellDisplacement t)) ![(x i).1, (x i).2] := by
  classical
  intro K
  let A (i : Fin 4) : JetLeg := (α i, JetMultiIndex.zero)
  by_cases hα : InfraredBalancedLabels α
  · let F := printedPreparedSampledChildRelative D a j s w z (.inl ())
    let P := PrintedPreparedChildSector a j s w z (.inl ()) 3
    let e := ((freshPointEquiv a j s w z).prodCongr (Equiv.refl Position)).trans
      (Equiv.uniqueProd Position Unit)
    let V (π : Equiv.Perm (Fin 4)) (t : Position) :=
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun i : Fin 4 => (0, i)) (α ∘ π) w (chartCellDisplacement t) (x ∘ π)
    have h (π : Equiv.Perm (Fin 4)) :
        jetRestoreRelative chartCellFermi F 4 (A ∘ π) (x ∘ π) =
          (Nat.factorial 4 : ℂ) * (2 * ∑' t, V π t) := by
      have hbal := (jetBalanced_comp A π).mpr hα
      have hc : 2 ≤ 3 + 1 ∧ Even (3 + 1) ∧
          InfraredBalancedLabels (fun i => α (π i)) := ⟨by decide, by decide, hbal⟩
      have hf := printedPreparedChildCoefficient_hasSum_unpinned D a j s hZ hD w z (.inl ())
        3 0 (α ∘ π) (x ∘ π)
      let U (p : P × Position) :=
        printedPreparedUnpinnedPointRow D (j + 1)
          (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i)) (α ∘ π)
          p.1.val.2.coefficient (chartCellDisplacement p.2) (x ∘ π)
      have hu (p : P × Position) : U p = V π (e p) := by
        unfold U V
        rw [(freshPoint_spec p.1.val).1]
        congr 1
        funext i
        rw [(freshPoint_spec p.1.val).2]
        rfl
      have ht : (∑' p, U p) = ∑' t, V π t :=
        (tsum_congr hu).trans (e.tsum_eq (V π))
      simp only [zero_add] at hf
      change HasSum U _ at hf
      change jetRestoreRelative chartCellFermi F (3 + 1) (A ∘ π) (x ∘ π) = _
      simp only [jetRestoreRelative, ite_eq_left hc, F, printedPreparedSampledChildRelative,
        A, Function.comp_apply, forall_const, ite_true, Sum.isLeft_inl, mul_assoc]
      rw [← ht, hf.tsum_eq]
      rfl
    change (Nat.factorial 4 : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign π : ℂ) * jetRestoreRelative chartCellFermi F 4 (A ∘ π) (x ∘ π)) = _
    simp only [h]
    have hfac : (Nat.factorial 4 : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * 2) = 2 := by norm_num
    have hm (π : Equiv.Perm (Fin 4)) :
        (Equiv.Perm.sign π : ℂ) * ((Nat.factorial 4 : ℂ) * (2 * ∑' t, V π t)) =
          ((Nat.factorial 4 : ℂ) * 2) * ((Equiv.Perm.sign π : ℂ) * ∑' t, V π t) := by ring
    rw [Finset.sum_congr rfl (fun π _ => hm π), ← Finset.mul_sum, ← mul_assoc, hfac]
    exact congrArg ((2 : ℂ) * ·) (printedPreparedFreshSampled_sum_permutations D j w α x)
  · have hzero : K.value 4 A x = 0 := K.support _ _ (fun h => hα h.2.2) _
    change K.value 4 A x = _
    simp only [hzero, fresh_det_eq_zero_of_unbalanced α hα, mul_zero, zero_mul, tsum_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
