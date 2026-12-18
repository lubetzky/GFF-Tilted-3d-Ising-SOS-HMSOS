-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalRootedCutoff
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalization
import TiltedIsing.Impl.Ising.FiberMarginal

/-! # The actual one-sheet conditioning and the normalized rooted weights -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped ENNReal

/-- The finite-cylinder event that the phase-tree path contains exactly one sheet. -/
abbrev IsingOneSheetConfig (n a b : ℕ+) (M : ℕ) :=
  {σ : tiltedConfigs n a b M | TiltedIsing.Impl.Erasure.endSeparatingCount n a b M σ = 1}

private def isingOneSheetConfigEquiv (n a b : ℕ+) (M : ℕ) :
    IsingOneSheetConfig n a b M ≃
      Σ I : ErasureInterface n a b M, OneSheetErasureFiber n a b M I where
  toFun σ := ⟨erasureInterfaceOfConfig n a b M σ.1, ⟨σ.1, rfl, σ.2⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨I, σ, hI, hK⟩
    cases hI
    rfl

/-- The rooted, unnormalized event weight at finite height, conditional on K=1.
The scalar multiplying the source weight is independent of the interface
and of the event, as in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingOneSheetEventWeight_eq_rootedWeight (β : ℝ) (n a b M : ℕ+)
    (E : Set (IsingCutoffRoot n a b)) :
    (∑' σ : IsingOneSheetConfig n a b M,
      E.indicator (fun _ => ENNReal.ofReal (Real.exp (-β * (isingEnergy n σ.1.1 : ℝ))))
        (isingCutoffRootOf σ.1)) =
    ENNReal.ofReal (2 * ((M : ℕ) : ℝ) * closedContourPartitionFunction n a b M β *
        Real.exp (-β * torusArea n a b)) *
      ∑' I : IsingCutoffRoot n a b,
        E.indicator (fun J => ENNReal.ofReal (isingRootedOneSheetCutoffWeight β n a b M J)) I := by
  classical
  unfold IsingCutoffRoot at E ⊢
  let σweight (σ : IsingOneSheetConfig n a b M) :=
    E.indicator (fun _ => ENNReal.ofReal (Real.exp (-β * (isingEnergy n σ.1.1 : ℝ))))
      (isingCutoffRootOf σ.1)
  let Z := closedContourPartitionFunction n a b M β
  let c : ℝ := 2 * ((M : ℕ) : ℝ) * Z * Real.exp (-β * torusArea n a b)
  have hZ : 0 < Z := closedContourPartitionFunction_pos β n a b M
  have hM : (0 : ℝ) < (M : ℕ) := by exact_mod_cast M.pos
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let root (I : ErasureInterface n a b M) : PhysicalInterfaceRoot n a b :=
    physicalInterfaceRootOf (physicalInterfaceBandInclusion I)
  have hroot (I : ErasureInterface n a b M) (σ : OneSheetErasureFiber n a b M I) :
      isingCutoffRootOf σ.1 = root I := by
    change root (erasureInterfaceOfConfig n a b M σ.1) = root I
    rw [σ.2.1]
  haveI : Finite (ErasureCylinderConfig n a b (M : ℕ)) :=
    Set.finite_coe_iff.mp (tiltedConfigs_finite n a b M)
  have hfiber (I : ErasureInterface n a b M) :
      (∑' σ : OneSheetErasureFiber n a b M I,
        σweight ⟨σ.1, σ.2.2⟩) =
      E.indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-β * (isingEnergy n I.1.1 : ℝ)) *
          oneSheetErasurePartitionFunction β n a b M I)) (root I) := by
    classical
    haveI : Finite (OneSheetErasureFiber n a b M I) :=
      Finite.of_injective (fun σ : OneSheetErasureFiber n a b M I => σ.1) Subtype.val_injective
    haveI : Fintype (OneSheetErasureFiber n a b M I) := Fintype.ofFinite _
    by_cases h : root I ∈ E
    · rw [Set.indicator_of_mem h, tsum_fintype]
      unfold oneSheetErasurePartitionFunction
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr
        · ext σ
          simp only [Finset.mem_univ]
        · intro σ _
          dsimp [σweight]
          rw [hroot, Set.indicator_of_mem h, ← Real.exp_add]
          congr 2
          ring
      · intro σ _
        positivity
    · rw [Set.indicator_of_notMem h]
      apply ENNReal.tsum_eq_zero.mpr
      intro σ
      dsimp [σweight]
      rw [hroot, Set.indicator_of_notMem h]
  change (∑' σ, σweight σ) = ENNReal.ofReal c * ∑' I, _
  rw [← (isingOneSheetConfigEquiv n a b M).symm.tsum_eq σweight,
    ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  change (∑' I : ErasureInterface n a b M,
    ∑' σ : OneSheetErasureFiber n a b M I, σweight ⟨σ.1, σ.2.2⟩) = _
  simp_rw [hfiber]
  let e := physicalInterfaceBandEquiv n a b M
  rw [← e.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro I
  have hr (k : PhysicalInterfaceBandShifts I (M : ℕ)) :
      root (e.symm ⟨I, k⟩) = I :=
    congrArg Sigma.fst (e.apply_symm_apply ⟨I, k⟩)
  simp_rw [hr]
  by_cases h : I ∈ E
  · simp_rw [Set.indicator_of_mem h]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
      apply mul_nonneg (Real.exp_pos _).le
      exact (oneSheetErasurePartitionFunction_pos ..).le), ← ENNReal.ofReal_mul hc]
    congr 1
    unfold isingRootedOneSheetCutoffWeight
    change (∑ k : PhysicalInterfaceBandShifts I (M : ℕ),
      Real.exp (-β * (isingEnergy n (physicalInterfaceBandOfShift I k).1.1 : ℝ)) *
        oneSheetErasurePartitionFunction β n a b M
          (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))) =
      c * ((∑ k : PhysicalInterfaceBandShifts I (M : ℕ),
        Real.exp (-β * ((isingEnergy n (physicalInterfaceBandOfShift I k).1.1 : ℝ) -
          torusArea n a b)) *
          (oneSheetErasurePartitionFunction β n a b M
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) / Z)) /
        (2 * ((M : ℕ) : ℝ)))
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = Real.exp (-β * (torusArea n a b : ℝ) +
          -β * ((isingEnergy n (physicalInterfaceBandOfShift I k).1.1 : ℝ) -
            torusArea n a b)) *
          oneSheetErasurePartitionFunction β n a b M
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) := by
        congr 2
        ring
      _ = _ := by
        rw [Real.exp_add]
        dsimp [c]
        field_simp [hM.ne', hZ.ne']
        <;> ring
  · simp [Set.indicator_of_notMem h]

end TiltedIsing.Impl.Transfer
end
