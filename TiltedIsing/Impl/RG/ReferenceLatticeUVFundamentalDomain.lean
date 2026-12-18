-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPeriodicity
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

/-! # Fundamental domain for the physical period lattice -/

public section

namespace TiltedIsing.Impl.RG

/-- The columns of an invertible period matrix form a basis of the physical plane. -/
@[expose] noncomputable def referenceLatticePeriodBasis
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Module.Basis.finTwoProd ℝ).map (referenceLatticeMatrixContinuousLinearEquiv B hB).toLinearEquiv

/-- The period subgroup is the integer span of the period basis. -/
theorem referenceLatticePeriodSubgroup_eq_basis_span
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    referenceLatticePeriodSubgroup B =
      (Submodule.span ℤ (Set.range (referenceLatticePeriodBasis B hB))).toAddSubgroup := by
  rw [referenceLatticePeriodSubgroup_eq_span]
  congr 2
  ext x
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [referenceLatticePeriodBasis, referenceLatticePeriodHom,
        referenceLatticeMatrixContinuousLinearEquiv_apply]⟩
    · exact ⟨1, by simp [referenceLatticePeriodBasis, referenceLatticePeriodHom,
        referenceLatticeMatrixContinuousLinearEquiv_apply]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [referenceLatticePeriodBasis, referenceLatticePeriodHom,
      referenceLatticeMatrixContinuousLinearEquiv_apply]

/-- An invertible period matrix has a discrete period subgroup. -/
theorem referenceLatticePeriodSubgroup_discreteTopology
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    DiscreteTopology (referenceLatticePeriodSubgroup B) := by
  rw [referenceLatticePeriodSubgroup_eq_basis_span B hB]
  infer_instance

/-- The physical period subgroup is closed in the plane. -/
theorem referenceLatticePeriodSubgroup_isClosed
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    IsClosed (referenceLatticePeriodSubgroup B : Set (ℝ × ℝ)) := by
  letI := referenceLatticePeriodSubgroup_discreteTopology B hB
  exact AddSubgroup.isClosed_of_discreteTopology

/-- The basis parallelepiped is a measurable fundamental domain for the period lattice. -/
theorem referenceLatticePeriod_isAddFundamentalDomain
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    MeasureTheory.IsAddFundamentalDomain (referenceLatticePeriodSubgroup B)
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)) (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  rw [referenceLatticePeriodSubgroup_eq_basis_span B hB]
  exact ZSpan.isAddFundamentalDomain' (referenceLatticePeriodBasis B hB) _

/-- The quotient measure induced by Lebesgue measure on the period
parallelepiped. -/
@[expose] noncomputable def referenceLatticePeriodQuotientMeasure
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    MeasureTheory.Measure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) :=
  (MeasureTheory.volume.restrict (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))).map
    QuotientAddGroup.mk

/-- Integration on the period quotient is integration over one period cell. -/
theorem referenceLatticePeriodQuotientMeasure_integral
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℝ)
    (hf : MeasureTheory.AEStronglyMeasurable f (referenceLatticePeriodQuotientMeasure B hB)) :
    ∫ x, f x ∂referenceLatticePeriodQuotientMeasure B hB =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        f (QuotientAddGroup.mk x) := by
  apply MeasureTheory.integral_map
  · exact (QuotientAddGroup.measurable_coe
      (S := referenceLatticePeriodSubgroup B)).aemeasurable
  · exact hf

end TiltedIsing.Impl.RG
