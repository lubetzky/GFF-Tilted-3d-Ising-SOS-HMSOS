-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarPreparedFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows

/-! # Transport of the signed scalar Fourier sum by connected order -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At one connected order, the Fourier allocation sums converge to the
full lattice displacement sum at that order. -/
theorem routeB_item5OrderFourier_hasSum_allocations_of_summable
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (j : ℕ) (i t : Fin 3)
    (k : ℝ × ℝ) (n : ℕ) :
    let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
    let L (y : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) (e y.1) y.2
    Summable (fun y => ‖L y‖) →
    HasSum (fun a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) =>
      ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
        ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
          ∏ l, (((subword (e z) a.2 l).length.factorial : ℕ) : ℂ)) *
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (n+1) a.1
            (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2 l))))
      (∑' y : {y : Pt × BulkVacuumRowIndex 2 // y.2.1 = n},
        heightTestPhase (packet8ReflInv k) (-y.val.1) * (2 * L y.val)) := by
  classical
  intro e L hMass
  let A := SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))
  let H (a : A) := BulkVacuumOccurrences a.1 ×
    JetKernelOneStepWickHistories a.1.family.blackVertex a.1.family.whiteVertex
  let E : (Σ a : A, Pt × H a) ≃ {y : Pt × BulkVacuumRowIndex 2 // y.2.1 = n} :=
    { toFun := fun ⟨a,z,u,h⟩ => ⟨(z,⟨n,a.1,a.2,u,h⟩),rfl⟩
      invFun := by
        rintro ⟨⟨z,r,d,o,u,h⟩,hr⟩
        change r = n at hr
        subst r
        exact ⟨⟨d,o⟩,z,u,h⟩
      left_inv := by
        rintro ⟨a,z,u,h⟩
        rfl
      right_inv := by
        rintro ⟨⟨z,r,d,o,u,h⟩,hr⟩
        change r = n at hr
        subst r
        rfl }
  let test (y : Pt × BulkVacuumRowIndex 2) :=
    heightTestPhase (packet8ReflInv k) (-y.1) * (2 * L y)
  let F (a : A) (z : Pt) := heightTestPhase (packet8ReflInv k) (-z) * 2 *
    ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
      ∏ l, (((subword (e z) a.2 l).length.factorial : ℕ) : ℂ)) *
      sourceRGVacuumContraction (Q.toPrimitive.paired j) (n+1) a.1
        (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2 l)))
  have hTest : Summable (fun y => ‖test y‖) := by
    simpa only [test, norm_mul, norm_heightTestPhase, one_mul] using hMass.mul_left ‖(2 : ℂ)‖
  have hAbs := hTest.comp_injective (Subtype.val_injective.comp E.injective)
  have hFibre (a : A) :
      HasSum (fun x : Pt × H a => test (E ⟨a,x⟩).val) (∑' z, F a z) := by
    have hinj : Function.Injective (fun x : Pt × H a => (E ⟨a,x⟩).val) :=
      fun x y h => by cases E.injective (Subtype.ext h); rfl
    have hRes := hMass.comp_injective hinj
    have hFibreAbs := hTest.comp_injective hinj
    have hPoint (z : Pt) :
        HasSum (fun x : H a => test (E ⟨a,(z,x)⟩).val) (F a z) := by
      have h := bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable
        (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) (e z)
        n a.1 a.2 (hRes.prod_factor z)
      dsimp only [F]
      rw [mul_assoc]
      refine ((h.mul_left 2).mul_left (heightTestPhase (packet8ReflInv k) (-z))).congr_fun ?_
      rintro ⟨u,h⟩
      rfl
    exact hFibreAbs.of_norm.hasSum_iff.mpr (hFibreAbs.of_norm.hasSum.prod_fiberwise hPoint).tsum_eq.symm
  rw [← E.tsum_eq (fun y => test y.val)]
  exact hAbs.of_norm.hasSum.sigma hFibre

/-- At one connected order, group the lattice displacement sum by the
complete colour datum and ordered source allocation within that order. -/
theorem routeB_item5OrderFourier_eq_allocations_of_summable
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (j : ℕ) (i t : Fin 3)
    (k : ℝ × ℝ) (n : ℕ) :
    let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
    let L (y : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) (e y.1) y.2
    Summable (fun y => ‖L y‖) →
    (∑' y : {y : Pt × BulkVacuumRowIndex 2 // y.2.1 = n},
      heightTestPhase (packet8ReflInv k) (-y.val.1) * (2 * L y.val)) =
    ∑' a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)),
      ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
        ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
          ∏ l, (((subword (e z) a.2 l).length.factorial : ℕ) : ℂ)) *
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (n+1) a.1
            (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2 l))) := by
  intro e L hMass
  exact (routeB_item5OrderFourier_hasSum_allocations_of_summable Q j i t k n hMass).tsum_eq.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
