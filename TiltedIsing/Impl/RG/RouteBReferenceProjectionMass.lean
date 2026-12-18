-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSymmetry
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation

/-! # Weighted variation of the prepared Route B exterior projection -/

public section

open MeasureTheory
open TiltedIsing.Impl.RG
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The field permutation and cut-colour reversal preserve
finiteness of the incoming weighted variation. Source slots keep
their order and colours under this projection. -/
theorem packet9RouteBReferenceProjection_mass_lt_top
    (B : SelectedPlaneWords) {f n : ℕ} (β : Fin f → SelectedPlaneLeg)
    (col : Fin n → Fin 3) (κ R : ℝ) (anchor : Fin f ⊕ Fin n)
    (h : ∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(B f n a col).variation) < ⊤) :
    let U := ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤ := by
  classical
  let : Nonempty (Fin f ⊕ Fin n) := ⟨anchor⟩
  let w (x : Pos f n) := referencePlanar_steinerWeight κ (R • x)
  have hw : Measurable w := (referencePlanar_steinerWeight_measurable κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul R)
  intro U
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ w).trans_lt
    (ENNReal.sum_lt_top.mpr fun π _ => ?_)
  let e := π.symm.sumCongr (Equiv.refl (Fin n))
  let p (x : Pos f n) : Pos f n := x ∘ e
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (e i)
  let μ := B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col
  let c : ℂ := (π.sign : ℂ) / (f.factorial : ℂ)
  change (∫⁻ x, w x ∂(c • μ.map p).variation) < ⊤
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  refine ENNReal.mul_lt_top enorm_lt_top ?_
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
  rw [lintegral_map hw hp]
  have hEq (x : Pos f n) : w (p x) = w x :=
    referencePlanar_steinerWeight_comp_equiv κ e (R • x)
  simp_rw [hEq]
  exact h _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
