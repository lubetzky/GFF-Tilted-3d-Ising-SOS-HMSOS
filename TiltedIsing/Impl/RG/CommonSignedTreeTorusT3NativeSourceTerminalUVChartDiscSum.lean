-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWordBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesReadout

/-! # Absolute testing of signed chart words on one source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The finite-subsums rooted budget yields absolute convergence at every
amplitude in the same closed support disc. -/
theorem physicalT3_rootedSourceTerm_summable_norm_of_budget
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m+1) → E) → Type*}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {R b : ℝ}
    (row : PhysicalT3RootedSourceIndex E I → B)
    (hBudget : PhysicalT3RootedSourceBudget R b row)
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    Summable (fun i => ‖physicalT3RootedSourceTerm row X i‖) := by
  apply summable_of_sum_le (fun _ => norm_nonneg _)
  intro U
  exact (Finset.sum_le_sum fun i _ =>
    physicalT3_rootedSourceTerm_norm_weight row hX i).trans (hBudget U)

/-- Sum the signed wordwise defect on the common chart and source disc.
The same index and source amplitude are used on both sides. -/
theorem physicalT3_rootedSourceChart_sub_norm_le_of_wordwise
    (Γ : AddSubgroup (ℤ × ℤ))
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m+1) → E) → Type*}
    {R b C bTorus : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hRadius : (E.card : ℝ) * R * C ≤ 1/2)
    (torus plane : PhysicalT3RootedSourceIndex E I → SourcedJetChart Γ)
    (hWord : ∀ m w (U : Finset (I m w)),
      ∑ i ∈ U, ‖torus ⟨m,w,i⟩ - plane ⟨m,w,i⟩‖ ≤ b * C^(m+1))
    (hTorus : PhysicalT3RootedSourceBudget R bTorus torus)
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    ‖(∑' i, physicalT3RootedSourceTerm torus X i) -
      (∑' i, physicalT3RootedSourceTerm plane X i)‖ ≤ b := by
  let diff := fun i => torus i - plane i
  have hd := physicalT3_rootedSourceBudget_of_wordwise hR hb hC hRadius diff hWord
  have hs := (physicalT3_rootedSourceTerm_summable_norm_of_budget diff hd hX).of_norm
  have ht := (physicalT3_rootedSourceTerm_summable_norm_of_budget torus hTorus hX).of_norm
  have hpoint (i : PhysicalT3RootedSourceIndex E I) :
      physicalT3RootedSourceTerm diff X i =
        physicalT3RootedSourceTerm torus X i - physicalT3RootedSourceTerm plane X i := by
    simp only [physicalT3RootedSourceTerm, diff, smul_sub]
  have hp : Summable (physicalT3RootedSourceTerm plane X) :=
    (ht.sub hs).congr fun i => by rw [hpoint, sub_sub_cancel]
  rw [← ht.tsum_sub hp, ← tsum_congr hpoint]
  exact physicalT3_rootedSourceTerm_norm_le diff hd hX hs.hasSum

end TiltedIsing.Impl.RG.Packet3
