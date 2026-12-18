-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedBudgetPremise
public import TiltedIsing.Impl.Tetris.ActivitiesPositiveBudget

/-!
# The actual positive-budget set attached to P

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: the reference plaquettes W=P are represented on the
`ReferencePlaquette` carrier, without changing their cardinality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

theorem PlanarFootprintReference.spin_eq_sosSpin (φ : PlanarFootprintReference) :
    φ.spin = sosSpin (TiltedIsing.columnHeight φ.spin) := by
  funext c
  exact footprintStack_graph φ.spin φ.monotone (φ.ends 2) (c.1,c.2.1) c.2.2

/-- Reference plaquettes on the graph-height carrier are exactly the
actual monotone surface faces (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def PlanarFootprintReference.referenceSurfaceEquiv (φ : PlanarFootprintReference) :
    ReferencePlaquette (sosSpin (TiltedIsing.columnHeight φ.spin)) ≃ SurfacePlaquette φ.spin where
  toFun q := ⟨q.val,by
    have hd : φ.spin q.val.1 ≠ φ.spin (q.val.1 + TiltedIsing.unitVec q.val.2) := by
      have hh := q.property
      change sosSpin (TiltedIsing.columnHeight φ.spin) q.val.1 ≠
        sosSpin (TiltedIsing.columnHeight φ.spin) (q.val.1 + TiltedIsing.unitVec q.val.2) at hh
      intro heq
      exact hh ((congrFun φ.spin_eq_sosSpin q.val.1).symm.trans
        (heq.trans (congrFun φ.spin_eq_sosSpin (q.val.1 + TiltedIsing.unitVec q.val.2))))
    have hm := φ.monotone (q.val.1 + TiltedIsing.unitVec q.val.2) q.val.2
    have he : q.val.1 + TiltedIsing.unitVec q.val.2 - TiltedIsing.unitVec q.val.2 = q.val.1 := by abel
    rw [he] at hm
    cases h0 : φ.spin q.val.1 <;>
      cases h1 : φ.spin (q.val.1 + TiltedIsing.unitVec q.val.2) <;>
      simp_all [IsSurfacePlaquette]⟩
  invFun q := ⟨q.val,by
    change sosSpin (TiltedIsing.columnHeight φ.spin) q.val.1 ≠
      sosSpin (TiltedIsing.columnHeight φ.spin) (q.val.1 + TiltedIsing.unitVec q.val.2)
    rw [← φ.spin_eq_sosSpin, q.property.1,q.property.2]
    decide⟩
  left_inv := by intro q; rfl
  right_inv := by intro q; rfl

/-- Projection of a reference-budget plaquette to the tiling. -/
def budgetPlaquetteTile (φ : PlanarFootprintReference)
    (q : ReferencePlaquette (sosSpin (TiltedIsing.columnHeight φ.spin))) :
    HexVertex × HexVertex := surfacePlaquetteEdge φ.spin (φ.referenceSurfaceEquiv q)

theorem budgetPlaquetteTile_injective (φ : PlanarFootprintReference) :
    Function.Injective (budgetPlaquetteTile φ) := by
  intro q r h
  exact φ.referenceSurfaceEquiv.injective
    ((monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1 h)

/-- The actual budget plaquette set W=P, the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
def patternBudgetSet (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)) :
    Finset (ReferencePlaquette (sosSpin (TiltedIsing.columnHeight φ.spin))) :=
  (P.finite_toSet.preimage (budgetPlaquetteTile_injective φ).injOn).toFinset

@[simp] theorem mem_patternBudgetSet (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex))
    (q : ReferencePlaquette (sosSpin (TiltedIsing.columnHeight φ.spin))) :
    q ∈ patternBudgetSet φ P ↔ budgetPlaquetteTile φ q ∈ P := Set.Finite.mem_toFinset _

theorem patternBudgetSet_card (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling) : (patternBudgetSet φ P).card = P.card := by
  apply Finset.card_bij (fun q _ => budgetPlaquetteTile φ q)
  · intro q hq
    exact (mem_patternBudgetSet φ P q).mp hq
  · intro q hq r hr he
    exact budgetPlaquetteTile_injective φ he
  · intro e he
    obtain ⟨q,hq⟩ := hP he
    refine ⟨φ.referenceSurfaceEquiv.symm q,?_,?_⟩
    · apply (mem_patternBudgetSet φ P _).mpr
      simpa only [budgetPlaquetteTile, Equiv.apply_symm_apply, hq] using he
    · simpa only [budgetPlaquetteTile, Equiv.apply_symm_apply] using hq

/-- The geometric source premise discharges the actual
`IsBudgetSupport` required by the numerical estimate. -/
theorem mixedSummand_isBudgetSupport (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F)
    (D : Finset Square) (hD : D ∈ F) :
    IsBudgetSupport (TiltedIsing.columnHeight φ.spin) (patternBudgetSet φ P) D := by
  refine ⟨(hF.2.1 D hD).1,(hF.2.1 D hD).2,?_⟩
  intro q hi
  apply (mem_patternBudgetSet φ P q).mpr
  exact (mixedEnvelopes_positiveBudgetPremise φ β hR P F hF D hD).2
    (φ.referenceSurfaceEquiv q) hi

end
end TiltedIsing.Impl.Lozenge
