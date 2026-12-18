-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasIdentity
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosGas

/-! # The same connected supports in the periodic geometric and fiber gases

Proposition 3.8 [`prop:periodic-fiber`]; §4.1.1 [`sec:canonical-extension`]. A quotient path lifts inside the full
periodic support, with its endpoint allowed to lie in any period sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set SimpleGraph
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+}
local instance supportGraphSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Every quotient edge has a lift starting at the prescribed lift of
its initial endpoint; no intermediate vertex leaves the lifted support. -/
theorem quotientSupportEdge_lift (D : Finset (TransverseTorus n Θ₁ Θ₂))
    {u v : ↥(D : Set (TransverseTorus n Θ₁ Θ₂))}
    (h : ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Adj u v)
    (x : periodicSupportLift D) (hx : QuotientAddGroup.mk x.val = u.val) :
    ∃ y : periodicSupportLift D, QuotientAddGroup.mk y.val = v.val ∧
      (sqStarGraph.induce (periodicSupportLift D)).Adj x y := by
  rcases h.2 with he | ⟨a,b,ha,hb,hab⟩
  · exact False.elim (h.1 he)
  · change (QuotientAddGroup.mk a : TransverseTorus n Θ₁ Θ₂) = u.val at ha
    change (QuotientAddGroup.mk b : TransverseTorus n Θ₁ Θ₂) = v.val at hb
    let y := b+(x.val-a)
    have hy : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) = v.val := by
      change QuotientAddGroup.mk (b+(x.val-a)) = v.val
      rw [QuotientAddGroup.mk_add,QuotientAddGroup.mk_sub,hx,ha,hb,sub_self,add_zero]
    refine ⟨⟨y,by change QuotientAddGroup.mk y ∈ D; rw [hy]; exact v.property⟩,hy,?_⟩
    have htranslate (a b t : Square) : SqStarAdj (a+t) (b+t) ↔ SqStarAdj a b := by
      simp [SqStarAdj,Prod.ext_iff,Prod.add_def]
    have hh := (htranslate a b (x.val-a)).mpr hab
    have hax : a+(x.val-a) = x.val := by abel
    rw [hax] at hh
    exact hh

/-- Entire quotient paths lift inside D, including paths crossing a
period cut or winding around the torus. -/
theorem quotientSupportWalk_lift (D : Finset (TransverseTorus n Θ₁ Θ₂))
    {u v : ↥(D : Set (TransverseTorus n Θ₁ Θ₂))}
    (p : ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Walk u v) :
    ∀ x : periodicSupportLift D, QuotientAddGroup.mk x.val = u.val →
    ∃ y : periodicSupportLift D, QuotientAddGroup.mk y.val = v.val ∧
      Nonempty ((sqStarGraph.induce (periodicSupportLift D)).Walk x y) := by
  induction p with
  | nil => intro x hx; exact ⟨x,hx,⟨.nil⟩⟩
  | cons h p ih =>
    intro x hx
    obtain ⟨y,hy,hxy⟩ := quotientSupportEdge_lift D h x hx
    obtain ⟨z,hz,⟨pyz⟩⟩ := ih y hy
    exact ⟨z,hz,⟨.cons hxy pyz⟩⟩

/-- The fiber's induced quotient connectedness and the geometric
lifted-walk connectedness are exactly equivalent. -/
theorem periodicSupportConnected_iff_quotientGraph (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    PeriodicSupportConnected D ↔
      ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
        (D : Set (TransverseTorus n Θ₁ Θ₂))).Connected := by
  refine ⟨fun h => h.quotientGraph,?_⟩
  intro h
  have hne : D.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.val,x.property⟩
  refine ⟨hne,?_⟩
  intro a b
  have hpa : (QuotientAddGroup.mk a.val : TransverseTorus n Θ₁ Θ₂) ∈ D := a.property
  have hpb : (QuotientAddGroup.mk b.val : TransverseTorus n Θ₁ Θ₂) ∈ D := b.property
  obtain ⟨p⟩ := h.preconnected ⟨_,hpa⟩ ⟨_,hpb⟩
  exact quotientSupportWalk_lift D p a rfl

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
