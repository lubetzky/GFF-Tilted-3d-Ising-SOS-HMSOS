-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarFiber

/-! # Embedded planar and quotient fiber states

The state correspondence required by the proof of Lemma 4.10 [`lem:periodic-locality`]. These helpers
retain actual configurations and exact supports. Energy and geometric
pattern tests are separate obligations for coefficient agreement.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The extended planar preimage has exactly the projected finite support. -/
theorem planarPeriodicFiber_support (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (σ : Cube → Bool) (hσ : IsAdmissiblePreimage σ h.val)
    (hs : PlaneDiffSupport σ h.val = (S : Set Square)) :
    quotientFiberDefectSupport Q h (planarPeriodicFiber Q h S hS σ hσ hs) =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) := by
  let τ := planarPeriodicFiber Q h S hS σ hσ hs
  have hl := quotientFiberDefectSupport_lift_set Q h τ
  have ha := planarPeriodicExtension_agrees Q h S hS σ hs
  ext v
  constructor
  · intro hv
    let x := quotientSiteRepresentative Q v
    have hx : x ∈ PlaneDiffSupport τ.val h.val := by
      change quotientSiteRepresentative Q v ∈ PlaneDiffSupport τ.val h.val
      exact hv
    by_contra hn
    have hn' : QuotientAddGroup.mk (s := Q.periods) x ∉
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) := by
      simpa [x, quotientSiteRepresentative_spec] using hn
    apply hx
    funext z
    change planarPeriodicExtension Q h S σ (x.1, x.2, z) = sosSpin h.val (x.1, x.2, z)
    exact dif_neg hn'
  · rintro ⟨y, hy, he⟩
    have hyσ : y ∈ PlaneDiffSupport σ h.val := by rwa [hs]
    have hyτ : y ∈ PlaneDiffSupport τ.val h.val := by
      change column τ.val y ≠ column (sosSpin h.val) y
      have hcol : column τ.val y = column σ y := by
        funext z
        exact ha _ (support_mem_nbhd1 S hy)
      rwa [hcol]
    rw [hl] at hyτ
    change QuotientAddGroup.mk (s := Q.periods) y ∈ quotientFiberDefectSupport Q h τ at hyτ
    rwa [he] at hyτ

/-- Weight-free state correspondence in an embedded support chart. The
chart premise is to be derived from the small-pattern diameter hypothesis,
not added to the source locality statement. -/
def quotientPlanarFiberEquiv (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S) :
    {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)} ≃
    {σ : Cube → Bool // IsAdmissiblePreimage σ h.val ∧
      PlaneDiffSupport σ h.val = (S : Set Square)} where
  toFun s := ⟨replaceDefectExterior h.val S s.val.val,
    quotientFiber_planarIsolation_admissible Q h S hS s.val s.property,
    (defectSupport_eq_planeDiffSupport _ _
      (quotientFiber_planarIsolation_admissible Q h S hS s.val s.property)).symm.trans
        (quotientFiber_planarIsolation_support Q h S hS s.val s.property)⟩
  invFun σ := ⟨planarPeriodicFiber Q h S hS σ.val σ.property.1 σ.property.2,
    planarPeriodicFiber_support Q h S hS σ.val σ.property.1 σ.property.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact planarPeriodicExtension_isolation Q h S s.val s.property
  right_inv σ := by
    apply Subtype.ext
    exact planarIsolation_extension Q h S hS σ.val σ.property.2

end
end TiltedIsing.Impl.RG

