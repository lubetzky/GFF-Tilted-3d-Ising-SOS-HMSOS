-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Relabelling a finite UV image window at its common lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Extend the lift of one small planar primitive to a section of the
whole quotient. Both colours use the same section on the primitive;
the unconstrained sites use an arbitrary quotient representative. -/
theorem physicalT3_uvShortPlanarInput_exists_section
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (P : RGPlanarPattern)
    (hsmall : (rgPlanarPatternSize P : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    ∃ o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord,
      (∀ z, (o z : HexCoord ⧸ rgPeriodLattice T.basis) = z) ∧
      ∀ x ∈ rgPlanarPatternSupportFinset P, o (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = x.1 := by
  classical
  let V := (rgPlanarPatternSupportFinset P).image Prod.fst
  have hj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (V : Set HexCoord) := by
    refine (torusFirstStep_planarPattern_neighbourChart_injOn D hT P hsmall).mono ?_
    exact Set.subset_union_left
  let o (z : HexCoord ⧸ rgPeriodLattice T.basis) :=
    if h : ∃ x ∈ V, (x : HexCoord ⧸ rgPeriodLattice T.basis) = z then h.choose else z.out
  have hproj z : (o z : HexCoord ⧸ rgPeriodLattice T.basis) = z := by
    unfold o
    split
    · rename_i h
      exact h.choose_spec.2
    · exact Quotient.out_eq _
  refine ⟨o, hproj, ?_⟩
  intro x hx
  have hx' : x.1 ∈ V := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h : ∃ a ∈ V, (a : HexCoord ⧸ rgPeriodLattice T.basis) = (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) :=
    ⟨x.1, hx', rfl⟩
  have hs : o (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) ∈ V := by
    rw [show o (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = h.choose from dif_pos h]
    exact h.choose_spec.1
  exact hj hs hx' (hproj _)

/-- The outgoing orientation fixes which period is added to the image
when the two endpoint representatives change. Both endpoint phases are
included in the equality. -/
theorem physicalT3_outerSiteLine_eq_shiftedLifts
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (colour : Fin 2) (x z : HexCoord) (u v : rgPeriodLattice T.basis) (γ : Γ[T]) :
    let shift := torusFirstStep_periodModeEquiv T (if colour = 0 then v-u else u-v)
    physicalT3OuterSiteLine cut y r colour (x + u.val) (z + v.val) γ =
      physicalT3OuterSiteLine cut y r colour x z (γ + shift) := by
  intro shift
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  let pair (a b : HexCoord) (δ : Γ[T]) :=
    ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ δ.val * f (R (a - b) + δ.val))
  have hp (a b : HexCoord) (p q : rgPeriodLattice T.basis) :
      pair (a+p.val) (b+q.val) γ = pair a b (γ + torusFirstStep_periodModeEquiv T (p-q)) := by
    have harg : R ((a+p.val)-(b+q.val)) + γ.val = R (a-b) + (γ.val + R (p.val-q.val)) := by
      simp only [map_sub, map_add]
      abel
    change ((τ (R (a+p.val)))⁻¹ * τ (R (b+q.val))) *
        (τ⁻¹ γ.val * f (R ((a+p.val)-(b+q.val)) + γ.val)) =
      ((τ (R a))⁻¹ * τ (R b)) *
        (τ⁻¹ (γ.val + R (p.val-q.val)) * f (R (a-b) + (γ.val + R (p.val-q.val))))
    rw [harg]
    simp only [AddChar.inv_apply', sub_eq_add_neg, map_add, map_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev, inv_inv]
    ring
  unfold physicalT3OuterSiteLine physicalTorusOuterOutgoingImage
  by_cases hc : colour = 0
  · simp only [hc, ite_true, decide_true]
    change _ * (_ * pair (z+v.val) (x+u.val) γ) = _ * (_ * pair z x (γ + shift))
    rw [show shift = torusFirstStep_periodModeEquiv T (v-u) by simp only [shift, hc, ite_true],
      hp z x v u]
  · simp only [hc, ite_false, decide_false]
    change _ * (_ * pair (x+u.val) (z+v.val) γ) = _ * (_ * pair x z (γ + shift))
    rw [show shift = torusFirstStep_periodModeEquiv T (u-v) by simp only [shift, hc, ite_false],
      hp x z u v]

/-- Transport exactly the retained image window under a change of
representatives. The same identity applied to the omitted finite
window carries its original signed weight. -/
theorem physicalT3_outerSiteLine_window_eq_shiftedLifts
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) {n : ℕ}
    (colour : Fin n → Fin 2) (x z : Fin n → HexCoord)
    (u v : Fin n → rgPeriodLattice T.basis) (b : ℂ) (W : Finset (Fin n → Γ[T])) :
    let shift i := torusFirstStep_periodModeEquiv T (if colour i = 0 then v i-u i else u i-v i)
    let e : (Fin n → Γ[T]) ≃ (Fin n → Γ[T]) := Equiv.addRight shift
    (∑ γ ∈ W, b * ∏ i, physicalT3OuterSiteLine cut y r (colour i)
      (x i + (u i).val) (z i + (v i).val) (γ i)) =
      ∑ γ ∈ W.map e.toEmbedding, b * ∏ i, physicalT3OuterSiteLine cut y r (colour i)
        (x i) (z i) (γ i) := by
  intro shift e
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro γ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact physicalT3_outerSiteLine_eq_shiftedLifts cut y r (colour i) (x i) (z i) (u i) (v i) (γ i)

/-- Relabelling the ambient and retained windows transports the signed
complement by the same image shift. -/
theorem physicalT3_outerSiteLine_complement_eq_shiftedLifts
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) {n : ℕ}
    (colour : Fin n → Fin 2) (x z : Fin n → HexCoord)
    (u v : Fin n → rgPeriodLattice T.basis) (b : ℂ) (F W : Finset (Fin n → Γ[T])) :
    let shift i := torusFirstStep_periodModeEquiv T (if colour i = 0 then v i-u i else u i-v i)
    let e : (Fin n → Γ[T]) ≃ (Fin n → Γ[T]) := Equiv.addRight shift
    (∑ γ ∈ F \ W, b * ∏ i, physicalT3OuterSiteLine cut y r (colour i)
      (x i + (u i).val) (z i + (v i).val) (γ i)) =
      ∑ γ ∈ F.map e.toEmbedding \ W.map e.toEmbedding,
        b * ∏ i, physicalT3OuterSiteLine cut y r (colour i) (x i) (z i) (γ i) := by
  intro shift e
  rw [← Finset.map_sdiff]
  exact physicalT3_outerSiteLine_window_eq_shiftedLifts cut y r colour x z u v b (F \ W)

end TiltedIsing.Impl.RG.Packet3
