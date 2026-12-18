-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAbsolute
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRows
import Mathlib.Tactic

/-! # Joint absolute mass on the regular projection fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- On the complete projection fibre the planar tuple determines the
quotient tuple. This changes the sigma order without changing any
history or relative source image. -/
@[expose] noncomputable def vacuumRegularPlanarCutoffHistory_fibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (k : ℕ) :
    VacuumRegularPlanarCutoffHistory D hT e k ≃
      (Σ a : Fin 2 → Fin (k+1),
        Σ u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u},
          VacuumTorusTupleHistory (vacuumRegularPlanarTupleProject D T hT e a u).val) where
  toFun u := ⟨u.1.1,u.2.val,u.2.property.symm ▸ u.1.2.2⟩
  invFun v := ⟨⟨v.1,vacuumRegularPlanarTupleProject D T hT e v.1 v.2.1,v.2.2⟩,⟨v.2.1,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a,p,h⟩,u,hu⟩
    let q := vacuumRegularPlanarTupleProject D T hT e a u
    have hcast (p' : VacuumRegularTorusAllocatedTuple D T e a) (eq : q = p')
        (h' : VacuumTorusTupleHistory p'.val) :
        (⟨⟨a,q,eq.symm ▸ h'⟩,⟨u,rfl⟩⟩ : VacuumRegularPlanarCutoffHistory D hT e k) =
          ⟨⟨a,p',h'⟩,⟨u,eq⟩⟩ := by
      cases eq
      rfl
    exact hcast p hu h
  right_inv := by rintro ⟨a,u,h⟩; rfl

/-- The original majorant supplies joint absolute convergence for the
regular projection-fibre evaluator as well as the omitted component.
The regular sum is taken at the same two absorbed cutoffs. -/
theorem VacuumBarePlanarJointAbsoluteMass.regular
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (habs : VacuumBarePlanarJointAbsoluteMass D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)) :
    Summable (fun v : Fin 2 × (Σ k, VacuumRegularPlanarCutoffHistory D hT e k) =>
      ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
        v.2.2.1.1 v.2.2.1.2.1 v.2.2.1.2.2 v.2.2.2 v.1‖) := by
  let I := Σ r, VacuumFullPlanarCutoffHistory T (Subtype.val ∘ e) r
  let R := Σ r, VacuumRegularPlanarCutoffHistory D hT e r
  let row (j : Fin 2) (v : I) := physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights
      S O (Subtype.val ∘ e) v.2.1 v.2.2.1 v.2.2.2 j
  let reg (j : Fin 2) (v : R) := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
    v.2.1.1 v.2.1.2.1 v.2.1.2.2 v.2.2 j
  obtain ⟨bound,hbound,hrow⟩ := habs.1
  have hab (j : Fin 2) : Summable (fun v => ‖row j v‖) :=
    hbound.of_nonneg_of_le (fun _ => norm_nonneg _) (hrow j)
  have hreg (j : Fin 2) : Summable (fun v => ‖reg j v‖) := by
    have hm : (∑' v, ENNReal.ofReal ‖reg j v‖) ≤ ∑' v, ENNReal.ofReal ‖row j v‖ := by
      rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← (vacuumRegularPlanarCutoffHistory_fibreEquiv D hT e k).symm.tsum_eq,
        ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro a
      rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      calc
        _ ≤ ∑' u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u},
            ∑' h : VacuumBarePlanarHistory u.val.val.1, ENNReal.ofReal ‖row j ⟨k,a,u.val,h⟩‖ := by
          apply ENNReal.tsum_le_tsum
          intro u
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite]
          apply ENNReal.ofReal_le_ofReal
          exact physicalVacuumPlanarCutoff_historyMass_le_original D β ξ hT cut S O e a
            (vacuumRegularPlanarTupleProject D T hT e a u) ⟨u,rfl⟩ j
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun u : VacuumPlanarTuple T (Subtype.val ∘ e) a =>
            ∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal ‖row j ⟨k,a,u,h⟩‖)
    have hn := ENNReal.summable_toReal
      (ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hab j) ▸ ENNReal.ofReal_ne_top) hm)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  exact (summable_prod_of_nonneg (fun v : Fin 2 × R => norm_nonneg (reg v.1 v.2))).mpr
    ⟨hreg, Summable.of_finite⟩

end TiltedIsing.Impl.RG.Packet3

