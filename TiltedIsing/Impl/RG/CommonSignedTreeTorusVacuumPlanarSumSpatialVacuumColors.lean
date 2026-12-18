-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # The original vacuum data of a finite color selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The unique choice that keeps no field at any input vertex. -/
def vacuumPlanarSpatialEmptySelection {r : ℕ} (f : Fin r → ℕ) :
    JetKernelOneStepSelections f (fun _ => 0) :=
  fun _ => ⟨∅, Finset.card_empty⟩

/-- Balanced assignments of the two colors to the original complete slots
when every field is contracted. -/
abbrev VacuumPlanarSpatialVacuumColors {r : ℕ} (f : Fin r → ℕ) :=
  { k : (i : Fin r) → Fin (f i) → Bool //
    let role := jetKernelOneStepInputRole (vacuumPlanarSpatialEmptySelection f)
      (fun i j => jetKernelOneStepColorRepresentative (k i j))
    firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack }

private theorem vacuumPlanarSpatial_vacuumSelection_eq {r : ℕ} {f : Fin r → ℕ}
    (S : JetKernelOneStepSelections f (fun _ => 0)) :
    S = vacuumPlanarSpatialEmptySelection f := by
  funext i
  exact Subtype.ext (Finset.card_eq_zero.mp (S i).property)

private theorem vacuumPlanarSpatial_zeroDegrees_eq {r : ℕ} (e : Fin r → ℕ)
    (he : (∑ i, e i) = 0) : e = fun _ => 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero (he ▸ Finset.single_le_sum
    (fun (j : Fin r) _ => Nat.zero_le (e j)) (Finset.mem_univ i))

/-- The original native vacuum datum has exactly one retained-selection
fiber for each balanced color assignment and positive even degree tuple. -/
noncomputable def vacuumPlanarSpatialVacuumDatumEquiv (r : ℕ) :
    SourceRGVacuumColorDatum (r+1) ≃
      Σ d : {d : Fin (r+1) → ℕ // ∀ i, Even (d i + 2)},
        VacuumPlanarSpatialVacuumColors (fun i => d.val i + 2) where
  toFun D := ⟨⟨D.degree, D.even⟩, ⟨D.color, by
    have hz : (∑ i, D.retained i) = 0 :=
      (jetKernelOneStepInputRole_external_count D.selection _).symm.trans D.vacuum
    have he := vacuumPlanarSpatial_zeroDegrees_eq D.retained hz
    cases D with
    | mk hp degree retained selection color balanced vacuum even =>
      dsimp only at he ⊢
      subst retained
      rw [vacuumPlanarSpatial_vacuumSelection_eq selection] at balanced
      exact balanced⟩⟩
  invFun dk :=
    { arity_pos := Nat.succ_pos r
      degree := dk.1.val
      retained := fun _ => 0
      selection := vacuumPlanarSpatialEmptySelection _
      color := dk.2.val
      balanced := dk.2.property
      vacuum := by rw [jetKernelOneStepInputRole_external_count]; simp
      even := dk.1.property }
  left_inv D := by
    have hz : (∑ i, D.retained i) = 0 :=
      (jetKernelOneStepInputRole_external_count D.selection _).symm.trans D.vacuum
    have he := vacuumPlanarSpatial_zeroDegrees_eq D.retained hz
    cases D with
    | mk hp degree retained selection color balanced vacuum even =>
      dsimp only at he
      subst retained
      have hs := vacuumPlanarSpatial_vacuumSelection_eq selection
      subst selection
      rfl
  right_inv dk := by
    rcases dk with ⟨⟨d, hd⟩, ⟨k, hk⟩⟩
    rfl

/-- Parametrize the original slot assignments of a field-free native datum
by the complete internal word. The map is a permutation of slots and never
identifies two slots with equal field labels or equal positions. -/
@[expose] noncomputable def vacuumPlanarSpatialVacuumOccurrenceEquiv {r : ℕ}
    (d : SourceRGVacuumColorDatum r) (X : Type*) :
    ((i : Fin r) → Fin (d.degree i + 2) → X) ≃
      (let role := jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
        let q := firstTreeRoleCount role .fastBlack
        Fin (q + q) → X) := by
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let q := firstTreeRoleCount role .fastBlack
  let σ := firstTreeBalancedRoleEnum role d.balanced
  let E := (jetKernelOneStepInputEnum (fun i => d.degree i+2)).trans σ.symm
  have h : q + q + firstTreeRoleCount role .external = q + q := by
    rw [show firstTreeRoleCount role .external = 0 from d.vacuum, Nat.add_zero]
  let e := E.trans (finCongr h)
  exact (Equiv.piCurry (fun (_ : Fin r) _ => X)).symm.trans
    (Equiv.arrowCongr e (Equiv.refl X))

/-- Sum the finite empty-retained terms using the same balanced color fiber
as the canonical native vacuum datum. The choice of the role-bound proof
has no effect on the summand. -/
theorem vacuumPlanarSpatial_sum_vacuumColors {r : ℕ} (f : Fin r → ℕ)
    (F : ∀ (e : Fin r → ℕ) (S : JetKernelOneStepSelections f e)
      (k : (i : Fin r) → Fin (f i) → Bool),
      let role := jetKernelOneStepInputRole S
        (fun i j => jetKernelOneStepColorRepresentative (k i j))
      (firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) → ℂ) :
    (∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i+1))},
      ∑ S : JetKernelOneStepSelections f e.val,
        ∑ k : (i : Fin r) → Fin (f i) → Bool,
          if (∑ i, e.val i) = 0 then
            let role := jetKernelOneStepInputRole S
              (fun i j => jetKernelOneStepColorRepresentative (k i j))
            if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
              F e.val S k h else 0
          else 0) =
      ∑ k : VacuumPlanarSpatialVacuumColors f,
        F (fun _ => 0) (vacuumPlanarSpatialEmptySelection f) k.val k.property := by
  classical
  let e₀ : {e // e ∈ Fintype.piFinset (fun i : Fin r => Finset.range (f i+1))} :=
    ⟨fun _ => 0, Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.succ_pos _))⟩
  rw [Finset.sum_eq_single e₀]
  · simp only [e₀, Finset.sum_const_zero, ↓reduceIte]
    rw [Finset.sum_eq_single (vacuumPlanarSpatialEmptySelection f)]
    · rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      let p (k : (i : Fin r) → Fin (f i) → Bool) :=
        let role := jetKernelOneStepInputRole (vacuumPlanarSpatialEmptySelection f)
          (fun i j => jetKernelOneStepColorRepresentative (k i j))
        firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      let E : {k // k ∈ Finset.univ.filter p} ≃ VacuumPlanarSpatialVacuumColors f :=
        Equiv.subtypeEquivRight (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, p])
      exact E.sum_comp (fun k => F (fun _ => 0) (vacuumPlanarSpatialEmptySelection f) k.val k.property)
    · intro S _ hS
      exact (hS (vacuumPlanarSpatial_vacuumSelection_eq S)).elim
    · simp
  · intro e _ he
    have hsum : (∑ i, e.val i) ≠ 0 := fun h =>
      he (Subtype.ext (vacuumPlanarSpatial_zeroDegrees_eq e.val h))
    simp [hsum]
  · simp

end TiltedIsing.Impl.RG.Packet3

