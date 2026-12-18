-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRoleReindex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryReindex
import Mathlib.Tactic

/-! # The regular planar history transport before summing absolute values -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem fieldRoleCount_eq_of_reindex {n m : ℕ}
    {r : Fin n → FirstTreeFieldRole} {s : Fin m → FirstTreeFieldRole}
    (e : Fin n ≃ Fin m) (he : ∀ j, s (e j) = r j) (c : FirstTreeFieldRole) :
    firstTreeRoleCount r c = firstTreeRoleCount s c :=
  Fintype.card_congr (e.subtypeEquiv (fun j => by rw [he j]))

/-- A regular lift maps a retained choice to the corresponding choice
in the original planar word. Both fast colour blocks and the emitted
block follow the same equivalence of occurrences. -/
theorem physicalField_choiceEmbedding_of_slotEquiv
    {n m : ℕ} (colour : Fin n → Bool) (colour' : Fin m → Bool)
    (e : Fin n ≃ Fin m) (he : ∀ j, colour' (e j) = colour j) :
    ∃ E : TorusFirstStepBBFChoice colour ↪ TorusFirstStepBBFChoice colour',
      ∀ i,
        let r := firstTreeChoiceRole colour i.val
        let s := firstTreeChoiceRole colour' (E i).val
        ∃ B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount s .fastBlack),
        ∃ A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external),
          (∀ j, e (firstTreeRoleBlackSlot r i.property j) =
            firstTreeRoleBlackSlot s (E i).property (B j)) ∧
          (∀ j, e (firstTreeRoleWhiteSlot r i.property j) =
            firstTreeRoleWhiteSlot s (E i).property (W j)) ∧
          (∀ j, e (firstTreeRoleExternalSlot r i.property j) =
            firstTreeRoleExternalSlot s (E i).property (A j)) := by
  classical
  let choice (i : TorusFirstStepBBFChoice colour) := i.val.map e.toEmbedding
  have hr (i : TorusFirstStepBBFChoice colour) (j : Fin n) :
      firstTreeChoiceRole colour' (choice i) (e j) = firstTreeChoiceRole colour i.val j := by
    have hm : e j ∈ choice i ↔ j ∈ i.val := by
      simp [choice]
    simp only [firstTreeChoiceRole, hm, he j]
  let E : TorusFirstStepBBFChoice colour ↪ TorusFirstStepBBFChoice colour' :=
    ⟨fun i => ⟨choice i, (fieldRoleCount_eq_of_reindex e (hr i) .fastWhite).symm.trans
      (i.property.trans (fieldRoleCount_eq_of_reindex e (hr i) .fastBlack))⟩,
      fun i k eq => Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val eq))⟩
  refine ⟨E, ?_⟩
  intro i r s
  obtain ⟨B, W, hB, hW⟩ := vacuumPlanar_roleSlots_equiv_of_role e (hr i) i.property (E i).property
  let rA := firstTreeRoleFibreEnum r .external rfl
  let sA := firstTreeRoleFibreEnum s .external rfl
  have heRole (j : Fin n) : s (e j) = r j := hr i j
  let eA : {j // r j = .external} ≃ {j // s j = .external} :=
    e.subtypeEquiv (fun j => by rw [heRole j])
  let A := rA.trans (eA.trans sA.symm)
  refine ⟨B, W, A, hB, hW, fun j => ?_⟩
  have hslot {N : ℕ} (ρ : Fin N → FirstTreeFieldRole)
      (hρ : firstTreeRoleCount ρ .fastWhite = firstTreeRoleCount ρ .fastBlack)
      (k : Fin (firstTreeRoleCount ρ .external)) :
      (firstTreeRoleFibreEnum ρ .external rfl k).val = firstTreeRoleExternalSlot ρ hρ k := by
    simp [firstTreeRoleExternalSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv]
  rw [← hslot r i.property, ← hslot s (E i).property]
  exact (congrArg Subtype.val (sA.apply_symm_apply (eA (rA j)))).symm

private theorem exp_contractionLength_eq_covarianceProduct {q r : ℕ}
    (dist : Matrix (Fin q) (Fin q) ℝ) (h : ContractionHistory q r) :
    (Real.exp (vacuumPlanarContractionLength dist h) : ℂ) =
      contractionCovarianceProduct (fun i j => (Real.exp (dist i j) : ℂ)) h := by
  induction r generalizing q with
  | zero => simp [vacuumPlanarContractionLength, contractionCovarianceProduct]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      let dist' := dist.submatrix i.succAbove j.succAbove
      change (Real.exp (dist i j + vacuumPlanarContractionLength dist' h) : ℂ) =
        (Real.exp (dist i j) : ℂ) *
          contractionCovarianceProduct (fun a b => (Real.exp (dist' a b) : ℂ)) h
      rw [Real.exp_add, Complex.ofReal_mul, ih]

/-- The same embedding of compatible histories preserves every selected
line product and the native absolute residual. In particular the line
product can use a reserve while the residual keeps the unweighted
covariance. -/
theorem physicalField_historyEmbedding_of_colourEquivs
    {q q' : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Fin q ≃ Fin q') (vb vw : Fin q' → V)
    (bl wl : Fin q → V) (hb : bl = vb ∘ b) (hw : wl = vw ∘ w) :
    let X := {h // h ∈ compatibleContractionHistories S.toList bl wl}
    let Y := {h // h ∈ compatibleContractionHistories S.toList vb vw}
    ∃ E : X ↪ Y, ∀ (h : X),
      (∀ C : Matrix (Fin q') (Fin q') ℂ,
        contractionCovarianceProduct (C.submatrix b w) h.val =
          contractionCovarianceProduct C (E h).val ∧
        ‖outerResidualIntegral S bl wl h.val (C.submatrix b w)‖ =
          ‖outerResidualIntegral S vb vw (E h).val C‖) ∧
      ∀ dist : Matrix (Fin q') (Fin q') ℝ,
        vacuumPlanarContractionLength (dist.submatrix b w) h.val =
          vacuumPlanarContractionLength dist (E h).val := by
  classical
  subst bl wl
  have hq : q = q' := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  subst q'
  intro X Y
  have hex (h : X) : ∃ z : Y,
      contractionHistoryBlack z.val = (contractionHistoryBlack h.val).map b ∧
      contractionHistoryWhite z.val = (contractionHistoryWhite h.val).map w ∧
      ∀ C : Matrix (Fin q) (Fin q) ℂ,
        contractionCovarianceProduct (C.submatrix b w) h.val = contractionCovarianceProduct C z.val ∧
        ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h.val (C.submatrix b w)‖ =
          ‖outerResidualIntegral S vb vw z.val C‖ := by
    obtain ⟨z, hb, hw, B, W, hB, hW⟩ :=
      vacuumPlanar_contractionHistory_exists_reindex_residual b.toEmbedding w.toEmbedding h.val
    have hcomp := (Finset.mem_filter.mp h.property).2
    have hz : z ∈ compatibleContractionHistories S.toList vb vw := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [jetKernelOneStep_history_compatible_slots] at hcomp ⊢
      simpa only [hb, hw, List.zipWith_map, Function.comp_def, Equiv.toEmbedding_apply] using hcomp
    refine ⟨⟨z,hz⟩, hb, hw, fun C => ⟨?_, ?_⟩⟩
    · simp only [jetKernelOneStep_history_covariance_slots, hb, hw, List.zipWith_map,
        Matrix.submatrix_apply, Equiv.toEmbedding_apply]
    · exact vacuumPlanar_outerResidualIntegral_norm_eq_of_reindex S b.toEmbedding w.toEmbedding
        vb vw C h.val z B W hB hW
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro h k hfk
    apply Subtype.ext
    apply jetKernelOneStep_history_slots_injective
    refine Prod.ext ?_ ?_
    · apply (List.map_injective_iff.mpr b.injective)
      rw [← (hf h).1, ← (hf k).1, hfk]
    · apply (List.map_injective_iff.mpr w.injective)
      rw [← (hf h).2.1, ← (hf k).2.1, hfk]
  refine ⟨⟨f,hinj⟩, fun h => ⟨(hf h).2.2, fun dist => ?_⟩⟩
  have hp := ((hf h).2.2 (fun i j => (Real.exp (dist i j) : ℂ))).1
  apply Real.exp_injective
  apply Complex.ofReal_injective
  rw [exp_contractionLength_eq_covarianceProduct, exp_contractionLength_eq_covarianceProduct]
  exact hp

end TiltedIsing.Impl.RG.Packet3

