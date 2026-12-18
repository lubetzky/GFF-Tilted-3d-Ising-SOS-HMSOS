-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeSum
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient
import all TiltedIsing.Impl.Reference.GMT17PureLocalProjectedVacuum
import Mathlib.Tactic

/-! # Ordered split-colour words for the finite native C.3 restart -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open scoped BigOperators

/-- The native slot of a slow generator in split-colour mode coordinates. -/
def packet7C3SplitIndex {m : ℕ} (i : Fin (4*m)) (hi : InPhiBlock i) : Fin (2*m) :=
  ⟨(if i.val % 2 = 0 then 0 else m) + i.val / 2, by
    change i.val < 2*m at hi
    split_ifs <;> omega⟩

private theorem splitModeGen_single_eq {m : ℕ} (i : Fin (4*m)) (hi : InPhiBlock i) :
    splitModeGen m (Pi.single i 1) = Pi.single (packet7C3SplitIndex i hi) 1 := by
  rw [single_eq_basisFun, splitModeGen, Module.Basis.constr_basis]
  change i.val < 2*m at hi
  rw [dite_eq_left hi]
  by_cases h : i.val % 2 = 0
  · simp only [h, ite_true, blackVector, packet7C3SplitIndex, zero_add]
    rfl
  · simp only [h, ite_false, whiteVector, packet7C3SplitIndex]

/-- Only even, wholly slow exterior words can supply an incoming
vertex in the ordered expansion of an even native shell input. -/
abbrev Packet7C3SlowWords (m : ℕ) :=
  {S : Finset (Fin (4*m)) // Even S.card ∧ ∀ i ∈ S, InPhiBlock i}

/-- The split-colour label of each slot, in the native basis order. -/
def packet7C3SplitWord {m : ℕ} (S : Packet7C3SlowWords m) (i : Fin S.val.card) :
    Fin (2*m) :=
  packet7C3SplitIndex (S.val.orderEmbOfFin rfl i)
    (S.property.2 _ (Finset.orderEmbOfFin_mem _ _ _))

open Classical in
/-- Expanding the prepared field polynomial in native basis order
keeps its coordinate as the vertex weight. The split map kills old fast
slots and does not reorder the slots in an exterior product. -/
theorem packet7C3_splitMode_eq_sum_orderedWords_of_even {m : ℕ} (V : Alg m)
    (hEven : ∀ S : Finset (Fin (4*m)), ¬ Even S.card → (basis m).coord S V = 0) :
    ExteriorAlgebra.map (splitModeGen m) V =
      ∑ S : Packet7C3SlowWords m, (basis m).coord S.val V •
        ExteriorAlgebra.ιMulti ℂ S.val.card (fun i => Pi.single (packet7C3SplitWord S i) 1) := by
  classical
  let f (S : Finset (Fin (4*m))) := (basis m).coord S V •
    ExteriorAlgebra.map (splitModeGen m) (basis m S)
  have hsum : ExteriorAlgebra.map (splitModeGen m) V = ∑ S, f S := by
    conv_lhs => rw [← (basis m).sum_repr V]
    simp only [map_sum, map_smul, f, Module.Basis.coord_apply]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S => Even S.card ∧ ∀ i ∈ S, InPhiBlock i) f]
  have hz : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (4*m)) =>
      ¬ (Even S.card ∧ ∀ i ∈ S, InPhiBlock i)), f S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hS := (Finset.mem_filter.mp hS).2
    by_cases h : Even S.card
    · obtain ⟨j, hj, hfast⟩ :=
        not_forall₂.mp (fun hslow => hS ⟨h,hslow⟩)
      have hmem : j ∈ Finset.univ.image (S.orderEmbOfFin rfl) := by
        rwa [Finset.image_orderEmbOfFin_univ]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      unfold f
      rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
      have hv : splitModeGen m (Pi.single j 1) = 0 := by
        rw [single_eq_basisFun, splitModeGen, Module.Basis.constr_basis]
        exact dite_eq_right hfast
      rw [(ExteriorAlgebra.ιMulti ℂ S.card).map_coord_zero i
        (by simpa only [Function.comp_apply, hi] using hv), smul_zero]
    · simp only [f, hEven S h, zero_smul]
  rw [hz, add_zero]
  rw [Finset.sum_subtype (p := fun S => Even S.card ∧ ∀ i ∈ S, InPhiBlock i) _ (by simp) f]
  apply Fintype.sum_congr
  intro S
  unfold f
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  apply congrArg (ExteriorAlgebra.ιMulti ℂ S.val.card)
  funext i
  exact splitModeGen_single_eq _ _

/-- The actual native log order is the diagonal site coefficient for
the same interleaved input, with slow output embedded back in its
original carrier. This holds before any cutoff or volume limit. -/
theorem packet7C3_stepLogCoefficient_eq_diagonalSite {m : ℕ} (C : Fin m → ℂ)
    (V : Alg m) (r : ℕ) :
    stepLogCoefficient C (substitute V) (r+1) =
      embedSplitModes m
        (siteMixedLogCoefficient (Matrix.diagonal C) (fun _ : Fin (r+1) =>
          ExteriorAlgebra.map (splitModeGen m) V)) := by
  rw [substitute_eq_splitMode V, stepLogCoefficient_eq_site, siteCov_identityModeProbe]
  rfl

end TiltedIsing.Impl.Reference
