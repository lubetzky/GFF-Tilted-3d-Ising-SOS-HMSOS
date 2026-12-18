-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFastDuplicates
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectionTree
import Mathlib.Tactic

/-! # Finite support-tree control of a resolved second-shell parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

/-- Finite support-tree bound on the fast roles only. Distinguishable
external occurrences carry spectator probes, so repeated external
positions or labels do not affect the support count. -/
theorem planeConnectedPfaffian_norm_le_tree_of_gram_of_fast_injective {s m N : ℕ}
    (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg)
    (index : PlaneSlot D.degree ≃ Fin N) (G : Leg → Leg → ℂ)
    (hskew : ∀ a b, G a b = -G b a)
    (u v : Leg → CorrectGramSpace) (γ : ℝ)
    (hgram : ∀ a b, G a b / 2 = ⟪u a, v b⟫_ℂ)
    (hu : ∀ a, ‖u a‖ ≤ γ) (hv : ∀ a, ‖v a‖ ≤ γ)
    (k : Leg → Leg → ℝ≥0∞) (hsymm : ∀ a b, k a b = k b a)
    (hline : ∀ a b : PlaneSlot D.degree,
      ENNReal.ofReal ‖G (planeDatumLeg D w a) (planeDatumLeg D w b) / 2‖ ≤
        k (planeDatumLeg D w a) (planeDatumLeg D w b))
    (huniq : Set.InjOn (fun a : PlaneSlot D.degree => (a.1, planeDatumLeg D w a))
      ((Set.range D.external)ᶜ)) :
    let S (i : Fin (s + 1)) :=
      Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩
    ENNReal.ofReal ‖planeConnectedPfaffian G D w‖ ≤
      ENNReal.ofReal ((2 * max 1 γ) ^ N) *
        ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin s, firstTreeSupportEdge (fun x y => 2 * k x y)
            (S (firstTreeLabelledParent T j)) (S j.succ) := by
  let S (i : Fin (s + 1)) :=
    Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩
  let trees := ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin s, firstTreeSupportEdge (fun x y => 2 * k x y)
      (S (firstTreeLabelledParent T j)) (S j.succ)
  let F := planeSelectionOccurrenceFamily D index
  let C := planeSelectionCovariance D w index G
  let e := fun i : Fin (2 * (m + 1)) => (Pi.single i 1 : GeneratorSpace (m + 1))
  let leg := fun i : Fin N => planeDatumLeg D w (index.symm i)
  let E := fun i : Fin N => (planeSelectionVector D index e (index.symm i)).2
  let P := (monomialBasis (m + 1)).coord Finset.univ
  let B := max 1 γ
  let A := Finset.univ.filter
    (fun χ : Finset (Fin N) => ∀ i, index.symm i ∈ Set.range D.external → i ∈ χ)
  let z (χ : Finset (Fin N)) :=
    P (gaussianCovarianceJointCumulant C
      (F.insertion (firstTreeRoleVectors (planeSelectionRole D index χ) id id E)))
  have hp : ‖planeConnectedPfaffian G D w‖ = ‖∑ χ ∈ A, z χ‖ := by
    obtain ⟨ε, hε, he⟩ := planeConnectedPfaffian_eq_selectedCumulant D w index e G hskew
    have hF (i : Fin (s + 1)) :
        F.insertion (fun j => planeSelectionVector D index e (index.symm j)) i =
          ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
            (fun j => planeSelectionVector D index e ⟨i, j⟩) := by
      unfold GaussianOccurrenceFamily.insertion F planeSelectionOccurrenceFamily
      simp only [List.map_map, Function.comp_def, Equiv.symm_apply_apply]
      rw [ExteriorAlgebra.ιMulti_apply]
      simp only [List.finRange, List.map_ofFn, Function.comp_def]
    simp_rw [← hF] at he
    rw [planeSelectionCumulant_eq_sum_roles] at he
    have hcoef := congrArg P he
    change P (∑ χ ∈ A, gaussianCovarianceJointCumulant C
      (F.insertion (firstTreeRoleVectors (planeSelectionRole D index χ) id id E))) = _ at hcoef
    have hword : exteriorWord (List.ofFn e) = monomialBasis (m + 1) Finset.univ := by
      rw [monomialBasis_univ, ExteriorAlgebra.ιMulti_apply]
      simp only [exteriorWord, List.map_ofFn, Function.comp_def, e, Pi.basisFun_apply]
    rw [hword, map_sum, map_smul] at hcoef
    have h1 : P (monomialBasis (m + 1) Finset.univ) = 1 := by simp [P, Module.Basis.coord_apply]
    rw [h1, smul_eq_mul, mul_one] at hcoef
    change (∑ χ ∈ A, z χ) = _ at hcoef
    rw [hcoef, norm_mul, hε, one_mul]
  have hχ (χ : Finset (Fin N)) :
      ENNReal.ofReal ‖z χ‖ ≤ ENNReal.ofReal (B ^ N) * trees := by
    let role := planeSelectionRole D index χ
    by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have hE (i : Fin N) : ∑ j, ‖E i j‖ ≤ 1 := by
        dsimp only [E, planeSelectionVector]
        split_ifs
        · simp only [e, Pi.single_apply, apply_ite (fun a : ℂ => ‖a‖), norm_one, norm_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
        · simp
      have hE₀ (i : Fin N) : 0 ≤ ∑ j, ‖E i j‖ := by positivity
      have hfast (i : Fin N) (h : role i ≠ .external) :
          index.symm i ∉ Set.range D.external := by
        intro hi
        exact h (by simp [role, planeSelectionRole, hi])
      have hBlack : Set.InjOn (fun i => (F.owner i, leg i)) {i | role i = .fastBlack} := by
        intro i hi j hj he
        have hi' : role i ≠ .external := by change role i = .fastBlack at hi; simp [hi]
        have hj' : role j ≠ .external := by change role j = .fastBlack at hj; simp [hj]
        exact index.symm.injective (huniq (hfast i hi') (hfast j hj') he)
      have hWhite : Set.InjOn (fun i => (F.owner i, leg i)) {i | role i = .fastWhite} := by
        intro i hi j hj he
        have hi' : role i ≠ .external := by change role i = .fastWhite at hi; simp [hi]
        have hj' : role j ≠ .external := by change role j = .fastWhite at hj; simp [hj]
        exact index.symm.injective (huniq (hfast i hi') (hfast j hj') he)
      have hpos (i : Fin N) : leg i ∈ S (F.owner i) :=
        Finset.mem_image.mpr ⟨(index.symm i).2, Finset.mem_univ _, rfl⟩
      have hslots (i : Fin N) : firstTreeRoleSlotWeight role
          (u ∘ leg) (v ∘ leg) (fun _ => 1) i ≤ B := by
        unfold firstTreeRoleSlotWeight
        cases role i
        · exact max_le (le_max_left _ _) ((hu _).trans (le_max_right _ _))
        · exact max_le (le_max_left _ _) ((hv _).trans (le_max_right _ _))
        · exact le_max_left _ _
      have hslots₀ (i : Fin N) : 0 ≤ firstTreeRoleSlotWeight role
          (u ∘ leg) (v ∘ leg) (fun _ => 1) i := by
        unfold firstTreeRoleSlotWeight
        cases role i <;> positivity
      have h := firstTreeRoleCoefficient_weighted_support_bound C F role hb id id E
        (u ∘ leg) (v ∘ leg) (fun i => by simp [F, planeSelectionOccurrenceFamily])
        (fun i j _ _ => hgram (leg i) (leg j)) leg S k hsymm hBlack hWhite hpos
        (fun i j _ _ => hline (index.symm i) (index.symm j))
        (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => 1) (fun _ => 1)
        (fun _ => zero_le_one) (fun _ => by simp)
        (fun i => by simpa only [mul_one] using hE i)
        (fun i => by simpa only [mul_one] using hE₀ i)
      calc
        _ ≤ ∑ U : Finset (Fin (2 * (m + 1))), ENNReal.ofReal
            (‖(monomialBasis (m + 1)).coord U (gaussianCovarianceJointCumulant C
              (F.insertion (firstTreeRoleVectors role id id E)))‖ * 1) := by
          have hsingle := Finset.single_le_sum
            (f := fun U : Finset (Fin (2 * (m + 1))) => ENNReal.ofReal
              (‖(monomialBasis (m + 1)).coord U (gaussianCovarianceJointCumulant C
                (F.insertion (firstTreeRoleVectors role id id E)))‖ * 1))
            (fun _ _ => zero_le) (Finset.mem_univ Finset.univ)
          simpa only [z, P, role, mul_one] using hsingle
        _ ≤ _ := by
          refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          calc
            _ ≤ ∏ _j : Fin N, B :=
              Finset.prod_le_prod₀ (fun i _ => hslots₀ i) (fun i _ => hslots i)
            _ = _ := by simp
    · have hz := firstTreeUnbalancedChoice_cumulant C F role id id E (Ne.symm hb)
      simp only [z, ← show role = planeSelectionRole D index χ from rfl,
        hz, map_zero, norm_zero, ENNReal.ofReal_zero, zero_le]
  change _ ≤ ENNReal.ofReal ((2 * B) ^ N) * trees
  rw [hp]
  calc
    _ ≤ ∑ χ ∈ A, ENNReal.ofReal ‖z χ‖ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ _χ ∈ A, ENNReal.ofReal (B ^ N) * trees :=
      Finset.sum_le_sum fun χ _ => hχ χ
    _ ≤ ∑ _χ : Finset (Fin N), ENNReal.ofReal (B ^ N) * trees :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ENNReal.ofReal ((2 * B) ^ N) * trees := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← mul_assoc]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]

end TiltedIsing.Impl.Reference.GMT17Native
