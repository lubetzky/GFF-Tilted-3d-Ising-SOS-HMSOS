-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertion

import Mathlib.Tactic

/-!
# Matching expansion for the torus Berezin kernel

The direction-labelled edge-orbit carrier is retained through the determinant expansion, so
parallel quotient edges remain separate matching terms (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open Classical

/-- The determinant sign assigned to a direction-labelled perfect matching. -/
noncomputable def rgBerezinMatchingSign {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : ℂ :=
  (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ)

/-- The product of edge coefficients in a direction-labelled perfect matching. -/
noncomputable def rgBerezinMatchingEdgeWeight {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (M : RGTorusPerfectEdgeMatching T) : ℂ :=
  ∏ e ∈ M.1, rgBerezinEdgeCoefficient T w y e

/-- The row kernel induced by an arbitrary weight on labelled edge orbits. -/
noncomputable def rgBerezinWeightedKernel {T : RGTorusShape}
    (a : RGTorusEdgeOrbit T → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  fun b v => ∑ r : Fin 3,
    if (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = v then
      a (rgBerezinEdgeAt b r) else 0

/-- Labelled matching weight for a general edge coefficient. -/
noncomputable def rgBerezinWeightedMatchingEdgeWeight {T : RGTorusShape}
    (a : RGTorusEdgeOrbit T → ℂ) (M : RGTorusPerfectEdgeMatching T) : ℂ :=
  ∏ e ∈ M.1, a e

/-- The permutation selected by a direction assignment with a bijective white map. -/
noncomputable def rgBerezinDirectionPermutation {T : RGTorusShape}
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3) :
    Equiv.Perm (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
  if h : Function.Bijective (rgBerezinDirectionWhiteMap d) then
    Equiv.ofBijective (rgBerezinDirectionWhiteMap d) h else Equiv.refl _

private theorem rgBerezin_direction_perm_sum {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3) :
    ∑ σ : Equiv.Perm (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (Equiv.Perm.sign σ : ℂ) *
        ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
          rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0) =
      (if Function.Bijective (rgBerezinDirectionWhiteMap d) then
        (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
          ∏ b, rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b))
      else 0) := by
  classical
  by_cases h : Function.Bijective (rgBerezinDirectionWhiteMap d)
  · let σ₀ := Equiv.ofBijective (rgBerezinDirectionWhiteMap d) h
    rw [if_pos h]
    have hperm : rgBerezinDirectionPermutation d = σ₀ := by
      unfold rgBerezinDirectionPermutation
      rw [dif_pos h]
    rw [hperm, Finset.sum_eq_single σ₀]
    · simp [σ₀]
    · intro σ hσ hne
      have hbad : ∃ b, rgBerezinDirectionWhiteMap d b ≠ σ b := by
        by_contra hbad
        push Not at hbad
        have heq : σ = σ₀ := by
          apply Equiv.ext
          intro b
          exact (hbad b).symm
        exact hne heq
      obtain ⟨b, hb⟩ := hbad
      have hz : ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
          rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
      simp [hz]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hbad : ∃ b, rgBerezinDirectionWhiteMap d b ≠ σ b := by
      by_contra hbad
      push Not at hbad
      have hEq : rgBerezinDirectionWhiteMap d = σ := funext hbad
      exact h ⟨hEq ▸ σ.injective, hEq ▸ σ.surjective⟩
    obtain ⟨b, hb⟩ := hbad
    have hz : ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
        rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
    simp [hz]

private theorem rgBerezin_direction_perm_sum_weighted {T : RGTorusShape}
    (a : RGTorusEdgeOrbit T → ℂ)
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3) :
    ∑ σ : Equiv.Perm (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (Equiv.Perm.sign σ : ℂ) *
        ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
          a (rgBerezinEdgeAt b (d b)) else 0) =
      (if Function.Bijective (rgBerezinDirectionWhiteMap d) then
        (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
          ∏ b, a (rgBerezinEdgeAt b (d b))
      else 0) := by
  classical
  by_cases h : Function.Bijective (rgBerezinDirectionWhiteMap d)
  · let σ₀ := Equiv.ofBijective (rgBerezinDirectionWhiteMap d) h
    rw [if_pos h]
    have hperm : rgBerezinDirectionPermutation d = σ₀ := by
      unfold rgBerezinDirectionPermutation
      rw [dif_pos h]
    rw [hperm, Finset.sum_eq_single σ₀]
    · simp [σ₀]
    · intro σ hσ hne
      have hbad : ∃ b, rgBerezinDirectionWhiteMap d b ≠ σ b := by
        by_contra hbad
        push Not at hbad
        have heq : σ = σ₀ := by
          apply Equiv.ext
          intro b
          exact (hbad b).symm
        exact hne heq
      obtain ⟨b, hb⟩ := hbad
      have hz : ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
          a (rgBerezinEdgeAt b (d b)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
      simp [hz]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hbad : ∃ b, rgBerezinDirectionWhiteMap d b ≠ σ b := by
      by_contra hbad
      push Not at hbad
      have hEq : rgBerezinDirectionWhiteMap d = σ := funext hbad
      exact h ⟨hEq ▸ σ.injective, hEq ▸ σ.surjective⟩
    obtain ⟨b, hb⟩ := hbad
    have hz : ∏ b, (if rgBerezinDirectionWhiteMap d b = σ b then
        a (rgBerezinEdgeAt b (d b)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
    simp [hz]

/-- The free torus Berezin Gaussian is the signed sum over perfect matchings of labelled edge
orbits, including parallel edge labels. -/
theorem rgBerezin_free_gaussian_matching_expansion {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (bilinearExp _ (rgBerezinTorusKernel w y)) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let K := rgBerezinTorusKernel (T := T) w y
  have hprod (σ : Equiv.Perm (Fin n)) :
      ∏ b, K b (σ b) =
        ∑ d : Fin n → Fin 3,
          ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
            rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0 := by
    calc
      ∏ b, K b (σ b) =
          ∏ b, ∑ r : Fin 3,
            if (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = σ b then
              rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b r) else 0 := by
          apply Finset.prod_congr rfl
          intro b hb
          simpa [K] using rgBerezinTorusKernel_apply_eq_directions w y b (σ b)
      _ = ∑ d : Fin n → Fin 3,
          ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
            rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0 := by
          rw [Fintype.prod_sum]
          rfl
  calc
    berezin n (bilinearExp n K) = Matrix.det K := berezin_exp_bilinear K
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∏ b, K b (σ b) := bipartite_det_eq_sum K
    _ = ∑ d : Fin n → Fin 3,
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
              rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0 := by
          calc
            (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
                ∏ b, K b (σ b)) =
                ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
                  ∑ d : Fin n → Fin 3,
                    ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
                      rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0 := by
                      apply Finset.sum_congr rfl
                      intro σ hσ
                      rw [hprod σ]
            _ = ∑ σ : Equiv.Perm (Fin n),
                  ∑ d : Fin n → Fin 3, (Equiv.Perm.sign σ : ℂ) *
                    ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
                      rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b)) else 0 := by
                      simp_rw [Finset.mul_sum]
            _ = _ := Finset.sum_comm
    _ = ∑ d : Fin n → Fin 3,
          if Function.Bijective (rgBerezinDirectionWhiteMap d) then
            (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
              ∏ b, rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b))
          else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          exact rgBerezin_direction_perm_sum w y d
    _ = ∑ d : {d : Fin n → Fin 3 //
          Function.Bijective (rgBerezinDirectionWhiteMap d)},
          (Equiv.Perm.sign (rgBerezinDirectionPermutation d.1) : ℂ) *
            ∏ b, rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d.1 b)) := by
          change (∑ d ∈ (Finset.univ : Finset (Fin n → Fin 3)),
            if Function.Bijective (rgBerezinDirectionWhiteMap d) then
              (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
                ∏ b, rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d b))
            else 0) = _
          rw [← Finset.sum_filter]
          rw [Finset.sum_subtype (p := fun d : Fin n → Fin 3 =>
            Function.Bijective (rgBerezinDirectionWhiteMap d)) (Finset.univ.filter
            (fun d : Fin n → Fin 3 =>
              Function.Bijective (rgBerezinDirectionWhiteMap d))) (by
                intro d
                simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    _ = ∑ M : RGTorusPerfectEdgeMatching T,
          rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M := by
          let e := rgBerezinDirectionMatchingEquiv (T := T)
          let F := fun d : {d : Fin n → Fin 3 //
              Function.Bijective (rgBerezinDirectionWhiteMap d)} =>
            (Equiv.Perm.sign (rgBerezinDirectionPermutation d.1) : ℂ) *
              ∏ b, rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b (d.1 b))
          let G := fun M : RGTorusPerfectEdgeMatching T => F (e.symm M)
          calc
            (∑ d, F d) = ∑ d, G (e d) := by
              apply Finset.sum_congr rfl
              intro d hd
              simp [F, G]
            _ = ∑ M, G M := Equiv.sum_comp e G
            _ = ∑ M, rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M := by
              apply Finset.sum_congr rfl
              intro M hM
              have hmap : rgBerezinDirectionWhiteMap (e.symm M).1 =
                  rgBerezinMatchingWhiteMap M := by
                funext b
                have heq := rgBerezinEdgeAt_eq_of_black
                  (rgBerezinMatchingEdgeChoice M b) b
                  (rgBerezinMatchingEdgeChoice_spec M b).2
                change (rgBerezinOrbitPair (rgBerezinEdgeAt b
                  (rgBerezinMatchingEdgeChoice M b).2)).2 =
                    (rgBerezinOrbitPair (rgBerezinMatchingEdgeChoice M b)).2
                exact (congrArg (fun e : RGTorusEdgeOrbit T =>
                  (rgBerezinOrbitPair e).2) heq).symm
              have hperm : rgBerezinDirectionPermutation (e.symm M).1 =
                  rgBerezinMatchingPermutation M := by
                unfold rgBerezinDirectionPermutation
                rw [dif_pos (e.symm M).2]
                apply Equiv.ext
                intro b
                rw [rgBerezinMatchingPermutation_apply]
                exact congrFun hmap b
              have himage : rgBerezinDirectionEdges (e.symm M).1 = M.1 := by
                exact congrArg Subtype.val (Equiv.apply_symm_apply e M)
              have hinj : Function.Injective (fun b : Fin n =>
                  rgBerezinEdgeAt b ((e.symm M).1 b)) := by
                intro b b' hbb
                have hrow := congrArg (fun z : RGTorusEdgeOrbit T =>
                  (rgBerezinOrbitPair z).1) hbb
                simpa [rgBerezinEdgeAt_black] using hrow
              have hweight : rgBerezinMatchingEdgeWeight w y M =
                  ∏ b, rgBerezinEdgeCoefficient T w y
                    (rgBerezinEdgeAt b ((e.symm M).1 b)) := by
                rw [rgBerezinMatchingEdgeWeight, ← himage]
                unfold rgBerezinDirectionEdges
                rw [Finset.prod_image hinj.injOn]
              change (Equiv.Perm.sign (rgBerezinDirectionPermutation (e.symm M).1) : ℂ) *
                  ∏ b, rgBerezinEdgeCoefficient T w y
                    (rgBerezinEdgeAt b ((e.symm M).1 b)) =
                (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                  rgBerezinMatchingEdgeWeight w y M
              rw [hperm, hweight]

/-- The free Gaussian expansion for any weights on the direction-labelled edge orbits. -/
theorem rgBerezin_weighted_gaussian_matching_expansion {T : RGTorusShape}
    (a : RGTorusEdgeOrbit T → ℂ) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (bilinearExp _ (rgBerezinWeightedKernel a)) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
          rgBerezinWeightedMatchingEdgeWeight a M := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let K := rgBerezinWeightedKernel a
  have hprod (σ : Equiv.Perm (Fin n)) :
      ∏ b, K b (σ b) =
        ∑ d : Fin n → Fin 3,
          ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
            a (rgBerezinEdgeAt b (d b)) else 0 := by
    calc
      ∏ b, K b (σ b) =
          ∏ b, ∑ r : Fin 3,
            if rgBerezinDirectionWhiteMap (fun _ => r) b = σ b then
              a (rgBerezinEdgeAt b r) else 0 := by
          apply Finset.prod_congr rfl
          intro b hb
          rfl
      _ = ∑ d : Fin n → Fin 3,
          ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
            a (rgBerezinEdgeAt b (d b)) else 0 := by
          rw [Fintype.prod_sum]
          rfl
  calc
    berezin n (bilinearExp n K) = Matrix.det K := berezin_exp_bilinear K
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∏ b, K b (σ b) := bipartite_det_eq_sum K
    _ = ∑ d : Fin n → Fin 3,
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
              a (rgBerezinEdgeAt b (d b)) else 0 := by
          calc
            (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
                ∏ b, K b (σ b)) =
                ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
                  ∑ d : Fin n → Fin 3,
                    ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
                      a (rgBerezinEdgeAt b (d b)) else 0 := by
                      apply Finset.sum_congr rfl
                      intro σ hσ
                      rw [hprod σ]
            _ = ∑ σ : Equiv.Perm (Fin n),
                  ∑ d : Fin n → Fin 3, (Equiv.Perm.sign σ : ℂ) *
                    ∏ b, if rgBerezinDirectionWhiteMap d b = σ b then
                      a (rgBerezinEdgeAt b (d b)) else 0 := by
                      simp_rw [Finset.mul_sum]
            _ = _ := Finset.sum_comm
    _ = ∑ d : Fin n → Fin 3,
          if Function.Bijective (rgBerezinDirectionWhiteMap d) then
            (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
              ∏ b, a (rgBerezinEdgeAt b (d b)) else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          exact rgBerezin_direction_perm_sum_weighted a d
    _ = ∑ d : {d : Fin n → Fin 3 //
          Function.Bijective (rgBerezinDirectionWhiteMap d)},
          (Equiv.Perm.sign (rgBerezinDirectionPermutation d.1) : ℂ) *
            ∏ b, a (rgBerezinEdgeAt b (d.1 b)) := by
          change (∑ d ∈ (Finset.univ : Finset (Fin n → Fin 3)),
            if Function.Bijective (rgBerezinDirectionWhiteMap d) then
              (Equiv.Perm.sign (rgBerezinDirectionPermutation d) : ℂ) *
                ∏ b, a (rgBerezinEdgeAt b (d b)) else 0) = _
          rw [← Finset.sum_filter]
          rw [Finset.sum_subtype (p := fun d : Fin n → Fin 3 =>
            Function.Bijective (rgBerezinDirectionWhiteMap d))
            (Finset.univ.filter (fun d : Fin n → Fin 3 =>
              Function.Bijective (rgBerezinDirectionWhiteMap d))) (by
                intro d
                simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    _ = ∑ M : RGTorusPerfectEdgeMatching T,
          (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
            rgBerezinWeightedMatchingEdgeWeight a M := by
          let e := rgBerezinDirectionMatchingEquiv (T := T)
          let F := fun d : {d : Fin n → Fin 3 //
              Function.Bijective (rgBerezinDirectionWhiteMap d)} =>
            (Equiv.Perm.sign (rgBerezinDirectionPermutation d.1) : ℂ) *
              ∏ b, a (rgBerezinEdgeAt b (d.1 b))
          let G := fun M : RGTorusPerfectEdgeMatching T => F (e.symm M)
          calc
            (∑ d, F d) = ∑ d, G (e d) := by
              apply Finset.sum_congr rfl
              intro d hd
              simp [F, G]
            _ = ∑ M, G M := Equiv.sum_comp e G
            _ = ∑ M, (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                  rgBerezinWeightedMatchingEdgeWeight a M := by
              apply Finset.sum_congr rfl
              intro M hM
              have hmap : rgBerezinDirectionWhiteMap (e.symm M).1 =
                  rgBerezinMatchingWhiteMap M := by
                funext b
                have heq := rgBerezinEdgeAt_eq_of_black
                  (rgBerezinMatchingEdgeChoice M b) b
                  (rgBerezinMatchingEdgeChoice_spec M b).2
                change (rgBerezinOrbitPair (rgBerezinEdgeAt b
                  (rgBerezinMatchingEdgeChoice M b).2)).2 =
                    (rgBerezinOrbitPair (rgBerezinMatchingEdgeChoice M b)).2
                exact (congrArg (fun e : RGTorusEdgeOrbit T =>
                  (rgBerezinOrbitPair e).2) heq).symm
              have hperm : rgBerezinDirectionPermutation (e.symm M).1 =
                  rgBerezinMatchingPermutation M := by
                unfold rgBerezinDirectionPermutation
                rw [dif_pos (e.symm M).2]
                apply Equiv.ext
                intro b
                rw [rgBerezinMatchingPermutation_apply]
                exact congrFun hmap b
              have himage : rgBerezinDirectionEdges (e.symm M).1 = M.1 :=
                congrArg Subtype.val (Equiv.apply_symm_apply e M)
              have hinj : Function.Injective (fun b : Fin n =>
                  rgBerezinEdgeAt b ((e.symm M).1 b)) := by
                intro b b' hbb
                have hrow := congrArg (fun z : RGTorusEdgeOrbit T =>
                  (rgBerezinOrbitPair z).1) hbb
                simpa [rgBerezinEdgeAt_black] using hrow
              have hweight : rgBerezinWeightedMatchingEdgeWeight a M =
                  ∏ b, a (rgBerezinEdgeAt b ((e.symm M).1 b)) := by
                rw [rgBerezinWeightedMatchingEdgeWeight, ← himage]
                unfold rgBerezinDirectionEdges
                rw [Finset.prod_image hinj.injOn]
              change (Equiv.Perm.sign (rgBerezinDirectionPermutation (e.symm M).1) : ℂ) *
                  ∏ b, a (rgBerezinEdgeAt b ((e.symm M).1 b)) =
                (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                  rgBerezinWeightedMatchingEdgeWeight a M
              rw [hperm, hweight]

end TiltedIsing.Impl.RG

end
