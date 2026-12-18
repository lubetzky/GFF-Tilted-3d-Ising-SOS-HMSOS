-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMass
public import TiltedIsing.Impl.RG.FiniteWindowStagedUnaryBound
import Mathlib.Tactic

/-! # The word-level contraction 

`packet9StagedWordContraction`: for every window, `g`, `j`, `H > 0`, under the guards
`‖z_j‖ ≤ 1/2` and `‖z_{j+1}‖ ≤ 1/201`, the free remainder `Div_j (F_j - 1)` of one presentation
term `t` with `f = 2n` legs, projected to the mask, is the value of the list of the terms
`Div_j t_s`, `s` running over the balanced proper nonempty subsets of the legs, and the cost of the
list is at most `stagedWickRatio (A_word / H²) n` times the stage-`j` cost of `t`,
`A_word = 16 · 768/π²` (`stagedWordConst`).

Proof. Pointwise (`exists_pointwise_expansion`): the coordinate at a nonempty monomial of the free
step of the wedge of the jets is the coordinate of the wedge plus the sum over `s ∈ 𝒮` of
`ε_s Θ_s` times the coordinate of the wedge of the legs of `sᶜ` (the term `s = ∅` is the wedge,
`s = univ` is a scalar, unbalanced `s` have `Θ_s = 0`). Integrating against the kernel
(`stagedFreeStep_value_coord`) and using that each summand is the coordinate of the contraction
term `t_s` (`exists_contractionTerm`) gives `P (F V - V) = Σ_s value t_s` (`key`); the cost of
`Div_j t_s` is bounded by `StagedTerm.mass_contraction_le`; the number of balanced `s` with
`|s| = 2p` is at most `C(2n, 2p)`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

theorem stagedListValue_map_toList {w : Window} {ι : Type*} (B : Finset ι) (T : ι → StagedTerm w) :
    stagedListValue (B.toList.map T) = ∑ s ∈ B, (T s).value := by
  simp only [stagedListValue, List.map_map]
  exact Finset.sum_map_toList B (fun s => (T s).value)

theorem stagedListMass_map_toList {w : Window} {ι : Type*} (B : Finset ι) (T : ι → StagedTerm w)
    (H : ℝ) (j : ℕ) :
    stagedListMass H j (B.toList.map T) = ∑ s ∈ B, (T s).mass H j := by
  simp only [stagedListMass, List.map_map]
  exact Finset.sum_map_toList B (fun s => (T s).mass H j)

/-- The sets of legs that are contracted: nonempty, proper, balanced. -/
def contractionSets {f : ℕ} (β : Fin f → Bool × Bool) : Finset (Finset (Fin f)) :=
  open Classical in
  Finset.univ.filter fun s => s ≠ ∅ ∧ s.card ≠ f ∧ StagedBalanced β s

theorem mem_contractionSets {f : ℕ} (β : Fin f → Bool × Bool) (s : Finset (Fin f)) :
    s ∈ contractionSets β ↔ s ≠ ∅ ∧ s.card ≠ f ∧ StagedBalanced β s := by
  classical
  simp [contractionSets]

theorem stagedTheta_empty (w : Window) (j : ℕ) (z : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (y : Fin f → ℝ × ℝ) :
    stagedTheta w j z β dirs ∅ y = 1 := by
  unfold stagedTheta
  rw [ιMulti_of_card_eq_zero (n := (∅ : Finset (Fin f)).card) rfl]
  rw [gaussianCovarianceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    gaussianExpectationLinearMap_apply, gaussianExpectation_one]

theorem stagedTheta_eq_zero_of_not_balanced (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (t : StagedTerm w) (s : Finset (Fin t.f)) (hbal : ¬ StagedBalanced t.β s)
    (y : Fin t.f → ℝ × ℝ) : stagedTheta w j z t.β t.rdirs s y = 0 := by
  have h := norm_theta_stagedJets_le w j hz t.β t.rdirs t.rdirs_dir y s
  unfold StagedBalanced at hbal
  rw [if_neg hbal] at h
  exact norm_le_zero_iff.1 h

theorem stagedWedgeOn_empty (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (y : Fin f → ℝ × ℝ) :
    stagedWedgeOn w β dirs ∅ y = stagedWedge w β dirs y := by
  classical
  have hc : (∅ᶜ : Finset (Fin f)).card = f := by simp
  have he : ∀ k, ((∅ᶜ : Finset (Fin f)).orderEmbOfFin rfl k) = Fin.cast hc k := by
    intro k
    have := Finset.orderEmbOfFin_unique' (s := (∅ᶜ : Finset (Fin f)))
      (rfl : (∅ᶜ : Finset (Fin f)).card = _)
      (f := (Fin.castOrderIso hc).toOrderEmbedding) (fun x => by simp)
    exact (congrArg (fun g => g k) this).symm
  unfold stagedWedgeOn stagedWedge
  simp only [he]
  exact ιMulti_cast hc (fun l => stagedJet w (β l) (dirs l) (y l))

theorem coord_stagedWedgeOn_univ (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f)) (hs : s.card = f) (y : Fin f → ℝ × ℝ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hS : S.Nonempty) :
    (basis _).coord S (stagedWedgeOn w β dirs s y) = 0 := by
  have hc0 : sᶜ.card = 0 := by rw [Finset.card_compl, Fintype.card_fin, hs]; simp
  unfold stagedWedgeOn stagedWedge
  rw [ιMulti_of_card_eq_zero hc0]
  rw [show (1 : Alg (irDim (packet7InitialRadius w.D) w.L)) =
    algebraMap ℂ (Alg (irDim (packet7InitialRadius w.D) w.L)) 1 from (map_one _).symm]
  exact coord_algebraMap_of_nonempty hS 1

/-- **The pointwise expansion of the free step of a wedge** (PROVEN, premise `‖z‖ ≤ 1/2`). -/
theorem exists_pointwise_expansion (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (t : StagedTerm w) :
    ∃ ε : Finset (Fin t.f) → ℤˣ,
      ∀ (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))), S.Nonempty →
        ∀ y : Fin t.f → ℝ × ℝ,
          (basis _).coord S (partialWick (stagedShellCov w j z)
              (substitute (stagedWedge w t.β t.rdirs y))) =
            (basis _).coord S (stagedWedge w t.β t.rdirs y) +
              ∑ s ∈ contractionSets t.β, ((ε s : ℤ) : ℂ) *
                (stagedTheta w j z t.β t.rdirs s y *
                  (basis _).coord S (stagedWedgeOn w t.β t.rdirs s y)) := by
  classical
  obtain ⟨ε, hε0, hε⟩ := partialWick_substitute_stagedJets w j z t.β t.rdirs
  refine ⟨ε, fun S hS y => ?_⟩
  have h2 : partialWick (stagedShellCov w j z) (substitute (stagedWedge w t.β t.rdirs y)) =
      ∑ s : Finset (Fin t.f), ε s •
        (stagedTheta w j z t.β t.rdirs s y • stagedWedgeOn w t.β t.rdirs s y) := hε y
  rw [h2, map_sum]
  have hcoord : ∀ s : Finset (Fin t.f), (basis _).coord S (ε s •
      (stagedTheta w j z t.β t.rdirs s y • stagedWedgeOn w t.β t.rdirs s y)) =
      ((ε s : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s y *
        (basis _).coord S (stagedWedgeOn w t.β t.rdirs s y)) := by
    intro s
    rw [Units.smul_def, map_zsmul, map_smul, smul_eq_mul, zsmul_eq_mul]
  simp_rw [hcoord]
  have hsub : insert ∅ (contractionSets t.β) ⊆ Finset.univ := Finset.subset_univ _
  have hnot : (∅ : Finset (Fin t.f)) ∉ contractionSets t.β := by
    simp [mem_contractionSets]
  rw [← Finset.sum_subset hsub, Finset.sum_insert hnot]
  · rw [hε0, stagedTheta_empty, stagedWedgeOn_empty]
    simp
  · intro s _ hs
    have hs0 : s ≠ ∅ := fun h => hs (Finset.mem_insert.2 (Or.inl h))
    by_cases hbal : StagedBalanced t.β s
    · have hcard : s.card = t.f := by
        by_contra hne
        exact hs (Finset.mem_insert.2 (Or.inr ((mem_contractionSets _ _).2 ⟨hs0, hne, hbal⟩)))
      rw [coord_stagedWedgeOn_univ w t.β t.rdirs s hcard y S hS, mul_zero, mul_zero]
    · rw [stagedTheta_eq_zero_of_not_balanced w j hz t s hbal y, zero_mul, mul_zero]

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
