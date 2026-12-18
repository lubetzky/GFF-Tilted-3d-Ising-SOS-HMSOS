-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLineRouting
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse

/-! # Fixed occurrence slots for the mode expansion

Expand the mixed log by multilinearity on ordered words. The
occurrence family and the Wick choices can then be fixed before
assigning momentum labels. This is the regrouping used for the
fixed-order graph integrals of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The occurrence family determined by the ordered slots of each vertex. -/
@[expose] noncomputable def orderedModeOccurrenceFamily {r : ℕ} (valence : Fin (r + 1) → ℕ) :
    GaussianOccurrenceFamily (Fin (r + 1)) (∑ i, valence i) where
  words i := List.ofFn fun ℓ : Fin (valence i) => finSigmaFinEquiv ⟨i, ℓ⟩
  owner o := (finSigmaFinEquiv.symm o).1
  support i a ha := by
    obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
    simp
  partition := by
    have hnd : (((Finset.univ : Finset (Fin (r + 1))).sort (· ≤ ·)).map
        fun i => List.ofFn fun ℓ : Fin (valence i) => finSigmaFinEquiv ⟨i, ℓ⟩).flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        refine List.nodup_ofFn.mpr fun ℓ ℓ' h => ?_
        have := finSigmaFinEquiv.injective h
        simpa using this
      · refine List.pairwise_map.mpr ((Finset.sort_nodup _ _).imp fun {i j} hne => ?_)
        intro a ha hb
        obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
        obtain ⟨ℓ', h⟩ := List.mem_ofFn.mp hb
        have := congrArg Sigma.fst (finSigmaFinEquiv.injective h)
        exact hne this.symm
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)]
    intro x
    simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map, Finset.mem_sort,
      Finset.mem_univ, true_and]
    refine ⟨_, ⟨(finSigmaFinEquiv.symm x).1, rfl⟩, List.mem_ofFn.mpr ⟨(finSigmaFinEquiv.symm x).2, ?_⟩⟩
    simp

/-- The signed Wick polynomial of an ordered vertex family. Repeated
mode labels are allowed. The exterior product implements their
cancellation and keeps the sign of permutations of distinct labels. -/
private theorem cumulant_orderedModeWords_eq_signedWickGraphs {d r n : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (a : GaussianOccurrenceFamily (Fin (r+1)) n)
    (g : Fin n → Fin (2*d)) (heven : ∀ i, Even (a.words i).length) :
    gaussianCovarianceJointCumulant C
      (fun i => diagSub d (a.insertion (fun j => Pi.single (g j) 1) i)) =
      ∑ E : BalancedWickChoice (genBlack ∘ g),
        balancedWickGraphPolynomial C a E (genSite ∘ g) (genSite ∘ g)
          (fun j => Pi.single (g j) 1) := by
  let colour := genBlack ∘ g
  let s := genSite ∘ g
  let e (j : Fin n) : GeneratorSpace d := Pi.single (g j) 1
  have hsub (i : Fin (r+1)) :
      diagSub d (a.insertion e i) = a.insertion (fun j => (e j,e j)) i := by
    simp only [GaussianOccurrenceFamily.insertion, map_list_prod, List.map_map]
    apply congrArg List.prod
    apply congrArg (fun f => (a.words i).map f)
    funext j
    simp only [Function.comp_apply, diagSub, ExteriorAlgebra.map_apply_ι,
      LinearMap.prod_apply, LinearMap.id_apply]
    rfl
  have hv : (fun j => (e j,e j)) =
      firstTreeOriginalFastVectors colour s s + (fun j => (0,e j)) := by
    funext j
    simp only [Pi.add_apply, firstTreeOriginalFastVectors, Prod.mk_add_mk, add_zero,
      zero_add, colour, s, e, Function.comp_apply, fastVector_eq]
  change gaussianCovarianceJointCumulant C (fun i => diagSub d (a.insertion e i)) = _
  simp_rw [hsub, hv]
  rw [firstTreeActualCumulant_balanced_choices C a colour s s]
  have hchoices :
      (∑ S ∈ (Finset.univ : Finset (Finset _)).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole colour S) .fastBlack =
          firstTreeRoleCount (firstTreeChoiceRole colour S) .fastWhite),
        gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour S) s s e))) =
      ∑ E : BalancedWickChoice colour, gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E.val) s s e)) :=
    Finset.sum_subtype _ (by intro E; simp [eq_comm]) _
  rw [hchoices]
  apply Finset.sum_congr rfl
  intro E _
  rw [firstTreeBalancedChoice_cumulant C a _ E.property s s e,
    diracBerezinCumulant_wick_graph_sum _ _ _ _ _ (firstTreeOccurrenceRelabel_even a _ heven)]
  rfl

/-- Exact expansion of a mixed mode coefficient in ordered incoming
words. Each incoming index can be a fixed graph shape together with
its momentum assignment. The factorial is attached to the shell and
the vertex signs remain in the original words. -/
theorem siteMixedLogCoefficient_diagonal_eq_of_orderedModeWords {d r : ℕ}
    (covariance : Fin d → ℂ) {I : Fin (r+1) → Type*} [∀ i, Fintype (I i)]
    (valence : (i : Fin (r+1)) → I i → ℕ)
    (weight : (i : Fin (r+1)) → I i → ℂ)
    (label : (i : Fin (r+1)) → (x : I i) → Fin (valence i x) → Fin (2*d))
    (heven : ∀ i x, Even (valence i x)) :
    siteMixedLogCoefficient (Matrix.diagonal covariance) (fun i =>
      ∑ x, weight i x • ExteriorAlgebra.ιMulti ℂ (valence i x) (fun j =>
        Pi.single (label i x j) 1)) =
      ∑ x : (i : Fin (r+1)) → I i,
        let a := orderedModeOccurrenceFamily (fun i => valence i (x i))
        let g (j : Fin (∑ i, valence i (x i))) :=
          let y := finSigmaFinEquiv.symm j
          label y.1 (x y.1) y.2
        (((r+1).factorial : ℂ)⁻¹ * ∏ i, weight i (x i)) •
          ∑ E : BalancedWickChoice (genBlack ∘ g),
            balancedWickGraphPolynomial (Matrix.diagonal covariance) a E
              (genSite ∘ g) (genSite ∘ g) (fun j => Pi.single (g j) 1) := by
  classical
  let C := Matrix.diagonal covariance
  let M := siteMixedLogMap C r
  change siteMixedLogCoefficient C _ = _
  rw [← siteMixedLogMap_apply, M.map_sum]
  apply Finset.sum_congr rfl
  intro x _
  let a := orderedModeOccurrenceFamily (fun i => valence i (x i))
  let g (j : Fin (∑ i, valence i (x i))) :=
    let y := finSigmaFinEquiv.symm j
    label y.1 (x y.1) y.2
  have hword (i : Fin (r+1)) :
      ExteriorAlgebra.ιMulti ℂ (valence i (x i))
          (fun j => (Pi.single (label i (x i) j) 1 : GeneratorSpace d)) =
        a.insertion (fun j => Pi.single (g j) 1) i := by
    rw [ExteriorAlgebra.ιMulti_apply]
    simp only [a, GaussianOccurrenceFamily.insertion, orderedModeOccurrenceFamily,
      List.map_ofFn]
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext j
    simp only [Function.comp_apply, g]
    rw [(finSigmaFinEquiv (n := fun i => valence i (x i))).symm_apply_apply]
  change M (fun i => weight i (x i) • _) = _
  simp_rw [hword]
  rw [M.map_smul_univ]
  change (∏ i, weight i (x i)) • siteMixedLogMap C r _ = _
  rw [siteMixedLogMap_apply, siteMixedLogCoefficient,
    cumulant_orderedModeWords_eq_signedWickGraphs C a g (fun i => by
      simpa only [a, orderedModeOccurrenceFamily, List.length_ofFn] using heven i (x i)),
    smul_smul, mul_comm (∏ i, weight i (x i))]

end TiltedIsing.Impl.Reference.SiteCluster
