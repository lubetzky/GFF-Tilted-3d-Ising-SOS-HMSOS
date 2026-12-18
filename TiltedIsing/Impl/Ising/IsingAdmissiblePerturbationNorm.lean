-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationFamily
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRootedAnchoring

import Mathlib.Tactic

/-!
# The anchored contact norm of the effective Ising interaction

`prop:ising-admissible-perturbation#anchored-norm` and `#planar-anchored-norm`
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): the uniform norm `eq:interface-contact-norm` of the
ordered-cluster labels on every infinite matching cylinder `ℤ³/Γ_M` and on the plane is
`eq:ising-anchored-clusters` with `t` in place of `β`. The anchoring plaquette lies in the closed
edge-neighbourhood of a face of the cluster, which costs the factor `19` of the closed
neighbourhood in the animal count (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).

The proof applies the input `RootedPolymerConvergenceInput` to finite contour families only, through `anchoredLabelLoad_le_of_finiteBudgets`. The contour
counts are the finite-family animal bounds `incompatibleWeight_sum_le`,
`rootWeight_sum_le` (all quotient lattices, no height cutoff) and their planar versions
`planarIncompatibleWeight_sum_le`, `planarRootWeight_sum_le`. This also gives the planar bound
asked for at Definition 3.27 [`def:interface-perturbation`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-- The large-parameter smallness used for both animal series. -/
theorem isingAnchoredNorm_exp_small {κ : ℝ} (hκ : 1000 ≤ κ) :
    324 * Real.exp (-κ) ≤ 1 / 2 ∧ 38 * Real.exp (-κ) ≤ 1 := by
  have he : 1001 ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
  have hsmall : Real.exp (-κ) ≤ 1 / 1001 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  constructor <;> linarith

/-! ### Matching-cylinder contours -/

theorem matchingCylinderIncompatible_refl {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ : Contour L height) : Incompatible γ γ := by
  obtain ⟨p, hp⟩ := γ.property.1
  exact ⟨p, hp, p, hp, Or.inl rfl⟩

theorem matchingCylinderIncompatible_symm {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {γ δ : Contour L height} (h : Incompatible γ δ) : Incompatible δ γ := by
  rcases h with ⟨p, hp, q, hq, hpq | hpq⟩
  · exact ⟨q, hq, p, hp, Or.inl hpq.symm⟩
  · exact ⟨q, hq, p, hp, Or.inr hpq.symm⟩

/-- The Kotecký–Preiss budget the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] for finite families of
infinite-cylinder contours, with `a(γ) = |γ|` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingCylinder_finiteIncompatibleBudget {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} {κ : ℝ} (hκ : 1000 ≤ κ) (γ : Contour L height)
    (t : Finset (Contour L height)) (ht : ∀ δ ∈ t, Incompatible γ δ) :
    (∑ δ ∈ t, Real.exp (-κ * (mass δ : ℝ))) ≤ (mass γ : ℝ) := by
  obtain ⟨hr, h38⟩ := isingAnchoredNorm_exp_small hκ
  have h := incompatibleWeight_sum_le t γ κ hr
  have hsum : (∑ δ ∈ t, Real.exp (-κ * (mass δ : ℝ))) ≤
      38 * Real.exp (-κ) * (mass γ : ℝ) := by
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun δ hδ => (if_pos (ht δ hδ)).symm
  calc
    _ ≤ 38 * Real.exp (-κ) * (mass γ : ℝ) := hsum
    _ ≤ 1 * (mass γ : ℝ) := by gcongr
    _ = _ := one_mul _

/-- The anchored animal sum at a cylinder plaquette `p₀`: contours with a face whose closed
edge-neighbourhood contains `p₀` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
theorem matchingCylinder_finiteAnchorBudget {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} {κ : ℝ} (hκ : 1000 ≤ κ) (p₀ : Plaquette L)
    (t : Finset (Contour L height))
    (ht : ∀ δ ∈ t, ∃ q ∈ δ.val, p₀ ∈ closedNeighbors q) :
    (∑ δ ∈ t, Real.exp (-κ * (mass δ : ℝ))) ≤ 38 * Real.exp (-κ) := by
  classical
  obtain ⟨hr, -⟩ := isingAnchoredNorm_exp_small hκ
  let e : Contour L height → ℝ := fun δ => Real.exp (-κ * (mass δ : ℝ))
  calc
    (∑ δ ∈ t, e δ) ≤ ∑ δ ∈ t, ∑ q ∈ closedNeighbors p₀, if q ∈ δ.val then e δ else 0 := by
      apply Finset.sum_le_sum
      intro δ hδ
      obtain ⟨q, hq, hp⟩ := ht δ hδ
      have hq' : q ∈ closedNeighbors p₀ := by
        rw [mem_closedNeighbors] at hp ⊢
        rcases hp with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      calc
        e δ = if q ∈ δ.val then e δ else 0 := (if_pos hq).symm
        _ ≤ ∑ q' ∈ closedNeighbors p₀, if q' ∈ δ.val then e δ else 0 :=
          Finset.single_le_sum (f := fun q' => if q' ∈ δ.val then e δ else 0)
            (fun _ _ => by split_ifs <;> positivity) hq'
    _ = ∑ q ∈ closedNeighbors p₀, ∑ δ ∈ t, if q ∈ δ.val then e δ else 0 := Finset.sum_comm
    _ ≤ ∑ _q ∈ closedNeighbors p₀, 2 * Real.exp (-κ) := by
      apply Finset.sum_le_sum
      intro q _
      refine le_trans (le_of_eq ?_) (rootWeight_sum_le t q κ hr)
      rw [Finset.sum_filter]
    _ ≤ 19 * (2 * Real.exp (-κ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast closedNeighbors_card_le p₀
    _ = 38 * Real.exp (-κ) := by ring

/-- **Cylinder anchored norm** (`prop:ising-admissible-perturbation#anchored-norm`,
the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]), for one auxiliary sector and one plaquette. The bound
`38 e^{-κ}` with `κ + 1 = 3t/4` does not depend on the sector or the plaquette. -/
theorem isingEffectiveCylinder_anchoredContactLoad_le (hP : RootedPolymerConvergenceInput)
    (t κ : ℝ) (hκt : κ + 1 = 3 * t / 4) (hκ : 1000 ≤ κ) (S : InterfaceMatchingSector)
    (p : isingEffectiveInterfaceContactFamily.Plaquette (some S)) :
    anchoredContactLoad isingEffectiveInterfaceContactFamily t (some S) p ≤
      ENNReal.ofReal (38 * Real.exp (-κ)) := by
  classical
  let e := isingEffectiveContourSectorPlaquetteEquiv S
  let p₀ := e.symm p
  unfold anchoredContactLoad
  refine anchoredLabelLoad_le_of_finiteBudgets hP
    (C := MatchingSectorContour S.n S.Θ₁ S.Θ₂ S.matching) Incompatible
    (fun γ => matchingCylinderIncompatible_refl γ)
    (fun _ _ h => matchingCylinderIncompatible_symm h) mass κ
    (fun δ => ∃ q ∈ δ.val, p₀ ∈ closedNeighbors q) (38 * Real.exp (-κ))
    (fun γ t ht => matchingCylinder_finiteIncompatibleBudget hκ γ t ht)
    (fun t ht => matchingCylinder_finiteAnchorBudget hκ p₀ t ht)
    (fun γ => mass_pos γ) (Λ := IsingEffectiveCylinderLabel S) Subtype.val
    Subtype.val_injective _ ?_ ?_
  · intro x hx
    have hmem : p ∈ isingEffectiveCylinderCarrier S x := by
      by_contra hc
      exact hx (if_neg hc)
    rcases Finset.mem_map.mp hmem with ⟨a, ha, hap⟩
    have ha₀ : a = p₀ := by
      change a = e.symm p
      rw [← hap]
      exact (e.symm_apply_apply a).symm
    rw [ha₀] at ha
    rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hpq⟩
    exact ⟨i, q, hq, hpq⟩
  · intro x
    split_ifs
    · rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (orderedClusterContactTerm_le_clusterSummandAbs Incompatible mass κ t hκt x.1)
    · exact zero_le

/-! ### Planar contours -/

theorem planarContourIncompatible_refl (γ : PlanarContour) : planarContourIncompatible γ γ := by
  obtain ⟨p, hp⟩ := γ.boundary_nonempty
  exact ⟨p, hp, p, hp, Or.inl rfl⟩

theorem planarContourIncompatible_symm' {γ δ : PlanarContour}
    (h : planarContourIncompatible γ δ) : planarContourIncompatible δ γ := by
  rcases h with ⟨p, hp, q, hq, hpq | hpq⟩
  · exact ⟨q, hq, p, hp, Or.inl hpq.symm⟩
  · exact ⟨q, hq, p, hp, Or.inr hpq.symm⟩

theorem planarContourSize_pos (γ : PlanarContour) : 1 ≤ planarContourSize γ :=
  (Set.ncard_pos γ.boundary_finite).mpr γ.boundary_nonempty

/-- The planar Kotecký–Preiss budget for finite contour families (§6.6.1 [`sec:ising-bubbles`], the planar case). -/
theorem planar_finiteIncompatibleBudget {κ : ℝ} (hκ : 1000 ≤ κ) (γ : PlanarContour)
    (t : Finset PlanarContour) (ht : ∀ δ ∈ t, planarContourIncompatible γ δ) :
    (∑ δ ∈ t, Real.exp (-κ * (planarContourSize δ : ℝ))) ≤ (planarContourSize γ : ℝ) := by
  obtain ⟨hr, h38⟩ := isingAnchoredNorm_exp_small hκ
  have h := planarIncompatibleWeight_sum_le t γ κ hr
  have hsum : (∑ δ ∈ t, Real.exp (-κ * (planarContourSize δ : ℝ))) ≤
      38 * Real.exp (-κ) * (planarContourSize γ : ℝ) := by
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun δ hδ => (if_pos (ht δ hδ)).symm
  calc
    _ ≤ 38 * Real.exp (-κ) * (planarContourSize γ : ℝ) := hsum
    _ ≤ 1 * (planarContourSize γ : ℝ) := by gcongr
    _ = _ := one_mul _

/-- The planar anchored animal sum at a plaquette `p`. -/
theorem planar_finiteAnchorBudget {κ : ℝ} (hκ : 1000 ≤ κ) (p : Bond)
    (t : Finset PlanarContour)
    (ht : ∀ δ ∈ t, ∃ q ∈ planarContourBoundarySupport δ, p ∈ planarClosedPlaquetteNeighbors q) :
    (∑ δ ∈ t, Real.exp (-κ * (planarContourSize δ : ℝ))) ≤ 38 * Real.exp (-κ) := by
  classical
  obtain ⟨hr, -⟩ := isingAnchoredNorm_exp_small hκ
  let e : PlanarContour → ℝ := fun δ => Real.exp (-κ * (planarContourSize δ : ℝ))
  calc
    (∑ δ ∈ t, e δ) ≤ ∑ δ ∈ t, ∑ q ∈ planarClosedPlaquetteNeighbors p,
        if q ∈ planarFillingBoundary δ.filling then e δ else 0 := by
      apply Finset.sum_le_sum
      intro δ hδ
      obtain ⟨q, hq, hp⟩ := ht δ hδ
      have hq' : q ∈ planarClosedPlaquetteNeighbors p := by
        rw [mem_planarClosedPlaquetteNeighbors] at hp ⊢
        rcases hp with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hqb : q ∈ planarFillingBoundary δ.filling :=
        (mem_planarContourBoundarySupport δ q).mp hq
      calc
        e δ = if q ∈ planarFillingBoundary δ.filling then e δ else 0 := (if_pos hqb).symm
        _ ≤ ∑ q' ∈ planarClosedPlaquetteNeighbors p,
            if q' ∈ planarFillingBoundary δ.filling then e δ else 0 :=
          Finset.single_le_sum
            (f := fun q' => if q' ∈ planarFillingBoundary δ.filling then e δ else 0)
            (fun _ _ => by split_ifs <;> positivity) hq'
    _ = ∑ q ∈ planarClosedPlaquetteNeighbors p, ∑ δ ∈ t,
        if q ∈ planarFillingBoundary δ.filling then e δ else 0 := Finset.sum_comm
    _ ≤ ∑ _q ∈ planarClosedPlaquetteNeighbors p, 2 * Real.exp (-κ) := by
      apply Finset.sum_le_sum
      intro q _
      refine le_trans (le_of_eq ?_) (planarRootWeight_sum_le t q κ hr)
      rw [Finset.sum_filter]
    _ ≤ 19 * (2 * Real.exp (-κ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast planarClosedPlaquetteNeighbors_card_le p
    _ = 38 * Real.exp (-κ) := by ring

/-- **Planar anchored norm** (`prop:ising-admissible-perturbation#planar-anchored-norm`,
the planar clause Definition 3.27 [`def:interface-perturbation`]). -/
theorem isingEffectivePlanar_anchoredContactLoad_le (hP : RootedPolymerConvergenceInput)
    (t κ : ℝ) (hκt : κ + 1 = 3 * t / 4) (hκ : 1000 ≤ κ)
    (p : isingEffectiveInterfaceContactFamily.Plaquette none) :
    anchoredContactLoad isingEffectiveInterfaceContactFamily t none p ≤
      ENNReal.ofReal (38 * Real.exp (-κ)) := by
  classical
  let p' : Bond := p
  unfold anchoredContactLoad
  refine anchoredLabelLoad_le_of_finiteBudgets hP (C := PlanarContour)
    planarContourIncompatible planarContourIncompatible_refl
    (fun _ _ h => planarContourIncompatible_symm' h) planarContourSize κ
    (fun δ => ∃ q ∈ planarContourBoundarySupport δ, p' ∈ planarClosedPlaquetteNeighbors q)
    (38 * Real.exp (-κ))
    (fun γ t ht => planar_finiteIncompatibleBudget hκ γ t ht)
    (fun t ht => planar_finiteAnchorBudget hκ p' t ht)
    planarContourSize_pos (Λ := PlanarIsingContactLabel) Subtype.val
    Subtype.val_injective _ ?_ ?_
  · intro x hx
    have hmem : p' ∈ planarIsingClusterContactCarrier x.1 := by
      by_contra hc
      exact hx (if_neg hc)
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hpq⟩
    exact ⟨i, q, hq, hpq⟩
  · intro x
    split_ifs
    · rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (orderedClusterContactTerm_le_clusterSummandAbs planarContourIncompatible
          planarContourSize κ t hκt x.1)
    · exact zero_le

/-- **Statement (`prop:ising-admissible-perturbation#anchored-norm` and
`#planar-anchored-norm`, the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]; display
`eq:interface-contact-norm`, Definition 3.27 [`def:interface-perturbation`]).**

```lean
theorem isingEffectiveInterfaceContactFamily_contactNorm (hP : RootedPolymerConvergenceInput) :
    interfaceContactNorm (38 * Real.exp 1) (3 / 4) 1400 isingEffectiveInterfaceContactFamily
```

* "for all sufficiently large `t`" (Definition 3.27 [`def:interface-perturbation`]): `interfaceContactNorm` quantifies `∀ t, 1400 ≤ t`;
* `sup_{Γ_M} sup_p` and "The plane family satisfies the same bound" (eq. (3.28) [`eq:interface-contact-norm`]): the field
  quantifies every world `w : Option InterfaceMatchingSector` (`none` = plane) and every plaquette;
* the anchored sum `Σ_{X : p ∈ N_X} |b_X| e^{-3tm_X/4}` is `anchoredContactLoad`;
* `C e^{-ct}` with absolute constants `C = 38e`, `c = 3/4`, uniform over all sectors, including
  zero face densities (Definition 3.27 [`def:interface-perturbation`]): the constants are numerals fixed before `t`, `w`, `p`.

The only premise is the input `RootedPolymerConvergenceInput` (FV18 Thm 5.4 / Rem. 5.5), applied
to finite contour families; it is the cluster-expansion input the source cites at §6.6.1 [`sec:ising-bubbles`]. -/
theorem isingEffectiveInterfaceContactFamily_contactNorm (hP : RootedPolymerConvergenceInput) :
    interfaceContactNorm (38 * Real.exp 1) (3 / 4) 1400 isingEffectiveInterfaceContactFamily := by
  intro t ht w p
  have hκt : (3 * t / 4 - 1) + 1 = 3 * t / 4 := by ring
  have hκ : 1000 ≤ 3 * t / 4 - 1 := by linarith
  have hB : 38 * Real.exp (-(3 * t / 4 - 1)) = 38 * Real.exp 1 * Real.exp (-(3 / 4) * t) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hB]
  cases w with
  | none => exact isingEffectivePlanar_anchoredContactLoad_le hP t _ hκt hκ p
  | some S => exact isingEffectiveCylinder_anchoredContactLoad_le hP t _ hκt hκ S p

end
end TiltedIsing.Impl.Ising

end
