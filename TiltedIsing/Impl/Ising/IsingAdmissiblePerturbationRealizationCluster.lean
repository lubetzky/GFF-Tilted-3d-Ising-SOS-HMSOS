-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationInstance
public import TiltedIsing.Impl.Ising.RestrictedGasClusterHelpers

import Mathlib.Tactic

/-!
# The contact functional on a matching cylinder is the cluster potential

On the cylinder of one matching sector `S`, the contact functional of the ordered-cluster family
(eq. (3.27) [`eq:interface-contact-functional`]) evaluated at the
embedded image of a finite set `J` of cylinder plaquettes is the normalized cluster potential
`clusterPotential` of the hard-core contour gas, which is the sum `eq:ising-U-clusters`
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). Only the identification of the summands is used: the factorial sits in `b_X`,
the activity is `exp(-t m_X)`, and clusters with vanishing Ursell coefficient contribute zero.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge

noncomputable section

/-- **Statement (`prop:ising-admissible-perturbation`, identification with
`eq:ising-U-clusters`, the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).**

```lean
theorem isingEffectiveContactFunctional_eq_clusterPotential (β : ℝ) (S : InterfaceMatchingSector)
    (J : Finset (Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching))) :
    (interfaceContactFunctional isingEffectiveInterfaceContactFamily β (some S)).U
        (J.map (isingEffectiveContourSectorPlaquetteEquiv S).toEmbedding) =
      clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches J
```
The left-hand side is `Σ_X b_X e^{-β m_X} 1[carrier of X meets J]` over the retained labels, the
right-hand side is `-Σ_X φᵀ(X) e^{-β m_X}/k!` over ordered tuples touching `J`. No summability is
assumed: both sides are `tsum`s and the identity is termwise. -/
theorem isingEffectiveContactFunctional_eq_clusterPotential (β : ℝ) (S : InterfaceMatchingSector)
    (J : Finset (Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching))) :
    (interfaceContactFunctional isingEffectiveInterfaceContactFamily β (some S)).U
        (J.map (isingEffectiveContourSectorPlaquetteEquiv S).toEmbedding) =
      clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches J := by
  classical
  let e := isingEffectiveContourSectorPlaquetteEquiv S
  let T := MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching
  let g : T → ℝ := fun K =>
    if ClusterMeetsSupport matchingSectorUrsellTupleTouches K J then
      matchingSectorUrsellTupleTerm β K else 0
  have hterm : ∀ x : IsingEffectiveCylinderLabel S,
      contactActivity isingEffectiveInterfaceContactFamily β (some S) x *
        contactIndicator isingEffectiveInterfaceContactFamily (some S) x
          (J.map e.toEmbedding) = -g x.1 := by
    intro x
    have hmeet :
        (∃ p, p ∈ J.map e.toEmbedding ∧
          p ∈ isingEffectiveInterfaceContactFamily.carrier (some S) x) ↔
        ClusterMeetsSupport matchingSectorUrsellTupleTouches x.1 J := by
      constructor
      · rintro ⟨p, hp, hpc⟩
        rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hc : e q ∈ isingEffectiveCylinderCarrier S x := hpc
        rcases Finset.mem_map.mp hc with ⟨q', hq', hqq'⟩
        have hq'q := e.injective hqq'
        subst hq'q
        exact ⟨q', hq, (mem_isingMatchingClusterContactCarrier_iff _ _).mp hq'⟩
      · rintro ⟨q, hq, hqt⟩
        exact ⟨e q, Finset.mem_map.mpr ⟨q, hq, rfl⟩,
          Finset.mem_map.mpr ⟨q, (mem_isingMatchingClusterContactCarrier_iff _ _).mpr hqt, rfl⟩⟩
    have hcoef : isingEffectiveInterfaceContactFamily.coefficient (some S) x =
        -((matchingSectorUrsellCoefficient x.1).re / (Nat.factorial (x.1.1 + 1) : ℝ)) := rfl
    have hmass : isingEffectiveInterfaceContactFamily.mass (some S) x =
        matchingSectorUrsellTupleMass x.1 := rfl
    have hprod : ∏ i : Fin (x.1.1 + 1), MatchingCylinder.activity β (x.1.2 i) =
        Real.exp (-β * (matchingSectorUrsellTupleMass x.1 : ℝ)) := by
      unfold MatchingCylinder.activity matchingSectorUrsellTupleMass
      rw [← Real.exp_sum]
      congr 1
      rw [Nat.cast_sum, Finset.mul_sum]
    have hind : contactIndicator isingEffectiveInterfaceContactFamily (some S) x
        (J.map e.toEmbedding) =
        if ClusterMeetsSupport matchingSectorUrsellTupleTouches x.1 J then 1 else 0 := by
      unfold contactIndicator
      exact if_congr hmeet rfl rfl
    have hk : (Nat.factorial (x.1.1 + 1) : ℝ) ≠ 0 := by positivity
    simp only [contactActivity, hind, hcoef, hmass, g, matchingSectorUrsellTupleTerm, hprod]
    by_cases hm : ClusterMeetsSupport matchingSectorUrsellTupleTouches x.1 J
    · simp only [hm, ite_true]
      ring
    · simp [hm]
  have hzero : Function.support g ⊆ {K : T | matchingSectorUrsellCoefficient K ≠ 0} := by
    intro K hK
    by_contra hc
    apply hK
    have hc' : matchingSectorUrsellCoefficient K = 0 := not_not.mp hc
    simp [g, matchingSectorUrsellTupleTerm, hc']
  change ∑' x : IsingEffectiveCylinderLabel S,
      contactActivity isingEffectiveInterfaceContactFamily β (some S) x *
        contactIndicator isingEffectiveInterfaceContactFamily (some S) x
          (J.map e.toEmbedding) = _
  rw [tsum_congr hterm, tsum_neg]
  unfold clusterPotential
  congr 1
  exact tsum_subtype_eq_of_support_subset (f := g) (s := {K : T | matchingSectorUrsellCoefficient K ≠ 0})
    hzero

end
end TiltedIsing.Impl.Ising

end
