-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityEnhancedActivity
public import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Transfer the two-copy budget to complete component types
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The support-index injection is proved for actual
histories; internal histories are then summed by the source finite-family
activity-gas inequality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance collectionBudgetTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

local instance collectionBudgetTileFintype : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _

local instance collectionBudgetTypeEq : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

/-- Exact reference support of an actual connected full component. -/
theorem sosOverlapComponent_in_reference (d : SosOverlapComponent B φ hφ) :
    (d.1 : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  intro q hq
  have hh : q ∈ sosEnlargedHistoryUnion B d.2.1 := by rw [d.2.2.2]; exact hq
  obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hh
  exact sosEnlargedComponentPattern_subset_reference B d.2.1 C hC

set_option backward.isDefEq.respectTransparency false in
/-- Complete source types automatically belong to the actual scalar
activity family. No geometric presentation is assumed of the type. -/
theorem sosOverlapComponent_mem_markedPatterns (d : SosOverlapComponent B φ hφ) :
    d.1 ∈ periodicMarkedPatterns (fun _ => physicalFootprintReference φ hφ) := by
  rw [periodicMarkedPatterns]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨sosOverlapComponent_pattern_nonempty B φ hφ d.1 d.2,
    sosOverlapComponent_in_reference B φ hφ d,
    sosEnlargedSummand_pattern_connected B d.2.1 d.1 d.2.2⟩

/-- The support fiber consists of precisely the complete connected
histories over its prescribed enlarged pattern. -/
def sosOverlapPatternFiberEquiv (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    {d : SosOverlapComponent B φ hφ // d.1 = P} ≃ SosPeriodicContributingHistory B φ hφ P where
  toFun d := d.2 ▸ d.1.2
  invFun h := ⟨⟨P,h⟩,rfl⟩
  left_inv d := by obtain ⟨⟨Q,h⟩,he⟩ := d; cases he; rfl
  right_inv h := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Summing complete enhanced component types at fixed support gives
the physical enhanced thin/fat coefficient exactly. -/
theorem sosEnhancedPatternFiber_sum (A : ℝ) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑' d : {d : SosOverlapComponent B φ hφ // d.1 = P},
      sosEnhancedComponentActivity B φ hφ A d.1) =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P *
        ENNReal.ofReal (Real.exp (A*P.card/2)) +
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P := by
  rw [← (sosOverlapPatternFiberEquiv B φ hφ P).symm.tsum_eq]
  exact sosEnhancedComponentActivity_sum B φ hφ A P

/-- Complete compatible collections whose entire patterns are inside U. -/
def SosContainedComponentFamily (U : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  {F : Finset (SosOverlapComponent B φ hφ) //
    (F : Set (SosOverlapComponent B φ hφ)).Pairwise
      (fun d e => Disjoint d.1 e.1) ∧ ∀ d ∈ F, d.1 ⊆ U}

/-- Full-history enhanced partition of one contained source copy. -/
def sosEnhancedContainedFamilySum (A : ℝ) (U : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' F : SosContainedComponentFamily B φ hφ U,
    ∏ d ∈ F.1, sosEnhancedComponentActivity B φ hφ A d

set_option backward.isDefEq.respectTransparency false in
/-- The actual complete-history collection sum is bounded by its scalar
source activity sum only after every internal history is summed. -/
theorem sosEnhancedContainedFamilySum_le_scalar (A : ℝ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnhancedContainedFamilySum B φ hφ A U ≤
      ∑ F ∈ periodicMarkedDisjointCollections (fun _ => physicalFootprintReference φ hφ) U,
        ∏ P ∈ F, (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P *
          ENNReal.ofReal (Real.exp (A*P.card/2)) +
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) := by
  let ρ := fun _ : Finset (PeriodicTile n Θ₁ Θ₂) => physicalFootprintReference φ hφ
  let valid := fun F : Finset (SosOverlapComponent B φ hφ) =>
    (F : Set (SosOverlapComponent B φ hφ)).Pairwise (fun d e => Disjoint d.1 e.1) ∧
      ∀ d ∈ F, d.1 ⊆ U
  have hinj (F) (hF : valid F) : Set.InjOn Sigma.fst (F : Set (SosOverlapComponent B φ hφ)) := by
    intro d hd e he heq
    by_contra hne
    have hdis := hF.1 hd he hne
    obtain ⟨q,hq⟩ := sosOverlapComponent_pattern_nonempty B φ hφ d.1 d.2
    exact Finset.disjoint_left.mp hdis hq (heq ▸ hq)
  have hvalid (F) (hF : valid F) : F.image Sigma.fst ∈ periodicMarkedDisjointCollections ρ U := by
    rw [periodicMarkedDisjointCollections]
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_,?_⟩
    · intro P hP
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hP
      exact Finset.mem_filter.mpr ⟨sosOverlapComponent_mem_markedPatterns B φ hφ d,hF.2 d hd⟩
    · intro P hP Q hQ hpq
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hQ
      have hsub (d : SosOverlapComponent B φ hφ) : d.1 ⊆
          canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend :=
        fun _ hq => referenceTiles_subset_canonicalMatching _ (sosOverlapComponent_in_reference B φ hφ d hq)
      exact (canonicalMatchingTiles_supportDisjoint_iff _ _ _ (hsub d) (hsub e)).mpr
        (hF.1 hd he (fun h => hpq (congrArg Sigma.fst h)))
  have hh := sosBudget_familySum_le_activityGas
    (Sigma.fst : SosOverlapComponent B φ hφ → Finset (PeriodicTile n Θ₁ Θ₂))
    (sosEnhancedComponentActivity B φ hφ A) (periodicMarkedDisjointCollections ρ U) valid hinj hvalid
  apply hh.trans_eq
  apply Finset.sum_congr rfl
  intro F hF
  apply Finset.prod_congr rfl
  intro P hP
  exact sosEnhancedPatternFiber_sum B φ hφ A P

/-- Convert the complete-history budget to the real source two-copy sum.
The finiteness hypotheses here are discharged by the actual coefficient
bounds in the eventual theorem below. -/
theorem sosEnhancedContainedFamilySum_mul_self_le (A : ℝ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ht : ∀ P, sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P ≠ ⊤)
    (hf : ∀ P, sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P ≠ ⊤) :
    sosEnhancedContainedFamilySum B φ hφ A U * sosEnhancedContainedFamilySum B φ hφ A U ≤
      ENNReal.ofReal (sosTwoCopyEnhancedSum (fun _ => physicalFootprintReference φ hφ)
        (fun P => (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toNNReal)
        (fun P => (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toNNReal) A U) := by
  let S := periodicMarkedDisjointCollections (fun _ => physicalFootprintReference φ hφ) U
  let w := fun P => (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toReal *
    Real.exp (A*P.card/2) + (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toReal
  have hw P : 0 ≤ w P := by dsimp [w]; positivity
  have he P : ENNReal.ofReal (w P) =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P *
        ENNReal.ofReal (Real.exp (A*P.card/2)) +
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P := by
    dsimp [w]
    rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ht P),ENNReal.ofReal_toReal (hf P)]
  have hprod F : ENNReal.ofReal (∏ P ∈ F, w P) = ∏ P ∈ F, ENNReal.ofReal (w P) :=
    ENNReal.ofReal_prod_of_nonneg (fun P _ => hw P)
  have hsum : ENNReal.ofReal (∑ F ∈ S, ∏ P ∈ F, w P) =
      ∑ F ∈ S, ∏ P ∈ F, ENNReal.ofReal (w P) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun F _ => Finset.prod_nonneg (fun P _ => hw P))]
    exact Finset.sum_congr rfl (fun F _ => hprod F)
  have hb : sosEnhancedContainedFamilySum B φ hφ A U ≤
      ENNReal.ofReal (∑ F ∈ S, ∏ P ∈ F, w P) := by
    rw [hsum]
    simpa only [he,S] using sosEnhancedContainedFamilySum_le_scalar B φ hφ A U
  apply (mul_le_mul' hb hb).trans_eq
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg (fun F _ => Finset.prod_nonneg (fun P _ => hw P)))]
  congr 1
  simp only [sosTwoCopyEnhancedSum,ENNReal.coe_toNNReal,ENNReal.coe_toReal,
    S,w,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

/-- Source enhanced two-copy budget with every actual internal history
retained until its sum is taken, including all union and connection fibers. -/
theorem sosCompleteTwoCopyBudget_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnhancedContainedFamilySum B φ hφ (c*β^(2/5:ℝ)) U *
          sosEnhancedContainedFamilySum B φ hφ (c*β^(2/5:ℝ)) U ≤
          ENNReal.ofReal (Real.exp (b β * U.card)) := by
  obtain ⟨c,η,ζ,a,hc,hη,hζ,ha,hEq,hbudget⟩ := sosTwoCopyBudget_of_mixedEnvelopes hMixed
  obtain ⟨C,β₀,hC,hbounds⟩ := sosSelectedPeriodicParts_bounds
  refine ⟨c,fun β => 2*ζ β+4*a β,hc,?_,?_⟩
  · simpa using (hζ.const_mul 2).add (ha.const_mul 4)
  · filter_upwards [hbudget,hbounds] with β hbudget hbounds
    obtain ⟨N,hN⟩ := hbudget
    refine ⟨N,?_⟩
    intro n Θ₁ Θ₂ hn B φ hφ U
    have hb := hbounds.2 n Θ₁ Θ₂ (fun _ =>
      some (⟨φ,hφ,B⟩ : SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
    have ht P : sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P ≠ ⊤ :=
      ne_of_lt ((hb P).1.trans_lt ENNReal.ofReal_lt_top)
    have hf P : sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P ≠ ⊤ :=
      ne_of_lt ((hb P).2.1.trans_lt ENNReal.ofReal_lt_top)
    exact (sosEnhancedContainedFamilySum_mul_self_le B φ hφ _ U ht hf).trans
      (ENNReal.ofReal_le_ofReal (hN n Θ₁ Θ₂ hn φ hφ B U))

end
end TiltedIsing.Impl.Sos
end

/-!
## Current packet

### `sosCompleteTwoCopyBudget_of_mixedEnvelopes`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosCompleteTwoCopyBudget_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnhancedContainedFamilySum B φ hφ (c*β^(2/5:ℝ)) U *
          sosEnhancedContainedFamilySum B φ hφ (c*β^(2/5:ℝ)) U ≤
          ENNReal.ofReal (Real.exp (b β * U.card))
```

Source-clause mapping:

* Exact dependency: `SosMixedEnvelopesStatement`.
* Absolute thin exponent: `c > 0` precedes temperature and all periods.
* Vanishing entropy rate: `Tendsto b atTop (𝓝 0)`.
* Uniform regime: the temperature tail precedes `N`; every larger period, actual reference, native scale record and finite containing tile set is covered.
* Complete internal histories: each `sosEnhancedContainedFamilySum` sums every compatible finite family of full connected histories; their enhanced activities use their individual source thin tests.
* Two copies: the product of the two full sums retains multiplicity between colors.
* Conclusion: `exp(b β * U.card)`, the source enhanced budget after summing all histories.
* This strengthens the scalar budget to the full-history carrier. It is not the parent locality estimate.
-/
