-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget
import TiltedIsing.Impl.Interface.ContactVariation
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints

/-! # Auxiliary footprints and primitive bounds on the matching cylinder -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal

noncomputable section

/-- Identify disagreeing bond orbits with contact plaquettes of the matching cylinder. -/
def auxiliaryBondOrbitEquiv (S : InterfaceMatchingSector) :
    ((Cube ⧸ (auxiliaryPeriodMap S).range) × Fin 3) ≃ InterfaceCylinderPlaquette S :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
    (QuotientAddGroup.quotientAddEquivOfEq
      (InterfaceMatchingSector.periodLattice_eq_periodHom_range S).symm).toEquiv)

private theorem auxiliaryBondOrbitEquiv_image (S : InterfaceMatchingSector) (σ : Cube → Bool) :
    auxiliaryBondOrbitEquiv S '' ((fun b : Bond =>
      ((QuotientAddGroup.mk b.1 : Cube ⧸ (auxiliaryPeriodMap S).range), b.2)) ''
      {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}) =
      auxiliaryInterfacePlaquettes S σ := by
  rw [Set.image_image]
  rfl

/-- The finite plaquette set used by the contact functional counts precisely the
disagreeing bond orbits used by the cylinder energy. -/
theorem interfacePerturbedContactFaces_card_eq_cylEnergy {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (σ : Cube → Bool)
    (hσ : (auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ).Finite) :
    (interfacePerturbedContactFaces U s σ).card =
      cylEnergy (auxiliaryPeriodMap (U.sectorEquiv s)) σ := by
  rw [← Set.ncard_coe_finset, coe_interfacePerturbedContactFaces U s σ hσ,
    Set.ncard_image_of_injective _ (U.auxiliaryPlaquetteEquiv s).symm.injective,
    ← auxiliaryBondOrbitEquiv_image, Set.ncard_image_of_injective _ (auxiliaryBondOrbitEquiv _).injective]
  rfl

private theorem auxiliaryReference_disagreement_true (S : InterfaceMatchingSector) {b : Bond}
    (hb : IsReferencePlaquette (auxiliaryReference S) b) :
    auxiliaryReference S b.1 = true := by
  by_contra hno
  have hfalse : auxiliaryReference S b.1 = false := Bool.eq_false_iff.mpr hno
  have hnext : auxiliaryReference S (b.1 + TiltedIsing.unitVec b.2) = true := by
    cases he : auxiliaryReference S (b.1 + TiltedIsing.unitVec b.2)
    · exact (hb (hfalse.trans he.symm)).elim
    · rfl
  have hmono := matchingSurface_monotone S.planeMatching
    (b.1 + TiltedIsing.unitVec b.2) b.2 hnext
  rw [add_sub_cancel_right] at hmono
  exact hno hmono

/-- The finite full reference window has cardinality equal to the reference cylinder energy. -/
theorem auxiliary_referenceOrbitArea (S : InterfaceMatchingSector) :
    ∃ W : Finset (CylOrientedFace (auxiliaryPeriodMap S)),
      (W : Set _) = cylOrientedFace (auxiliaryPeriodMap S) ''
        orientedReferenceFaces (auxiliaryReference S) ∧
      W.card = cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S) := by
  let σ := auxiliaryReference S
  let P := auxiliaryPeriodMap S
  let B := (fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
    {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}
  have hB : B.Finite := by
    have h := (auxiliaryReference_plaquettes_finite S).preimage
      (auxiliaryBondOrbitEquiv S).injective.injOn
    rw [← auxiliaryBondOrbitEquiv_image] at h
    rwa [Set.preimage_image_eq _ (auxiliaryBondOrbitEquiv S).injective] at h
  let tag : ((Cube ⧸ P.range) × Fin 3) → CylOrientedFace P := fun b => (b, true)
  have htag : Function.Injective tag := fun _ _ h => congrArg Prod.fst h
  have hW : tag '' B = cylOrientedFace P '' orientedReferenceFaces σ := by
    rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(b, true), ⟨hb, auxiliaryReference_disagreement_true S hb⟩, rfl⟩
    · rintro ⟨⟨b, v⟩, ⟨hb, hv⟩, rfl⟩
      change σ b.1 = v at hv
      have htag' : v = true := hv.symm.trans (auxiliaryReference_disagreement_true S hb)
      subst v
      exact ⟨b, hb, by
        change (tag (QuotientAddGroup.mk b.1, b.2)) = cylOrientedFace P (b, σ b.1)
        rw [htag']
        rfl⟩
  let hfin := hB.image tag
  refine ⟨hfin.toFinset, hfin.coe_toFinset.trans hW, ?_⟩
  rw [← Set.ncard_coe_finset, hfin.coe_toFinset, Set.ncard_image_of_injective _ htag]
  rfl

/-- Base components of an actual auxiliary history on the matching's own cylinder. -/
abbrev AuxiliaryHistoryBaseComponent {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :=
  (cylInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent

/-- The expanded footprint of a base component, as a finite set on the matching cylinder
(§3.3.6 [`sec:interface-perturbed-projected-history`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def auxiliaryHistoryExpandedFootprint {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (B : AuxiliaryHistoryBaseComponent X) :
    Finset (CylOrientedFace (auxiliaryPeriodMap S)) :=
  (show (cylOrientedFace (auxiliaryPeriodMap S) '' cylInterfaceExpandedFootprint X.history B).Finite
    from by
      obtain ⟨W, hW, _⟩ := auxiliary_referenceOrbitArea S
      have hfin := W.finite_toSet
      rw [hW] at hfin
      exact hfin.subset (Set.image_mono fun _ hq => hq.1)).toFinset

/-- Each auxiliary expanded footprint contains its original footprint (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem auxiliaryHistoryExpandedFootprint_contains_old {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (B : AuxiliaryHistoryBaseComponent X) :
    cylOrientedFace (auxiliaryPeriodMap S) ''
      (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).1 ⊆
      (auxiliaryHistoryExpandedFootprint X B : Set _) := by
  rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
  exact Set.image_mono (cylInterfaceExpandedFootprint_old_subset X.history B)

/-- The first overlap regrouping of an auxiliary history. Each block retains
exactly the base components whose expanded footprints form that block. -/
def auxiliaryHistoryExpandedComponents {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) : Finset (Finset (AuxiliaryHistoryBaseComponent X)) :=
  mixedComponents (auxiliaryHistoryExpandedFootprint X) Finset.univ

/-- Regrouping an actual auxiliary history covers all its base components with connected blocks
whose expanded footprints are disjoint across blocks (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryHistoryExpandedComponents_isOverlapPartition {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    IsOverlapPartition (auxiliaryHistoryExpandedFootprint X) Finset.univ
      (auxiliaryHistoryExpandedComponents X) :=
  mixedComponents_isOverlapPartition _ _

/-- Each black triangle of an auxiliary matching gives one reference face orbit, including
in sectors with no vertical lozenges. Thus the reference cylinder area is the torus area. -/
theorem auxiliaryReference_cylEnergy_eq_torusArea (S : InterfaceMatchingSector) :
    cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S) = torusArea S.n S.Θ₁ S.Θ₂ := by
  let L := diagonalLattice S.n S.Θ₁ S.Θ₂
  let M := S.planeMatching
  let g : HexCoord → InterfaceCylinderPlaquette S := fun p =>
    (M.val (blackVertex p), QuotientAddGroup.mk (matchingFaceCube M p))
  have hperiod (p : HexCoord) (d : L) : g (p + d.val) = g p := by
    have hdir : M.val (blackVertex (p + d.val)) = M.val (blackVertex p) := by
      simpa [translateHex, blackVertex] using M.choice_translate d d.property (blackVertex p)
    refine Prod.ext hdir ?_
    change (QuotientAddGroup.mk (matchingFaceCube M (p + d.val)) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (matchingFaceCube M p)
    rw [matchingFaceCube_translate M d p]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hmem : matchingPeriodHom M d ∈ S.periodLattice := by
      rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range]
      exact ⟨d, rfl⟩
    simpa using hmem
  have heq (p q : HexCoord) (h : g p = g q) :
      (QuotientAddGroup.mk p : HexCoord ⧸ L) = QuotientAddGroup.mk q := by
    have hd : M.val (blackVertex p) = M.val (blackVertex q) := congrArg Prod.fst h
    have hc : matchingFaceCube M p - matchingFaceCube M q ∈ S.periodLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd h)
    rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hc
    obtain ⟨d, hc⟩ := hc
    have hface : matchingFaceCube M (q + d.val) = matchingFaceCube M p := by
      rw [matchingFaceCube_translate M d q, hc]
      abel
    have hdir : M.val (blackVertex (q + d.val)) = M.val (blackVertex p) := by
      exact (congrArg Prod.fst (hperiod q d)).trans hd.symm
    have hcoord : blackVertex (q + d.val) = blackVertex p := by
      have h₁ := congrArg Prod.fst (matchingFaceCube_edge M (q + d.val))
      have h₂ := congrArg Prod.fst (matchingFaceCube_edge M p)
      rw [hface, hdir] at h₁
      exact h₁.symm.trans h₂
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hp : q + d.val = p := congrArg Prod.fst hcoord
    rw [← hp]
    simp
  let f : (HexCoord ⧸ L) → InterfaceCylinderPlaquette S := fun x => g x.out
  have hf : Function.Injective f := by
    intro x y h
    simpa only [QuotientAddGroup.out_eq'] using heq x.out y.out h
  have hrange : Set.range g = Set.range f := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      let x : HexCoord ⧸ L := QuotientAddGroup.mk p
      have hd : p - x.out ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp
        (QuotientAddGroup.out_eq' x).symm
      exact ⟨x, by simpa [f] using (hperiod x.out ⟨p - x.out, hd⟩).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x.out, rfl⟩
  have hfaces : auxiliaryInterfacePlaquettes S (auxiliaryReference S) = Set.range g := by
    ext q
    constructor
    · rintro ⟨⟨a, j⟩, ha, rfl⟩
      have htrue := auxiliaryReference_disagreement_true S (b := (a, j)) ha
      have hfalse : auxiliaryReference S (a + TiltedIsing.unitVec j) = false := by
        cases hh : auxiliaryReference S (a + TiltedIsing.unitVec j)
        · rfl
        · exact (ha (htrue.trans hh.symm)).elim
      obtain ⟨p, hj, ha⟩ := matchingSurface_face M a j ⟨htrue, hfalse⟩
      exact ⟨p, by simp [g, interfaceCylinderPlaquetteProjection, hj, ha]⟩
    · rintro ⟨p, rfl⟩
      have h := matchingFaceCube_surface M p
      refine ⟨(matchingFaceCube M p, M.val (blackVertex p)), ?_, rfl⟩
      change matchingSurface M (matchingFaceCube M p) ≠
        matchingSurface M (matchingFaceCube M p + TiltedIsing.unitVec (M.val (blackVertex p)))
      rw [h.1, h.2]
      decide
  change (((fun b : Bond => ((QuotientAddGroup.mk b.1 :
    Cube ⧸ (auxiliaryPeriodMap S).range), b.2)) ''
    {b : Bond | auxiliaryReference S b.1 ≠
      auxiliaryReference S (b.1 + TiltedIsing.unitVec b.2)}).ncard) = _
  rw [← Set.ncard_image_of_injective _ (auxiliaryBondOrbitEquiv S).injective,
    auxiliaryBondOrbitEquiv_image, hfaces, hrange, Set.ncard_range_of_injective hf]
  exact diagonalTorus_card S.n S.Θ₁ S.Θ₂

private theorem interfacePerturbedEnergy_abs_le_cylEnergy {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ) (ht : U.threshold ≤ t)
    (σ : Cube → Bool) (hσ : (auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ).Finite) :
    |interfacePerturbedEnergy U s t σ| ≤
      (cylEnergy (auxiliaryPeriodMap (U.sectorEquiv s)) σ : ℝ) *
        (U.normC * Real.exp (-U.normc * t)) := by
  let I := interfacePerturbedContactFaces U s σ
  have h := (interfaceContactVariation U.family U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
    (fun _ => True) (fun _ => True) I I).1
  rw [show (I.card : ℝ) = (cylEnergy (auxiliaryPeriodMap (U.sectorEquiv s)) σ : ℝ) by
    exact_mod_cast interfacePerturbedContactFaces_card_eq_cylEnergy U s σ hσ] at h
  simpa [interfacePerturbedEnergy, interfaceContactFunctional, restrictedContactEnergy,
    restrictedContactTerm] using h

/-- The positive primitive completion is finite on every sector at sufficiently large
weight temperature. The two exponents use the reference cylinder area and the anchored contact
and auxiliary history budget rates (Step 1 of the proof of Proposition 4.15 [`st:interface-completion-bounds`]). -/
theorem interfaceAuxiliaryPrimitive_bounds {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ t ≥ t₀, ∀ s : U.family.Sector,
      let δ := U.normC * Real.exp (-U.normc * t)
      let S := U.sectorEquiv s
      let A := (torusArea S.n S.Θ₁ S.Θ₂ : ℝ)
      ENNReal.ofReal (Real.exp (-δ * A)) ≤ interfacePerturbedPositivePrimitiveCompletion U s t ∧
      interfacePerturbedPositivePrimitiveCompletion U s t ≤
        ENNReal.ofReal (Real.exp ((δ + C * Real.exp (-c * (t - δ))) * A)) := by
  obtain ⟨C, c, t₁, hC, hc, hb⟩ := interfacePerturbedAuxiliaryBudget
  refine ⟨C, c, max U.threshold (max 0 (t₁ + U.normC)), hC, hc, ?_⟩
  intro t ht s
  let δ := U.normC * Real.exp (-U.normc * t)
  let S := U.sectorEquiv s
  let A := (cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S) : ℝ)
  change ENNReal.ofReal (Real.exp (-δ * (torusArea S.n S.Θ₁ S.Θ₂ : ℝ))) ≤
      interfacePerturbedPositivePrimitiveCompletion U s t ∧
    interfacePerturbedPositivePrimitiveCompletion U s t ≤
      ENNReal.ofReal (Real.exp ((δ + C * Real.exp (-c * (t - δ))) *
        (torusArea S.n S.Θ₁ S.Θ₂ : ℝ)))
  rw [← auxiliaryReference_cylEnergy_eq_torusArea S]
  change ENNReal.ofReal (Real.exp (-δ * A)) ≤ interfacePerturbedPositivePrimitiveCompletion U s t ∧
    interfacePerturbedPositivePrimitiveCompletion U s t ≤
      ENNReal.ofReal (Real.exp ((δ + C * Real.exp (-c * (t - δ))) * A))
  have htU := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hδ : δ ≤ U.normC := by
    have he : Real.exp (-U.normc * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le) ht0)
    simpa [δ] using mul_le_mul_of_nonneg_left he U.normC_pos.le
  have ht₁ : t₁ ≤ t - δ := by
    have h : t₁ + U.normC ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    linarith
  have href := interfacePerturbedEnergy_abs_le_cylEnergy U s t htU
    (auxiliaryReference S) (auxiliaryReference_plaquettes_finite S)
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      (interfacePerturbedPositivePrimitiveCompletion_reference_le U s t)
    linarith [neg_abs_le (interfacePerturbedEnergy U s t (auxiliaryReference S))]
  · by_cases hN : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2
    · obtain ⟨W, hW, hWA⟩ := auxiliary_referenceOrbitArea S
      have hfull (X : AuxiliaryInterfaceHistory S) :
          X.history.ExpandedFootprintsIn (W : Set _) := by
        intro B q hq
        rw [hW]
        obtain ⟨b, hb, rfl⟩ := hq
        exact ⟨b, hb.1, rfl⟩
      have hbudget := hb (t - δ) ht₁ S W hW.le
      unfold auxiliaryHistorySum at hbudget
      rw [ite_eq_left hN] at hbudget
      have hfullsum := (Equiv.subtypeUnivEquiv hfull).tsum_eq
        (fun X : AuxiliaryInterfaceHistory S => ENNReal.ofReal (Real.exp (-(t - δ) * X.history.excess)))
      change (∑' X : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn (W : Set _)},
        ENNReal.ofReal (Real.exp (-(t - δ) * X.1.history.excess))) = _ at hfullsum
      rw [hfullsum] at hbudget
      unfold interfacePerturbedPositivePrimitiveCompletion
      rw [ite_eq_left hN]
      calc
        _ ≤ ∑' X : AuxiliaryInterfaceHistory S, ENNReal.ofReal (Real.exp (δ * A)) *
            ENNReal.ofReal (Real.exp (-(t - δ) * X.history.excess)) := by
          apply ENNReal.tsum_le_tsum
          intro X
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
          have henergy := (le_abs_self _).trans (interfacePerturbedEnergy_abs_le_cylEnergy
            U s t htU X.history.interface (auxiliaryHistory_plaquettes_finite U s X hN))
          change interfacePerturbedEnergy U s t X.history.interface ≤
            (cylEnergy (auxiliaryPeriodMap S) X.history.interface : ℝ) * δ at henergy
          unfold CylCompleteHistory.excess
          change -t * (_ - A) + _ ≤ δ * A + -(t - δ) * (_ - A)
          linarith
        _ ≤ ENNReal.ofReal (Real.exp (δ * A)) *
            ENNReal.ofReal (Real.exp (C * Real.exp (-c * (t - δ)) * W.card)) := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl hbudget
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hWA]
          congr 2
          change δ * A + C * Real.exp (-c * (t - δ)) * A =
            (δ + C * Real.exp (-c * (t - δ))) * A
          ring
    · rw [interfacePerturbedPositivePrimitiveCompletion_of_noVertical U s t (Nat.eq_zero_of_not_pos hN)]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      exact (le_abs_self _).trans (href.trans (by
        change A * δ ≤ (δ + C * Real.exp (-c * (t - δ))) * A
        have h : 0 ≤ C * Real.exp (-c * (t - δ)) * A := by
          exact mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Nat.cast_nonneg _)
        linarith))

end
end TiltedIsing.Impl.Interface

/-!
## `interfaceAuxiliaryPrimitive_bounds`

```lean
theorem interfaceAuxiliaryPrimitive_bounds {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ t ≥ t₀, ∀ s : U.family.Sector,
      let δ := U.normC * Real.exp (-U.normc * t)
      let S := U.sectorEquiv s
      let A := (torusArea S.n S.Θ₁ S.Θ₂ : ℝ)
      ENNReal.ofReal (Real.exp (-δ * A)) ≤ interfacePerturbedPositivePrimitiveCompletion U s t ∧
      interfacePerturbedPositivePrimitiveCompletion U s t ≤
        ENNReal.ofReal (Real.exp ((δ + C * Real.exp (-c * (t - δ))) * A))
```

* Step 1 of the proof of Proposition 4.15 [`st:interface-completion-bounds`] quantify over the admissible contact perturbation and every matching sector. `U` supplies the
  anchored norm and `s` selects the matching and its own cylinder through `U.sectorEquiv`.
* The constants `C,c,t₀` precede the temperature and the sector. `C exp (-c u)`
  is the uniform auxiliary-history rate at weight temperature `u`, and
  `δ = U.normC * exp (-U.normc * t)` is the contact rate.
* `A = torusArea S.n S.Θ₁ S.Θ₂` is the source's `N₀`; each black triangle gives
  precisely one reference face orbit by `auxiliaryReference_cylEnergy_eq_torusArea`.
* The first inequality is the empty-history lower bound. The second is the
  full sum at shifted temperature `t - δ` times the contact prefactor. It also
  gives finiteness in `ℝ≥0∞`. The inactive vertical branch is included.
-/

/-!
## `auxiliaryHistoryExpandedComponents_isOverlapPartition`

```lean
theorem auxiliaryHistoryExpandedComponents_isOverlapPartition {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    IsOverlapPartition (auxiliaryHistoryExpandedFootprint X) Finset.univ
      (auxiliaryHistoryExpandedComponents X)
```

* Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. `X` is a complete auxiliary history over a
  matching sector with its own period map. Its base components carry
  the true expanded footprint on that cylinder.
* The partition covers every base component. Each block is nonempty and
  connected under expanded-footprint overlap. Distinct blocks have disjoint
  expanded footprints. This is the first regrouping, before witness enlargement.
-/
