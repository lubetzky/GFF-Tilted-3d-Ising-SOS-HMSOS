-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelIncidence
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Partial matching coordinates for an actual common auxiliary window -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable section

/-- The quotient tile window common to two auxiliary matchings gives one
partial matching for anchored lifting, with both endpoint labels and
exactly the original triangle support (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryCommonWindow_partialMatching {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (W : Finset (PeriodicTile n a b))
    (hM : W ⊆ canonicalMatchingTiles M) (hN : W ⊆ canonicalMatchingTiles N) :
    ∃ P : TorusPartialMatching (diagonalLattice n a b),
      P.support = (periodicPatternSupport n a b W : Set _) ∧
        P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M) ∧
        P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N) := by
  let Λ := diagonalLattice n a b
  let next (t : PeriodicTile n a b) : PeriodicTile n a b := (quotientNeighbor Λ t.1 t.2, t.2)
  have hinvol : Function.Involutive next :=
    fun t => Prod.ext (quotientNeighbor_involutive Λ t.2 t.1) rfl
  let labels := W ∪ W.image next
  have hor (A : HoneycombTorusMatching Λ) (hA : W ⊆ canonicalMatchingTiles A)
      (v : QuotientHexVertex Λ) (i : Fin 3) (hi : (v, i) ∈ labels) :
      A.orientation v = i := by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (canonicalMatchingTiles_spec A _ (hA hi)).2.symm
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hi
      have hi' : q.2 = i := congrArg Prod.snd he
      have hv : quotientNeighbor Λ q.1 q.2 = v := congrArg Prod.fst he
      have hqo := (canonicalMatchingTiles_spec A q (hA hq)).2
      rw [← hv, hqo, ← A.orientation_spec,
        A.orientation_mate_of_injective (quotientNeighbor_injective n a b hn)]
      exact hqo.symm.trans hi'
  let P : TorusPartialMatching Λ :=
    { labels := labels
      unique_label := fun v i j hi hj => (hor M hM v i hi).symm.trans (hor M hM v j hj)
      paired := fun v i h => by
        change next (v, i) ∈ labels
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem next h)
        · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
          rw [← he, hinvol q]
          exact Finset.mem_union_left _ hq }
  refine ⟨P, ?_, ?_, ?_⟩
  · ext v
    rw [Finset.mem_coe, Lozenge.mem_periodicPatternSupport_iff]
    constructor
    · rintro ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ⟨(v, i), hi, Or.inl rfl⟩
      · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hi
        exact ⟨q, hq, Or.inr (congrArg Prod.fst he).symm⟩
    · rintro ⟨q, hq, rfl | rfl⟩
      · exact ⟨q.2, Finset.mem_union_left _ hq⟩
      · exact ⟨q.2, Finset.mem_union_right _ (Finset.mem_image_of_mem next hq)⟩
  · exact fun v i hi => hor M hM (quotientHex Λ v) i hi
  · exact fun v i hi => hor N hN (quotientHex Λ v) i hi

/-- A reference mark retained by the actual closure cutoff of a common
window has a carrier over its selected lifted component. -/
theorem auxiliaryLabelOverPattern_of_closureTiles_subset {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (W : Finset (PeriodicTile n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hW : P.support = (periodicPatternSupport n a b W : Set _))
    (hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (root : P.liftSupport)
    (x : U.family.Label (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
    (hx : auxiliaryLabelClosureTiles U hn M x ⊆ W) :
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
    ∃ d : diagonalLattice n a b,
      interfaceTranslateHexSet d.val (U.projectedCarrier (some s) x) ⊆ P.liftComponent root := by
  intro s
  apply (auxiliaryLabelOverPattern_iff U s x P hP root).mpr
  rw [hW]
  refine (auxiliaryLabelClosureTiles_covers_carrier U hn M x).trans ?_
  intro v hv
  obtain ⟨q, hq, he⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hv
  exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hx hq, he⟩

/-- Reference marks whose label carriers lie over the specified common
window, with the actual finite incidence fibre of each label. -/
abbrev AuxiliaryWindowReferenceMark {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport) :=
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
  Σ x : InterfaceLabelsOverPattern U.family s (U.projectedCarrier (some s)) P root,
    ↥(auxiliaryReferenceMarkSites U s x.val)

/-- The reference-mark reindexing fixed by the common lift, including the
site in the finite reference-incidence fibre of each label. -/
def auxiliaryWindowReferenceMarkEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N))
    (root : P.liftSupport) (height : ℤ) :
    AuxiliaryWindowReferenceMark U hn M P root ≃ AuxiliaryWindowReferenceMark U hn N P root :=
  Equiv.sigmaCongr (U.labelLift n a b hn M N P hconn hM hN root height) fun x =>
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe]
      exact (auxiliaryLabelLift_referenceSites_card_eq U hn M N P hconn hM hN root height x).symm)

/-- Across the actual matchings containing a common window, all eligible
reference marks can be reindexed with their original signed weight and
closure tiles. The contact denominator is the cardinality of the actual
incidence fibre. -/
theorem auxiliaryCommonWindow_referenceMarkReindex {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (W : Finset (PeriodicTile n a b))
    (hWM : W ⊆ canonicalMatchingTiles M) (hWN : W ⊆ canonicalMatchingTiles N)
    (hconn : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (t : ℝ) :
    ∃ (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport),
      P.support = (periodicPatternSupport n a b W : Set _) ∧
      ∃ e : AuxiliaryWindowReferenceMark U hn M P root ≃ AuxiliaryWindowReferenceMark U hn N P root,
        ∀ m, let m' := e m
        let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
        let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)
        auxiliaryLabelClosureTiles U hn N m'.1.val = auxiliaryLabelClosureTiles U hn M m.1.val ∧
        auxiliaryReferenceMarkWeight U s' t ⟨m'.1.val, m'.2⟩ =
          auxiliaryReferenceMarkWeight U s t ⟨m.1.val, m.2⟩ := by
  obtain ⟨P, hW, hM, hN⟩ := auxiliaryCommonWindow_partialMatching hn M N W hWM hWN
  have hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected := hW.symm ▸ hconn
  obtain ⟨q⟩ := hP.nonempty
  obtain ⟨v, hv⟩ := quotientHex_surjective _ q.val
  let root : P.liftSupport := ⟨v, show (quotientHex _ v) ∈ P.support from hv.symm ▸ q.property⟩
  let e := U.labelLift n a b hn M N P hP hM hN root 0
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
  let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)
  have hc (x) : (auxiliaryReferenceMarkSites U s x.val).card =
      (auxiliaryReferenceMarkSites U s' (e x).val).card :=
    (auxiliaryLabelLift_referenceSites_card_eq U hn M N P hP hM hN root 0 x).symm
  let f := auxiliaryWindowReferenceMarkEquiv U hn M N P hP hM hN root 0
  refine ⟨P, root, hW, f, ?_⟩
  intro m m' source target
  have hl : m'.1 = e m.1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hl]
    exact auxiliaryLabelLift_closureTiles_eq U hn M N P hP hM hN root 0 W hWM hWN m.1
      (le_of_eq hW)
  · unfold auxiliaryReferenceMarkWeight contactActivity
    change U.family.coefficient (some s') m'.1.val *
        Real.exp (-t * (U.family.mass (some s') m'.1.val : ℝ)) /
          (auxiliaryReferenceMarkSites U s' m'.1.val).card = _
    rw [hl, ← hc m.1, ← U.labelLift_mass n a b hn M N P hP hM hN root 0 m.1,
      ← U.labelLift_coefficient n a b hn M N P hP hM hN root 0 m.1]

end
end TiltedIsing.Impl.RG
