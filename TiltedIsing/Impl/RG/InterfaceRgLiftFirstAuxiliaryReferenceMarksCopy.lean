-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLabelEligibility
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLabelReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelIncidence
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Rooted reference marks in the parallel lift-first gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- The labels of the common partial matching form a tile window in both sectors. -/
theorem liftFirst_partialMatching_commonTiles {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N)) :
    ∃ W : Finset (PeriodicTile n a b), P.support ⊆ (periodicPatternSupport n a b W : Set _) ∧
      W ⊆ canonicalMatchingTiles M ∧ W ⊆ canonicalMatchingTiles N := by
  let Λ := diagonalLattice n a b
  let _ : DecidableEq (PeriodicTile n a b) := Classical.decEq _
  let _ : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
  let W : Finset (PeriodicTile n a b) := P.labels.filter (fun p => p.1.2 = true)
  have contains (Q : HoneycombTorusMatching Λ)
      (hQ : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn Q)) : W ⊆ canonicalMatchingTiles Q := by
    intro q hq
    obtain ⟨hqP, hblack⟩ := Finset.mem_filter.mp hq
    obtain ⟨v, hv⟩ := quotientHex_surjective Λ q.1
    have hor := hQ v q.2 (hv.symm ▸ hqP)
    change Q.orientation (quotientHex Λ v) = q.2 at hor
    rw [hv] at hor
    unfold canonicalMatchingTiles
    apply Finset.mem_image.mpr
    refine ⟨q.1, ?_, Prod.ext rfl hor⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblack⟩
  refine ⟨W, ?_, contains M hM, contains N hN⟩
  rintro v ⟨i, hv⟩
  apply (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr
  by_cases hb : v.2 = true
  · exact ⟨(v, i), Finset.mem_filter.mpr ⟨hv, hb⟩, Or.inl rfl⟩
  · let q : PeriodicTile n a b := (quotientNeighbor Λ v i, i)
    have hq : q.1.2 = true := by
      rcases v with ⟨z, c⟩
      cases c <;> simp_all [q, quotientNeighbor]
    exact ⟨q, Finset.mem_filter.mpr ⟨P.paired v i hv, hq⟩,
      Or.inr (quotientNeighbor_involutive Λ i v).symm⟩

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
The reference marks of an actual normalized gas configuration embed in
the reference marks of any matching containing its connected window.
On the same anchored lift used to copy that configuration's blocks and
interaction marks, the embedding preserves closure tiles and every
multiplicity weight, including its factorial. -/
theorem auxiliaryLiftFirstGas_supportedReferenceMarks_copy_with_siteTrace {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ)
        (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let Src := {m : AuxiliaryReferenceMark U s //
          Sum.inr ⟨Sum.inl m, PUnit.unit⟩ ∈ g.support}
        ∃ copy : Src ↪ AuxiliaryReferenceMark U s',
          ∀ m : Src,
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (copy m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (copy m).1 = U.family.mass (some s) m.val.1 ∧
            (∀ l : ℕ,
              (auxiliaryLiftFirstNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inl (copy m), PUnit.unit⟩) l =
                (auxiliaryLiftFirstNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inl m.val, PUnit.unit⟩) l) ∧
            ∃ x : AuxiliaryWindowReferenceMark U M₀.localEmbedding M₀.matching P root,
              let src := U.sectorEquiv.symm
                (interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching)
              let original : AuxiliaryReferenceMark U src := ⟨x.1.val, x.2⟩
              let eqSector : s = src := (U.sectorEquiv.symm_apply_apply s).symm
              let y := auxiliaryWindowReferenceMarkEquiv U M₀.localEmbedding M₀.matching N
                P hP hM hN root height x
              original = Equiv.cast (congrArg (AuxiliaryReferenceMark U) eqSector) m.val ∧
                copy m = ⟨y.1.val, y.2⟩ := by
  intro M₀ Λ P hP root hM hWin N hN height N₀ s' Src
  let src := U.sectorEquiv.symm M₀
  have he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
  let rebase : AuxiliaryReferenceMark U s ≃ AuxiliaryReferenceMark U src :=
    Equiv.cast (congrArg (AuxiliaryReferenceMark U) he)
  have rebase_spec (w : U.family.Sector) (hw : s = w) (m : AuxiliaryReferenceMark U s) :
      let m' := Equiv.cast (congrArg (AuxiliaryReferenceMark U) hw) m
      U.projectedCarrier (some w) m'.1 = U.projectedCarrier (some s) m.1 ∧
        U.family.mass (some w) m'.1 = U.family.mass (some s) m.1 ∧
        auxiliaryReferenceMarkWeight U w t m' = auxiliaryReferenceMarkWeight U s t m := by
    subst w
    exact ⟨rfl, rfl, rfl⟩
  let Source := InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root
  let Target := InterfaceLabelsOverPattern U.family s' (U.projectedCarrier (some s')) P root
  let labels : Source ≃ Target := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
    M₀.matching N P hP hM hN root height
  let markLift (m : Src) : Source := ⟨(rebase m.val).1, by
    change ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some src) (rebase m.val).1) ⊆ _
    rw [(rebase_spec src he m.val).1]
    exact auxiliaryLiftFirstGas_supportedLabelOverPattern U s t g _ m.property P hP root hWin⟩
  let sourceMark (m : Src) : Σ x : Source, ↥(auxiliaryReferenceMarkSites U src x.val) :=
    ⟨markLift m, (rebase m.val).2⟩
  have hSource : Function.Injective sourceMark := by
    intro m₁ m₂ h
    apply Subtype.ext
    apply rebase.injective
    exact congrArg (fun q : Σ x : Source, ↥(auxiliaryReferenceMarkSites U src x.val) =>
      (⟨q.1.val, q.2⟩ : AuxiliaryReferenceMark U src)) h
  have hc (x : Source) :
      (auxiliaryReferenceMarkSites U src x.val).card =
        (auxiliaryReferenceMarkSites U s' (labels x).val).card :=
    (auxiliaryLabelLift_referenceSites_card_eq U M₀.localEmbedding M₀.matching N P hP hM hN root
      height x).symm
  let reindex := auxiliaryWindowReferenceMarkEquiv U M₀.localEmbedding M₀.matching N
    P hP hM hN root height
  let forget (q : Σ y : Target, ↥(auxiliaryReferenceMarkSites U s' y.val)) :
      AuxiliaryReferenceMark U s' := ⟨q.1.val, q.2⟩
  have hForget : Function.Injective forget := by
    intro q r h
    have he₁ : q.1 = r.1 := Subtype.ext (congrArg Sigma.fst h)
    refine Sigma.ext he₁ ?_
    cases q with
    | mk x p =>
      cases r with
      | mk y q =>
        cases he₁
        exact (Sigma.mk.inj h).2
  let copy : Src ↪ AuxiliaryReferenceMark U s' :=
    ⟨forget ∘ reindex ∘ sourceMark, hForget.comp (reindex.injective.comp hSource)⟩
  obtain ⟨W, hW, hWM, hWN⟩ :=
    liftFirst_partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
  have hmass (m : Src) : U.family.mass (some src) (rebase m.val).1 =
      U.family.mass (some s') (labels (markLift m)).val :=
    U.labelLift_mass M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height
      (markLift m)
  refine ⟨copy, fun m => ⟨?_, (hmass m).symm.trans (rebase_spec src he m.val).2.1, ?_, ?_⟩⟩
  · change auxiliaryLabelClosureTiles U M₀.localEmbedding N (labels (markLift m)).val =
      normalizedLabelTiles U s m.val.1
    have ht := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
      P hP hM hN root height W hWM hWN (markLift m) hW
    refine ht.trans ?_
    have hr (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
        cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
          (normalizedLabelTiles U w (Equiv.cast (congrArg (AuxiliaryReferenceMark U) hw) m.val).1) =
          normalizedLabelTiles U s m.val.1 := by
      subst w
      rfl
    exact hr src he (U.sectorEquiv.apply_symm_apply M₀)
  · intro l
    have hweight : auxiliaryReferenceMarkWeight U s' t (copy m) =
        auxiliaryReferenceMarkWeight U src t (rebase m.val) := by
      unfold auxiliaryReferenceMarkWeight contactActivity
      change U.family.coefficient (some s') (labels (markLift m)).val *
          Real.exp (-t * (U.family.mass (some s') (labels (markLift m)).val : ℝ)) /
            (auxiliaryReferenceMarkSites U s' (labels (markLift m)).val).card = _
      rw [← hc (markLift m)]
      have hw := U.labelLift_coefficient M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N
        P hP hM hN root height (markLift m)
      change U.family.coefficient (some src) (rebase m.val).1 =
        U.family.coefficient (some s') (labels (markLift m)).val at hw
      rw [← hmass m, ← hw]
    change auxiliaryReferenceMarkWeight U s' t (copy m) ^ l / (l.factorial : ℝ) =
      auxiliaryReferenceMarkWeight U s t m.val ^ l / (l.factorial : ℝ)
    rw [hweight, (rebase_spec src he m.val).2.2]

  · exact ⟨sourceMark m, rfl, rfl⟩

end TiltedIsing.Impl.RG
