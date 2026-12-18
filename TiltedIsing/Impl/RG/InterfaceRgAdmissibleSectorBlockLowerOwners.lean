-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalReindex
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Pairing the two lower-stage defect families -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Corresponding anchored change supports give corresponding defect owners
in a pair of actual separated stage decompositions. -/
theorem axisOwners_of_lift {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {σ τ σ' τ' : Cube → Bool} (W : Set HexVertex) (A D : Cube)
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty) (hp : combineCylAxisDefectFamily G i τ F hF = σ)
    (F' : Finset (CylAxisDefect G' i τ')) (hF' : CylAxisDefectFamilySeparated F')
    (hF'ne : ∀ d ∈ F', d.support.Nonempty) (hp' : combineCylAxisDefectFamily G' i τ' F' hF' = σ')
    (hperσ : CylPeriodic G σ) (hperτ : CylPeriodic G τ)
    (hlift : ∀ c, σ c ≠ τ c → ∃ d : L, IsWCube W (c + G d + A))
    (hchanges : ∀ c, σ' (c - D) ≠ τ' (c - D) ↔
      ∃ d : L, let x := c - G' d
        IsWCube W x ∧ σ (x - A) ≠ τ (x - A)) :
    let q (c : Cube) : CylAxisSquareTorus G i := QuotientAddGroup.mk (axisProjection i c)
    let q' (c : Cube) : CylAxisSquareTorus G' i := QuotientAddGroup.mk (axisProjection i c)
    (∀ x y, IsWCube W x → IsWCube W y → σ (x - A) ≠ τ (x - A) → σ (y - A) ≠ τ (y - A) →
      (q (x - A) = q (y - A) ↔ q' (x - D) = q' (y - D)) ∧
      (CylAxisQuotientSqStarAdj G i (q (x - A)) (q (y - A)) ↔
        CylAxisQuotientSqStarAdj G' i (q' (x - D)) (q' (y - D)))) →
    ∃ e : (↥F) ≃ (↥F'),
      ∀ (d : ↥F) c, IsWCube W c → σ (c - A) ≠ τ (c - A) →
        (q (c - A) ∈ d.val.support ↔ q' (c - D) ∈ (e d).val.support) := by
  intro q q' hrel
  let Z := {c : Cube // IsWCube W c ∧ σ (c - A) ≠ τ (c - A)}
  let f (c : Z) := q (c.val - A)
  let g (c : Z) := q' (c.val - D)
  have perColumn (P : L →+ Cube) (c : Cube) (d : L) :
      (QuotientAddGroup.mk (axisProjection i (c + P d)) : CylAxisSquareTorus P i) =
        QuotientAddGroup.mk (axisProjection i c) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨d, ?_⟩
    change axisProjection i (P d) = axisProjection i (c + P d) - axisProjection i c
    rw [map_add, add_sub_cancel_left]
  have hf : Set.range f = q '' {c | σ c ≠ τ c} := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val - A, x.property.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd⟩ := hlift c hc
      refine ⟨⟨c + G d + A, hd, ?_⟩, ?_⟩
      · rwa [add_sub_cancel_right, hperσ, hperτ]
      · change q (c + G d + A - A) = q c
        rw [add_sub_cancel_right]
        exact perColumn G c d
  have hg : Set.range g = q' '' {c | σ' c ≠ τ' c} := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val - D, (hchanges x.val).mpr
        ⟨0, by simpa only [map_zero, sub_zero] using x.property⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have hc' : σ' (c + D - D) ≠ τ' (c + D - D) := by rwa [add_sub_cancel_right]
      obtain ⟨d, hd, hdiff⟩ := (hchanges (c + D)).mp hc'
      refine ⟨⟨c + D - G' d, hd, hdiff⟩, ?_⟩
      change q' (c + D - G' d - D) = q' c
      rw [show c + D - G' d - D = c + G' (-d) by rw [map_neg]; abel]
      exact perColumn G' c (-d)
  obtain ⟨e, he⟩ := exists_rangeEquiv f g (fun x y =>
    (hrel x.val y.val x.property.1 y.property.1 x.property.2 y.property.2).1)
  let ef : ↥(q '' {c | σ c ≠ τ c}) ≃ Set.range f :=
    Equiv.subtypeEquivRight (fun x => by rw [hf])
  let eg : Set.range g ≃ ↥(q' '' {c | σ' c ≠ τ' c}) :=
    Equiv.subtypeEquivRight (fun x => by rw [hg])
  let E := ef.trans (e.trans eg)
  have mapAnchor (x : Z) :
      (E ⟨q (x.val - A), x.val - A, x.property.2, rfl⟩).val = q' (x.val - D) := by
    change (e ⟨f x, x, rfl⟩).val = g x
    rw [he]
  have adj (u v : ↥(q '' {c | σ c ≠ τ c})) :
      CylAxisQuotientSqStarAdj G i u v ↔ CylAxisQuotientSqStarAdj G' i (E u) (E v) := by
    obtain ⟨x, hx⟩ := (ef u).property
    obtain ⟨y, hy⟩ := (ef v).property
    have hu : u = ⟨q (x.val - A), x.val - A, x.property.2, rfl⟩ := Subtype.ext hx.symm
    have hv : v = ⟨q (y.val - A), y.val - A, y.property.2, rfl⟩ := Subtype.ext hy.symm
    rw [hu, hv]
    change CylAxisQuotientSqStarAdj G i (q (x.val - A)) (q (y.val - A)) ↔
      CylAxisQuotientSqStarAdj G' i
        (E ⟨q (x.val - A), x.val - A, x.property.2, rfl⟩).val
        (E ⟨q (y.val - A), y.val - A, y.property.2, rfl⟩).val
    rw [mapAnchor x, mapAnchor y]
    exact (hrel x.val y.val x.property.1 y.property.1 x.property.2 y.property.2).2
  obtain ⟨eFamily, heFamily⟩ := axisFamilies_equiv_of_supportEquiv F hF hFne hp F' hF' hF'ne hp'
    q rfl q' rfl E adj
  refine ⟨eFamily, fun d c hc h => ?_⟩
  have he := heFamily d ⟨q (c - A), c - A, h, rfl⟩
  rw [mapAnchor (⟨c, hc, h⟩ : Z)] at he
  exact he

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The actual source and destination lower defect owners correspond on each
anchored changed column. The correspondence covers winding supports via the
two transverse quotient relations (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerStageCopy_familyEquiv
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N'
    let G₀ := matchingPeriodHom (S₀).planeMatching
    let q (i : Fin 3) (c : Cube) : CylAxisSquareTorus G₀ i := QuotientAddGroup.mk (axisProjection i c)
    let q' (i : Fin 3) (c : Cube) : CylAxisSquareTorus G i := QuotientAddGroup.mk (axisProjection i c)
    ∃ T' S' : Cube → Bool,
      CylInterface G T' ∧ CylInterface G S' ∧ IsHMSOSSurface T' ∧ IsSosInputSurface S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T T' ∧ AuxiliaryStageCopySupport N' W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 = 0 → T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 ≠ 0 → tetris 0 T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 = 0 → S' = T') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 ≠ 0 → tetris 1 S' = T' ∧ HasFiberEnds 1 T') ∧
      (∃ (F : Finset (CylAxisDefect G 0 (matchingSurface N'))) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig 0 d.configuration)) ∧
          combineCylAxisDefectFamily G 0 (matchingSurface N') F hsep = T' ∧
          ∃ e : ↥B.val.history.lower.outerDefects ≃ ↥F,
            ∀ (d : ↥B.val.history.lower.outerDefects) c, IsWCube W c → T (c - A) ≠ φ (c - A) →
              (q 0 (c - A) ∈ d.val.support ↔ q' 0 (c - D) ∈ (e d).val.support)) ∧
      (∃ (F : Finset (CylAxisDefect G 1 T')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig 1 d.configuration)) ∧
          combineCylAxisDefectFamily G 1 T' F hsep = S' ∧
          ∃ e : ↥B.val.history.lower.innerDefects ≃ ↥F,
            ∀ (d : ↥B.val.history.lower.innerDefects) c, IsWCube W c → S (c - A) ≠ T (c - A) →
              (q 1 (c - A) ∈ d.val.support ↔ q' 1 (c - D) ∈ (e d).val.support)) := by
  intro N' a b A D W T S φ G G₀ q q'
  obtain ⟨T', S', hT, hS, ht, hs, hcopy, hTdiff, hSdiff, hdiff, h0, htSort, h1, hsSort,
    ⟨F₀, hF₀, hf₀, hp₀⟩, ⟨F₁, hF₁, hf₁, hp₁⟩⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_defectFamilies U s B P hP root hM hW N hL hN
      h₃M h₃N height
  refine ⟨T', S', hT, hS, ht, hs, hcopy, hTdiff, hSdiff, hdiff, h0, htSort, h1, hsSort,
    ⟨F₀, hF₀, hf₀, hp₀, ?_⟩, ⟨F₁, hF₁, hf₁, hp₁, ?_⟩⟩
  all_goals
    have anchor (x : Cube) (hx : IsWCube W x) : IsWCube W (x - A) := by
      intro j
      rw [sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, a, diagProj])]
      exact hx j
    have hrel := auxiliaryNormalizedBlock_lowerSupport_quotientRelations U s B P hP root hM hW
      N' hN h₃M height 0 (D - A)
    have shift (c : Cube) : c - A - (D - A) = c - D := by abel
  · refine axisOwners_of_lift 0 W A D B.val.history.lower.outerDefects
      B.val.history.lower.outerSeparated B.val.history.lower.outerSupportsNonempty
      B.val.history.lower.intermediateIsPatch.symm F₀ hF₀ (fun d hd => (hf₀ d hd).1) hp₀
      B.val.history.lower.intermediatePeriodic.1 (auxiliaryReference_periodic S₀)
      (fun c hc => auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
        T (Or.inl rfl) c hc a) hTdiff ?_
    intro x y hx hy hxc hyc
    have hr := hrel.1 (x - A) (y - A) (anchor x hx) (anchor y hy) hxc hyc
    simpa only [sub_zero, shift] using hr
  · have lift (c : Cube) (hc : S c ≠ T c) : ∃ d : Λ, IsWCube W (c + G₀ d + A) := by
      by_cases h : T c = φ c
      · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
          S (Or.inr (Or.inl rfl)) c (fun he => hc (he.trans h.symm)) a
      · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
          T (Or.inl rfl) c h a
    refine axisOwners_of_lift 1 W A D B.val.history.lower.innerDefects
      B.val.history.lower.innerSeparated B.val.history.lower.innerSupportsNonempty
      B.val.history.lower.finalIsPatch.symm F₁ hF₁ (fun d hd => (hf₁ d hd).1) hp₁
      B.val.history.lower.finalPeriodic.1 B.val.history.lower.intermediatePeriodic.1 lift hdiff ?_
    intro x y hx hy hxc hyc
    have hr := hrel.2 (x - A) (y - A) (anchor x hx) (anchor y hy) hxc hyc
    simpa only [sub_zero, shift] using hr

end TiltedIsing.Impl.RG
