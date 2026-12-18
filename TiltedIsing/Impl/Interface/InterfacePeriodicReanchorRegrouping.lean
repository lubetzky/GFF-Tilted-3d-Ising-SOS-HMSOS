-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorRestriction
public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartRetention
import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintGraph

/-! # The regrouped cutoff under diagonal reanchoring -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem mixedComponents_image_of_disjoint
    {X Y F G : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq F] [DecidableEq G]
    (f : X → Y) (hf : Function.Injective f)
    (B : Finset X) (P : X → Finset F) (Q : Y → Finset G)
    (hP : ∀ x y, Disjoint (Q (f x)) (Q (f y)) ↔ Disjoint (P x) (P y)) :
    mixedComponents Q (B.image f) = (mixedComponents P B).image (Finset.image f) := by
  let e : ↥B ≃ ↥(B.image f) := Equiv.ofBijective
    (fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩)
    ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  let i : ((overlapGraph P).induce (B : Set X)) ≃g
      ((overlapGraph Q).induce (B.image f : Set Y)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change (f x.1 ≠ f y.1 ∧ ¬ Disjoint (Q (f x.1)) (Q (f y.1))) ↔
          (x.1 ≠ y.1 ∧ ¬ Disjoint (P x.1) (P y.1))
        rw [hf.ne_iff, hP] }
  have h (C : ((overlapGraph P).induce (B : Set X)).ConnectedComponent) :
      mixedComponent Q (B.image f) (i.connectedComponentEquiv C) =
        (mixedComponent P B C).image f := by
    ext y
    constructor
    · intro hy₀
      obtain ⟨hy, hyC⟩ := (EnlargedGas.mem_mixedComponent Q _ _ y).mp hy₀
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      have he : f x.1 = y := congrArg Subtype.val hx
      refine Finset.mem_image.mpr ⟨x.1, (EnlargedGas.mem_mixedComponent _ _ _ _).mpr ⟨x.2, ?_⟩, he⟩
      apply i.connectedComponentEquiv.injective
      change i.connectedComponentEquiv (((overlapGraph P).induce (B : Set X)).connectedComponentMk x) = _
      rw [iso_connectedComponentEquiv_mk i x]
      change ((overlapGraph Q).induce (B.image f : Set Y)).connectedComponentMk (e x) = _
      rw [hx]
      exact hyC
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxB, hxC⟩ := (EnlargedGas.mem_mixedComponent _ _ _ _).mp hx
      refine (EnlargedGas.mem_mixedComponent Q _ _ _).mpr ⟨Finset.mem_image_of_mem f hxB, ?_⟩
      exact (iso_connectedComponentEquiv_mk i ⟨x, hxB⟩).symm.trans
        (congrArg i.connectedComponentEquiv hxC)
  ext D
  rw [EnlargedGas.mem_mixedComponents, Finset.mem_image]
  constructor
  · rintro ⟨C', rfl⟩
    obtain ⟨C, rfl⟩ := i.connectedComponentEquiv.surjective C'
    exact ⟨_, (EnlargedGas.mem_mixedComponents _ _ _).mpr ⟨C, rfl⟩, (h C).symm⟩
  · rintro ⟨C₀, hC₀, rfl⟩
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp hC₀
    exact ⟨i.connectedComponentEquiv C, h C⟩

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- The first overlap regrouping commutes with diagonal reanchoring. -/
theorem interfacePerturbedExpandedComponents_diagonalTranslate
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) :
    interfacePerturbedExpandedComponents (B.image (fun z => z.diagonalTranslate K)) =
      (interfacePerturbedExpandedComponents B).image (Finset.image (fun z => z.diagonalTranslate K)) := by
  apply mixedComponents_image_of_disjoint _ (InterfaceProposedGroupHistory.diagonalTranslate_injective K)
  intro z w
  rw [interfacePerturbedExpandedPattern_diagonalTranslate, interfacePerturbedExpandedPattern_diagonalTranslate, Finset.disjoint_map]

/-- The second overlap regrouping commutes with diagonal reanchoring of
the actual witness enlargements. -/
theorem interfacePerturbedRegroupedComponents_diagonalTranslate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) :
    interfacePerturbedRegroupedComponents (B.image (fun z => z.diagonalTranslate K))
        (interfaceWitnessEnlargementAtReference U β) =
      (interfacePerturbedRegroupedComponents B (interfaceWitnessEnlargementAtReference U β)).image
        (Finset.image (Finset.image (fun z => z.diagonalTranslate K))) := by
  let f := fun z : @InterfaceProposedGroupHistory n a b φ hφ => z.diagonalTranslate K
  let E := interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β
  let E' := interfaceWitnessEnlargementAtReference (φ := sosMixedLiftTranslateReference K φ)
    (hφ := sosMixedLiftTranslate_monotone K φ hφ) U β
  let D := interfacePerturbedExpandedComponents B
  have h := interfacePerturbedExpandedComponents_diagonalTranslate B K
  change mixedComponents E' (interfacePerturbedExpandedComponents (B.image f)) =
    (mixedComponents E D).image (Finset.image (Finset.image f))
  refine (congrArg (mixedComponents E') h).trans ?_
  have hinj : Function.Injective (Finset.image f) :=
    Finset.image_injective (InterfaceProposedGroupHistory.diagonalTranslate_injective K)
  have hd (S T : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) :
      Disjoint (E' (S.image f)) (E' (T.image f)) ↔ Disjoint (E S) (E T) := by
    dsimp only [E, E', f]
    rw [interfaceWitnessEnlargementAtReference_diagonalTranslate U β S K,
      interfaceWitnessEnlargementAtReference_diagonalTranslate U β T K, Finset.disjoint_map]
  exact mixedComponents_image_of_disjoint (Finset.image f) hinj D E E' hd

/-- The cutoff is invariant when the atoms and physical window are both
reanchored. -/
theorem interfacePerturbedRegroupedWindowContains_diagonalTranslate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ)
    (W : Finset (InterfaceFaceOf n a b)) :
    interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern
      (interfaceWitnessEnlargementAtReference U β)
      (W.map (interfaceDiagonalFaceEquiv n a b K).toEmbedding)
      (B.image (fun z => z.diagonalTranslate K)) ↔
    interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern
      (interfaceWitnessEnlargementAtReference U β) W B := by
  rw [interfacePerturbedRegroupedWindowContains_iff_forall_enlargements,
    interfacePerturbedRegroupedWindowContains_iff_forall_enlargements]
  let f := fun z : @InterfaceProposedGroupHistory n a b φ hφ => z.diagonalTranslate K
  change (∀ D ∈ interfacePerturbedExpandedComponents (B.image f),
      interfaceWitnessEnlargementAtReference U β D ⊆ W.map (interfaceDiagonalFaceEquiv n a b K).toEmbedding) ↔
    (∀ D ∈ interfacePerturbedExpandedComponents B, interfaceWitnessEnlargementAtReference U β D ⊆ W)
  rw [interfacePerturbedExpandedComponents_diagonalTranslate]
  constructor
  · intro h D hD
    have he := h (D.image f) (Finset.mem_image_of_mem (Finset.image f) hD)
    rwa [interfaceWitnessEnlargementAtReference_diagonalTranslate, Finset.map_subset_map] at he
  · rintro h D hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hD
    rw [interfaceWitnessEnlargementAtReference_diagonalTranslate, Finset.map_subset_map]
    exact h E hE

/-- The actual planar history is retained in its reanchored window exactly
when it was retained in the original window. -/
theorem interfacePlanarWindowClass_diagonalTranslate_of_confined
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (K : ℤ)
    (ch : InterfaceHistoryChart n a b) (W : Finset (InterfaceFaceOf n a b))
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) (hH : H.ConfinedTo ch.W) :
    let d := sosMixedLiftTranslation K
    let J := (planarHistory_reference_diagonal_translate φ hφ K) ▸ H.shift (-d)
    J ∈ InterfacePlanarWindowClass (ch.translate d) (interfaceWitnessEnlargementAtReference U β)
      (W.map (interfaceDiagonalFaceEquiv n a b K).toEmbedding) ↔
    H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference U β) W := by
  intro d J
  obtain ⟨hJ, hc⟩ := interfaceCopyHistory_diagonal_translate φ hφ K ch H hH
  rw [interfacePlanarWindowClass_iff_regrouped_cutoff _ _
    (interfaceWitnessEnlargementAtReference_cover U β) _ _ hJ,
    interfacePlanarWindowClass_iff_regrouped_cutoff _ _
      (interfaceWitnessEnlargementAtReference_cover U β) _ _ hH,
    hc, interfaceHistoryAtoms_diagonalTranslate]
  exact interfacePerturbedRegroupedWindowContains_diagonalTranslate U β _ K W

end
end TiltedIsing.Impl.Interface
