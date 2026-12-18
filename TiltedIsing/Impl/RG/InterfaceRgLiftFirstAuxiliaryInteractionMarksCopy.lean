-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryContactTrace
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryReferenceMarksCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelLift

/-! # Actual interaction mark copies with exact required blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

private theorem blockLabel_disjoint_iff_tiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))
    (x : U.family.Label (some s)) :
    Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x)) ↔
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles B.val)
        (normalizedLabelTiles U s x : Set _) := by
  let S := U.sectorEquiv s
  let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let A := (auxiliaryLiftFirstNormalizedBlockFootprint U s B).subtype (· ∈ Ref)
  let D := interfaceContactClosurePattern U (some s) Ref x
  let e := auxiliaryContactReferenceTile U s
  rw [auxiliaryLiftFirstNormalizedBlockFootprint_tiles U s B]
  change Disjoint _ _ ↔
    Disjoint (↑(A.map e) : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ↑(D.map e)
  rw [Finset.disjoint_coe, Finset.disjoint_map]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun p hB hx =>
      Finset.disjoint_left.mp h (Finset.mem_subtype.mp hB) (Finset.mem_image_of_mem _ hx)
  · intro h
    refine Finset.disjoint_left.mpr fun p hB hx => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.disjoint_left.mp h (Finset.mem_subtype.mpr hB) hq

/-- A supported interaction retains the exact required set and its signed
weight when copied into any containing active reference (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirstGas_supportedInteractionWeight_copy {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let Blocks := {B : AuxiliaryLiftFirstNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let e : AuxiliaryLiftFirstNormalizedBlock N₀ ≃ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        ∃ copy : Blocks ↪ AuxiliaryLiftFirstNormalizedBlock N₀,
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            @auxiliaryLiftFirstBlockExpandedTiles M₀ B.val.val =
              @auxiliaryLiftFirstBlockExpandedTiles N₀ (copy B).val ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ (x : U.family.Label (some s)) (J : AuxiliaryLiftFirstNormalizedMarkDecoration U s (.inr x)),
            Sum.inr ⟨Sum.inr x, J⟩ ∈ g.support →
            let J' := (J.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding)
            let src := U.sectorEquiv.symm M₀
            let he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
            ∃ x₀ : InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root,
              x₀.val = cast (congrArg (fun w => U.family.Label (some w)) he) x ∧
              let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x₀
              quotientHex Λ '' U.projectedCarrier (some s') y.val =
                quotientHex Λ '' U.projectedCarrier (some s) x ∧
              auxiliaryLiftFirstNormalizedInteractionWeight U s' t J' y.val =
                auxiliaryLiftFirstNormalizedInteractionWeight U s t J.val x ∧
              ∃ K : AuxiliaryLiftFirstNormalizedMarkDecoration U s' (.inr y.val),
                K.val = J' ∧ ∀ l,
                  (auxiliaryLiftFirstNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inr y.val, K⟩) l =
                  (auxiliaryLiftFirstNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr x, J⟩) l := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b Blocks e
  obtain ⟨copy, hcopy, hcontact⟩ := auxiliaryLiftFirstGas_historyBlocks_normalizedContact U s h₃M t g
    P hP root hM hWin N hTiles hN height
  let copy' := copy.trans e.toEmbedding
  have tiles (B : Blocks) : @auxiliaryLiftFirstBlockExpandedTiles M₀ B.val.val =
      @auxiliaryLiftFirstBlockExpandedTiles N₀ (copy B).val :=
    liftFirst_blockExpandedTiles_eq_of_rootedCopy M₀.localEmbedding M₀.matching N
      B.val.val (copy B).val (by simp [a, b, diagProj, Prod.sub_def]) (hcopy B).2.1
  refine ⟨copy, fun B => ⟨(hcopy B).1, tiles B, (hcopy B).2.2⟩, ?_⟩
  intro x J hx J' src he
  have hsub : ∀ B ∈ J.val, Sum.inl B ∈ g.support := fun B hB =>
    Finsupp.mem_support_iff.mpr (hg.2.2 ⟨Sum.inr x, J⟩ (Finsupp.mem_support_iff.mp hx) B hB)
  have hxP := auxiliaryLiftFirstGas_supportedLabelOverPattern U s t g ⟨Sum.inr x, J⟩ hx P hP root hWin
  let F (w : U.family.Sector) := U.family.Label (some w)
  let x' : F src := cast (congrArg F he) x
  have cast_projection (w : U.family.Sector) (h : s = w) :
      U.projectedCarrier (some w) (cast (congrArg F h) x) =
        U.projectedCarrier (some s) x := by
    subst w
    rfl
  let x₀ : InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root :=
    ⟨x', by change ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some src) x') ⊆ _
            rw [cast_projection src he]
            exact hxP⟩
  let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x₀
  let K := J.val.subtype (fun B => Sum.inl B ∈ g.support)
  have source_weight (w : U.family.Sector) (hw : s = w) (hS : M₀ = U.sectorEquiv w) :
      let rebased := (Function.Embedding.subtype _).trans
        (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock hS)).toEmbedding
      auxiliaryLiftFirstNormalizedInteractionWeight U w t (K.map rebased) (cast (congrArg F hw) x) =
        auxiliaryLiftFirstNormalizedInteractionWeight U s t J.val x := by
    subst w
    dsimp only
    have he : (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock hS)).toEmbedding =
        Function.Embedding.refl (AuxiliaryLiftFirstNormalizedBlock M₀) := rfl
    rw [he, Function.Embedding.trans_refl]
    rw [Finset.subtype_map_of_mem hsub]
    rfl
  have h := (hcontact x₀).2 K
  have hEq : auxiliaryLiftFirstNormalizedInteractionWeight U s' t J' y.val =
      auxiliaryLiftFirstNormalizedInteractionWeight U s t J.val x :=
    h.trans (source_weight src he (U.sectorEquiv.apply_symm_apply M₀).symm)
  have hcarrier := auxiliaryLabelLift_quotientCarrier_eq U M₀.localEmbedding
    M₀.matching N P hP hM hN root height x₀
  change quotientHex Λ '' U.projectedCarrier (some s') y.val =
    quotientHex Λ '' U.projectedCarrier (some src) x' at hcarrier
  rw [cast_projection src he] at hcarrier
  have hfactor (l : ℕ) : auxiliaryLiftFirstNormalizedInteractionWeight U s' t J' y.val ^ l / (l.factorial : ℝ) =
      (auxiliaryLiftFirstNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr x, J⟩) l := by
    rw [hEq]
    rfl
  refine ⟨x₀, rfl, hcarrier, hEq, ?_⟩
  obtain ⟨W, hW, hWM, hWN⟩ :=
    liftFirst_partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
  have hclosure := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
    P hP hM hN root height W hWM hWN x₀ hW
  have hsrcClosure (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
      cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
        (normalizedLabelTiles U w (cast (congrArg F hw) x)) = normalizedLabelTiles U s x := by
    subst w
    rfl
  have hsrc : auxiliaryLabelClosureTiles U M₀.localEmbedding M₀.matching x₀.val =
      normalizedLabelTiles U s x := hsrcClosure src he (Equiv.apply_symm_apply U.sectorEquiv M₀)
  rw [hsrc] at hclosure
  have hdstDisj (Q : InterfaceMatchingSector) (hQ : N₀ = Q)
      (B : AuxiliaryLiftFirstNormalizedBlock N₀) (V : Finset (PeriodicTile Q.n Q.Θ₁ Q.Θ₂)) :
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock hQ) B).val)
        (V : Set _) ↔
      Disjoint (auxiliaryLiftFirstBlockExpandedTiles B.val)
        ((cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
          hQ.symm) V : Finset _) : Set _) := by
    subst Q
    rfl
  have hdstClosure :
      cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
        (U.sectorEquiv.apply_symm_apply N₀)) (normalizedLabelTiles U s' y.val) =
      auxiliaryLabelClosureTiles U M₀.localEmbedding N y.val := rfl
  have hj : J'.Nonempty := by
    obtain ⟨B, hB⟩ := J.property.1
    exact ⟨copy' ⟨B, hsub B hB⟩, Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hB)⟩
  have hattach (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s')) (hB : B ∈ J') :
      ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s' B)
        (auxiliaryNormalizedMarkFootprint U s' (.inr y.val)) := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    have hs := J.property.2 C.val (Finset.mem_subtype.mp hC)
    rw [blockLabel_disjoint_iff_tiles] at hs ⊢
    change ¬ Disjoint (auxiliaryLiftFirstBlockExpandedTiles (e (copy C)).val)
      (normalizedLabelTiles U s' y.val : Set _)
    rw [hdstDisj (U.sectorEquiv s') (U.sectorEquiv.apply_symm_apply N₀).symm (copy C)
      (normalizedLabelTiles U s' y.val)]
    rw [hdstClosure, hclosure]
    exact fun hd => hs ((tiles C).symm ▸ hd)
  let K : AuxiliaryLiftFirstNormalizedMarkDecoration U s' (.inr y.val) := ⟨J', hj, hattach⟩
  exact ⟨K, rfl, hfactor⟩

/-- The interaction objects of a valid normalized term embed injectively
on the same copied blocks. Their exact required sets, quotient footprints
and factorial-weighted activities are preserved (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstGas_supportedInteractionMarks_copy_with_labelTrace {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let e : AuxiliaryLiftFirstNormalizedBlock N₀ ≃ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        let Blocks := {B : AuxiliaryLiftFirstNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let Marks (w : U.family.Sector) :=
          Σ x : U.family.Label (some w), AuxiliaryLiftFirstNormalizedMarkDecoration U w (.inr x)
        let Src := {m : Marks s // Sum.inr ⟨Sum.inr m.1, m.2⟩ ∈ g.support}
        ∃ (copy : Blocks ↪ AuxiliaryLiftFirstNormalizedBlock N₀) (marks : Src ↪ Marks s'),
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            @auxiliaryLiftFirstBlockExpandedTiles M₀ B.val.val =
              @auxiliaryLiftFirstBlockExpandedTiles N₀ (copy B).val ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ m,
            (marks m).2.val =
              (m.val.2.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding) ∧
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (marks m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (marks m).1 = U.family.mass (some s) m.val.1 ∧
            (∀ l : ℕ,
              (auxiliaryLiftFirstNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inr (marks m).1, (marks m).2⟩) l =
                (auxiliaryLiftFirstNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr m.val.1, m.val.2⟩) l) ∧
            ∃ x : InterfaceLabelsOverPattern U.family (U.sectorEquiv.symm M₀)
                (U.projectedCarrier (some (U.sectorEquiv.symm M₀))) P root,
              x.val = cast (congrArg (fun w => U.family.Label (some w))
                (U.sectorEquiv.symm_apply_apply s).symm) m.val.1 ∧
              (marks m).1 = (U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
                M₀.matching N P hP hM hN root height x).val := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b e Blocks Marks Src
  obtain ⟨copy, hcopy, hmarks⟩ := auxiliaryLiftFirstGas_supportedInteractionWeight_copy U s h₃M t g hg
    P hP root hM hWin N hTiles hN height
  let src := U.sectorEquiv.symm M₀
  let he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
  let L (w : U.family.Sector) := U.family.Label (some w)
  let lift := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height
  let x (m : Src) := (hmarks m.val.1 m.val.2 m.property).choose
  have hx (m : Src) : (x m).val = cast (congrArg L he) m.val.1 :=
    (hmarks m.val.1 m.val.2 m.property).choose_spec.1
  let decoration (m : Src) := (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose
  have hd (m : Src) : (decoration m).val =
      (m.val.2.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding) :=
    (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose_spec.1
  let f (m : Src) : Marks s' := ⟨(lift (x m)).val, decoration m⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hlabel : a.val.1 = b.val.1 := by
      have h : lift (x a) = lift (x b) := Subtype.ext (congrArg Sigma.fst hab)
      have hxEq := congrArg Subtype.val (lift.injective h)
      change (x a).val = (x b).val at hxEq
      rw [hx a, hx b] at hxEq
      exact (Equiv.cast (congrArg L he)).injective hxEq
    have hdec : a.val.2.val = b.val.2.val := by
      have hdEq := congrArg (fun m : Marks s' => m.2.val) hab
      change (decoration a).val = (decoration b).val at hdEq
      rw [hd a, hd b] at hdEq
      have hJ := congrArg (Finset.map (Function.Embedding.subtype _))
        (Finset.map_injective _ hdEq)
      have hs (m : Src) : ∀ B ∈ m.val.2.val, Sum.inl B ∈ g.support := fun B hB =>
        Finsupp.mem_support_iff.mpr (hg.2.2 ⟨Sum.inr m.val.1, m.val.2⟩
          (Finsupp.mem_support_iff.mp m.property) B hB)
      rwa [Finset.subtype_map_of_mem (hs a), Finset.subtype_map_of_mem (hs b)] at hJ
    have sameMark (m m' : Marks s) (h₁ : m.1 = m'.1) (h₂ : m.2.val = m'.2.val) : m = m' := by
      rcases m with ⟨u, j⟩
      rcases m' with ⟨v, k⟩
      change u = v at h₁
      subst v
      exact congrArg (Sigma.mk u) (Subtype.ext h₂)
    exact Subtype.ext (sameMark a.val b.val hlabel hdec)
  refine ⟨copy, ⟨f, hinj⟩, hcopy, fun m => ⟨hd m, ?_, ?_, ?_, ⟨x m, hx m, rfl⟩⟩⟩
  · obtain ⟨W, hW, hWM, hWN⟩ :=
      liftFirst_partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
    have ht := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
      P hP hM hN root height W hWM hWN (x m) hW
    refine ht.trans ?_
    have hr (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
        cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
          (normalizedLabelTiles U w (cast (congrArg L hw) m.val.1)) =
          normalizedLabelTiles U s m.val.1 := by
      subst w
      rfl
    change cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
      (U.sectorEquiv.apply_symm_apply M₀)) (normalizedLabelTiles U src (x m).val) = _
    rw [hx m]
    exact hr src he (U.sectorEquiv.apply_symm_apply M₀)
  · have h := U.labelLift_mass M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root
      height (x m)
    change U.family.mass (some s') (lift (x m)).val = U.family.mass (some s) m.val.1
    have hrebase (w : U.family.Sector) (hw : s = w) :
        U.family.mass (some w) (cast (congrArg L hw) m.val.1) = U.family.mass (some s) m.val.1 := by
      subst w
      rfl
    exact h.symm.trans ((congrArg (U.family.mass (some src)) (hx m)).trans (hrebase src he))
  · exact (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose_spec.2

end TiltedIsing.Impl.RG
