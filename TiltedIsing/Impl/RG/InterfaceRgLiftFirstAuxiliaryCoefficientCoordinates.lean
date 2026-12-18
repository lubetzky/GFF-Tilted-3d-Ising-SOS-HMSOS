-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySummands
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternCoordinates
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryMarkedRates

/-! # The revised contact coefficient in periodic tile coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Reindex the exact contact summands in tile coordinates. Terms with
invalid atoms have zero weight, including after a zero-preserving readout. -/
private theorem contactSummandSum_eq_validTileFamilies
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (read : Finset (auxiliaryLiftFirstNormalizedGasData U s t).Config → ℝ → M)
    (read_zero : ∀ F, read F 0 = 0) (W : Finset Tile)
    (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base (g : Atom) := auxiliaryLiftFirstGasPatternTiles U s t g.val
    let window (g : Atom) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val
    let A := ((auxiliaryReferencePatternTileEquiv U s).symm ⟨W, hW⟩).val
    (∑' B : SummandFiber (fun g : Atom => G.pattern g.val)
        (fun g : Atom => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val) A,
      read (B.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val, G.weight g.val)) =
      ∑' B : {B : SummandFiber base window W // ∀ g ∈ B.val, G.Valid g.val},
        read (B.val.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val.val, G.weight g.val) := by
  intro G Atom base window
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR
  let E := auxiliaryReferencePatternTileEquiv U s
  let A := E.symm ⟨W, hW⟩
  let baseContact (g : Atom) := G.pattern g.val
  let windowContact (g : Atom) := Q g.val
  let code (V : Finset (U.family.Plaquette (some s))) :=
    (V.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
  have hbase (g : Atom) : baseContact g ⊆ Ref := auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g.val
  have hwindow (g : Atom) : windowContact g ⊆ Ref :=
    (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g.val L hL R hR).choose_spec.2.1
  have disjointCode {V V' : Finset (U.family.Plaquette (some s))} (hV : V ⊆ Ref) :
      Disjoint (code V) (code V') ↔ Disjoint V V' := by
    dsimp only [code]
    rw [Finset.disjoint_map, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · exact fun h p hp hp' => h (a := ⟨p, hV hp⟩) (Finset.mem_subtype.mpr hp) (Finset.mem_subtype.mpr hp')
    · exact fun h _ hp hp' => h (Finset.mem_subtype.mp hp) (Finset.mem_subtype.mp hp')
  have hfamily (B : Finset Atom) : IsSummand baseContact windowContact B ↔ IsSummand base window B := by
    have hb : Compatible baseContact B ↔ Compatible base B := by
      unfold Compatible
      constructor
      · intro h a ha b hb hab
        exact (disjointCode (hbase a)).mpr (h ha hb hab)
      · intro h a ha b hb hab
        exact (disjointCode (hbase a)).mp (h ha hb hab)
    have hgraph : overlapGraph windowContact = overlapGraph window := by
      ext a b
      exact and_congr_right fun _ => not_congr (disjointCode (hwindow a)).symm
    unfold IsSummand
    rw [hb, hgraph]
  have hunion (B : Finset Atom) :
      code (Sos.EnlargedGas.mixedFamilyPattern windowContact B) = Sos.EnlargedGas.mixedFamilyPattern window B := by
    ext q
    change q ∈ code (B.biUnion windowContact) ↔ q ∈ B.biUnion window
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨g, hg, hp⟩ := Finset.mem_biUnion.mp (Finset.mem_subtype.mp hp)
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hp)⟩
    · intro hq
      obtain ⟨g, hg, hq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_subtype.mp hp⟩))
  have hA : code A.val = W := by
    exact (auxiliaryReferencePatternTileEquiv_val U s A).symm.trans
      (congrArg Subtype.val (E.apply_symm_apply ⟨W, hW⟩))
  have hpattern (B : Finset Atom) :
      Sos.EnlargedGas.mixedFamilyPattern windowContact B = A.val ↔ Sos.EnlargedGas.mixedFamilyPattern window B = W := by
    rw [← hunion, ← hA]
    constructor
    · exact congrArg code
    · intro h
      have hsub : Sos.EnlargedGas.mixedFamilyPattern windowContact B ⊆ Ref := by
        intro q hq
        obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hq
        exact hwindow g hg
      let V : {V : Finset (U.family.Plaquette (some s)) // V ⊆ Ref} :=
        ⟨Sos.EnlargedGas.mixedFamilyPattern windowContact B, hsub⟩
      have he : (E V).val = (E A).val := (auxiliaryReferencePatternTileEquiv_val U s V).trans
        (h.trans (auxiliaryReferencePatternTileEquiv_val U s A).symm)
      exact congrArg Subtype.val (E.injective (Subtype.ext he))
  let e : SummandFiber baseContact windowContact A.val ≃ SummandFiber base window W :=
    Equiv.subtypeEquiv (Equiv.refl _) fun B => and_congr (hfamily B) (hpattern B)
  change (∑' B : SummandFiber baseContact windowContact A.val, read (B.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val, G.weight g.val)) = _
  rw [← e.symm.tsum_eq (fun B => read (B.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val, G.weight g.val))]
  change (∑' B : SummandFiber base window W, read (B.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val, G.weight g.val)) = _
  symm
  apply tsum_subtype_eq_of_support_subset
    (f := fun B : SummandFiber base window W => read (B.val.map (Function.Embedding.subtype _)) (∏ g ∈ B.val, G.weight g.val))
    (s := {B | ∀ g ∈ B.val, G.Valid g.val})
  intro B hB g hg
  by_contra hv
  exact hB ((congrArg (read _) (Finset.prod_eq_zero hg (dite_eq_right hv))).trans (read_zero _))

/-- The active signed coefficient is a sum over connected families of valid
normalized groups with the prescribed enlarged tile union. The base
disjointness and overlap connectivity use the same tile coordinates on
which the physical-window copy acts (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
private theorem contactCoefficient_eq_validTileFamilies
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (W : Finset Tile)
    (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base (g : Atom) := auxiliaryLiftFirstGasPatternTiles U s t g.val
    let window (g : Atom) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val
    auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨W, hW⟩).val =
      ∑' B : {B : SummandFiber base window W // ∀ g ∈ B.val, G.Valid g.val},
        ∏ g ∈ B.val.val, G.weight g.val := by
  exact contactSummandSum_eq_validTileFamilies U s β L hL R hR t (fun _ => id) (fun _ => rfl) W hW

private theorem summandSubtypeEquiv {A P : Type} [DecidableEq A] [DecidableEq P]
    (base window : A → Finset P) (valid : A → Prop) (W : Finset P) :
    ∃ e : {B : SummandFiber base window W // ∀ a ∈ B.val, valid a} ≃
      SummandFiber (fun a : {a // valid a} => base a.val)
        (fun a : {a // valid a} => window a.val) W,
      ∀ B, (e B).val = B.val.val.subtype valid := by
  let e : {F : Finset A // ∀ a ∈ F, valid a} ≃ Finset {a // valid a} :=
    { toFun := fun F => F.val.subtype valid
      invFun := fun F => ⟨F.map (Function.Embedding.subtype valid), fun a ha =>
        Finset.property_of_mem_map_subtype F ha⟩
      left_inv := fun F => Subtype.ext (Finset.subtype_map_of_mem F.property)
      right_inv := by
        intro F
        ext a
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩ }
  have hprop (B : {F : Finset A // ∀ a ∈ F, valid a}) :
      (IsSummand base window B.val ∧ Sos.EnlargedGas.mixedFamilyPattern window B.val = W) ↔
      (IsSummand (base ∘ Subtype.val) (window ∘ Subtype.val) (e B) ∧
        Sos.EnlargedGas.mixedFamilyPattern (window ∘ Subtype.val) (e B) = W) := by
    let f (a : ↥B.val) : ↥(e B) := ⟨⟨a.val, B.property a.val a.property⟩,
      Finset.mem_subtype.mpr a.property⟩
    let g (a : ↥(e B)) : ↥B.val := ⟨a.val.val, Finset.mem_subtype.mp a.property⟩
    let E : ↥B.val ≃ ↥(e B) :=
      { toFun := f, invFun := g,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have graph : (overlapGraph window).induce (B.val : Set A) ≃g
        (overlapGraph (window ∘ Subtype.val)).induce (e B : Set {a // valid a}) :=
      { toEquiv := E
        map_rel_iff' := by
          intro a b
          change (_ ≠ _ ∧ ¬ Disjoint (window a.val) (window b.val)) ↔
            (a.val ≠ b.val ∧ ¬ Disjoint (window a.val) (window b.val))
          exact and_congr_left (fun _ => not_congr Subtype.ext_iff) }
    have hc : Compatible base B.val ↔ Compatible (base ∘ Subtype.val) (e B) := by
      constructor
      · intro h a ha b hb hn
        exact h (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) (fun he => hn (Subtype.ext he))
      · intro h a ha b hb hn
        exact h (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property
          (fun he => hn (congrArg Subtype.val he))
    have hn : B.val.Nonempty ↔ (e B).Nonempty := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property⟩
      · rintro ⟨a, ha⟩
        exact ⟨(g ⟨a, ha⟩).val, (g ⟨a, ha⟩).property⟩
    have hp : Sos.EnlargedGas.mixedFamilyPattern window B.val =
        Sos.EnlargedGas.mixedFamilyPattern (window ∘ Subtype.val) (e B) := by
      ext p
      simp only [Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
      exact ⟨fun ⟨a, ha, hp⟩ => ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property, hp⟩,
        fun ⟨a, ha, hp⟩ => ⟨(g ⟨a, ha⟩).val, (g ⟨a, ha⟩).property, hp⟩⟩
    unfold IsSummand
    exact and_congr (and_congr hn (and_congr hc graph.connected_iff))
      (congrArg (· = W) hp).to_iff
  let source : {B : SummandFiber base window W // ∀ a ∈ B.val, valid a} ≃
      {B : {F : Finset A // ∀ a ∈ F, valid a} //
        IsSummand base window B.val ∧ Sos.EnlargedGas.mixedFamilyPattern window B.val = W} :=
    { toFun := fun B => ⟨⟨B.val.val, B.property⟩, B.val.property⟩
      invFun := fun B => ⟨⟨B.val.val, B.property⟩, B.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨source.trans (e.subtypeEquiv hprop), fun _ => rfl⟩

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). The
-- reference contains the chosen tile pattern. The left side is the
-- existing contact coefficient of its inverse tile code. The right
-- side sums the valid exact-pattern final overlap groups.
theorem auxiliaryLiftFirstEnlargedContactCoefficient_eq_tileSummandSum
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset Tile) (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨W, hW⟩).val =
      ∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W B := by
  rw [contactCoefficient_eq_validTileFamilies U s β L hL R hR t W hW]
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let A := {g : G.Config // IsGroup G.ov g}
  let base (g : A) := auxiliaryLiftFirstGasPatternTiles U s t g.val
  let window (g : A) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val
  let valid (g : A) := G.Valid g.val
  obtain ⟨e, he⟩ := summandSubtypeEquiv base window valid W
  let weight := auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W
  refine (tsum_congr (fun B => ?_)).trans (e.tsum_eq weight)
  change (∏ g ∈ B.val.val, G.weight g.val) = ∏ g ∈ (e B).val, G.weight g.val.val
  rw [he]
  exact (Finset.prod_subtype_of_mem (fun g : A => G.weight g.val) B.property).symm

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Reading a represented exact contact pattern in its periodic tile
-- coordinates preserves the entire sum of absolute final group weights.
theorem auxiliaryLiftFirstEnlargedAbsoluteEnvelope_eq_tileSummandSum
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset Tile) (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    auxiliaryLiftFirstEnlargedAbsoluteEnvelope U s t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨W, hW⟩).val =
      ∑' B : AuxiliaryLiftFirstTileSummand U s t β L hL R hR W,
        ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W B| := by
  let read (x : ℝ) := ENNReal.ofReal |x|
  have h := contactSummandSum_eq_validTileFamilies U s β L hL R hR t (fun _ => read) (by simp [read]) W hW
  unfold auxiliaryLiftFirstEnlargedAbsoluteEnvelope
  rw [h]
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let A := {g : G.Config // IsGroup G.ov g}
  let base (g : A) := auxiliaryLiftFirstGasPatternTiles U s t g.val
  let window (g : A) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val
  let valid (g : A) := G.Valid g.val
  obtain ⟨e, he⟩ := summandSubtypeEquiv base window valid W
  let weight := auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W
  refine (tsum_congr (fun B => ?_)).trans (e.tsum_eq (fun B => read (weight B)))
  apply congrArg read
  change (∏ g ∈ B.val.val, G.weight g.val) = ∏ g ∈ (e B).val, G.weight g.val.val
  rw [he]
  exact (Finset.prod_subtype_of_mem (fun g : A => G.weight g.val) B.property).symm

/-- The high-cost mass of the actual raw groups in an exact tile summand. -/
def auxiliaryLiftFirstTileSummandHighCostMass (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (W : Finset Tile)
    (B : AuxiliaryLiftFirstTileSummand U s t β L hL R hR W) : ℝ :=
  auxiliaryLiftFirstHighCostMass U s t β
    (B.val.map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)))

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The absolute envelope of a represented contact pattern uses the same
-- thin or fat filter on each exact enlarged tile summand.
theorem auxiliaryLiftFirstEnlargedSplitEnvelope_eq_tileSummandSum
    (thin : Bool) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset Tile) (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    auxiliaryLiftFirstEnlargedSplitEnvelope U s thin t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨W, hW⟩).val =
      ∑' B : AuxiliaryLiftFirstTileSummand U s t β L hL R hR W,
        if decide (β ^ (-(1 / 10 : ℝ)) * (W.card : ℝ) ≤
          auxiliaryLiftFirstTileSummandHighCostMass U s t β L hL R hR W B) = thin then
          ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W B| else 0 := by
  let E := auxiliaryReferencePatternTileEquiv U s
  let A := E.symm ⟨W, hW⟩
  have card : A.val.card = W.card := by
    have h := congrArg (fun q => q.val.card) (E.apply_symm_apply ⟨W, hW⟩)
    change (E A).val.card = W.card at h
    rwa [auxiliaryReferencePatternTileEquiv_val, Finset.card_map, Finset.card_subtype,
      Finset.filter_true_of_mem A.property] at h
  let read (F : Finset (auxiliaryLiftFirstNormalizedGasData U s t).Config) (r : ℝ) : ℝ≥0∞ :=
    if decide (β ^ (-(1 / 10 : ℝ)) * (W.card : ℝ) ≤
      auxiliaryLiftFirstHighCostMass U s t β F) = thin then ENNReal.ofReal |r| else 0
  have h := contactSummandSum_eq_validTileFamilies U s β L hL R hR t read
    (fun _ => by simp [read]) W hW
  unfold auxiliaryLiftFirstEnlargedSplitEnvelope
  change (∑' B, if decide (β ^ (-(1 / 10 : ℝ)) * (A.val.card : ℝ) ≤ _) = thin then _ else 0) = _
  rw [card]
  change (∑' B, read _ _) = _
  rw [h]
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base (g : Atom) := auxiliaryLiftFirstGasPatternTiles U s t g.val
  let window (g : Atom) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val
  let valid (g : Atom) := G.Valid g.val
  obtain ⟨e, he⟩ := summandSubtypeEquiv base window valid W
  let f (B : AuxiliaryLiftFirstTileSummand U s t β L hL R hR W) :=
    read (B.val.map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)))
      (auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W B)
  change _ = ∑' B, f B
  refine (tsum_congr (fun B => ?_)).trans (e.tsum_eq f)
  have hAtoms : (e B).val.map (Function.Embedding.subtype valid) = B.val.val := by
    rw [he]
    exact Finset.subtype_map_of_mem B.property
  change read (B.val.val.map (Function.Embedding.subtype _))
    (∏ g ∈ B.val.val, G.weight g.val) =
      read ((e B).val.map ((Function.Embedding.subtype valid).trans (Function.Embedding.subtype _)))
        (∏ g ∈ (e B).val, G.weight g.val.val)
  rw [← Finset.map_map, hAtoms]
  apply congrArg (read _)
  rw [he]
  exact (Finset.prod_subtype_of_mem (fun g : Atom => G.weight g.val) B.property).symm

end
end TiltedIsing.Impl.RG
