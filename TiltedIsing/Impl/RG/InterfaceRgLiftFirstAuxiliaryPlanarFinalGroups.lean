-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRawEnlargement
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasDecoration
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTorusPolynomial
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity

/-! # One final overlap group on the embedded planar pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

private theorem disjoint_image_window {A B : Type} [DecidableEq B] (f : A → B)
    (T X Y : Finset A) (hinj : Set.InjOn f (T : Set A)) (hX : X ⊆ T) (hY : Y ⊆ T) :
    Disjoint (X.image f) (Y.image f) ↔ Disjoint X Y := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  constructor
  · intro h x hx hy
    exact h ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact h hx (hinj (hY hy) (hX hx) he ▸ hy)

theorem auxiliaryLiftFirst_summandFiber_equiv_on_window {A B X Y : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (E : A ≃ B) (f : X → Y) (T : Finset X) (hi : Set.InjOn f (T : Set X))
    (base win : A → Finset X) (base' win' : B → Finset Y)
    (hb : ∀ a, base a ⊆ T) (hw : ∀ a, win a ⊆ T)
    (hb' : ∀ a, base' (E a) = (base a).image f)
    (hw' : ∀ a, win' (E a) = (win a).image f) :
    ∃ e : SummandFiber base win T ≃ SummandFiber base' win' (T.image f),
      ∀ a, (e a).val = a.val.map E.toEmbedding := by
  let map := E.finsetCongr
  have compat (F : Finset A) : Compatible base' (map F) ↔ Compatible base F := by
    constructor
    · intro h a ha b hbF hne
      have he : E a ∈ map F := Finset.mem_map_of_mem _ ha
      have hf : E b ∈ map F := Finset.mem_map_of_mem _ hbF
      have H := h he hf (fun eq => hne (E.injective eq))
      change Disjoint (base' (E a)) (base' (E b)) at H
      rw [hb', hb'] at H
      exact (disjoint_image_window f T (base a) (base b) hi (hb a) (hb b)).mp H
    · intro h a ha b hbF hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hbF
      change Disjoint (base' (E x)) (base' (E y))
      rw [hb', hb']
      exact (disjoint_image_window f T (base x) (base y) hi (hb x) (hb y)).mpr
        (h hx hy (fun eq => hne (congrArg E eq)))
  have conn (F : Finset A) :
      ((overlapGraph win').induce (map F : Set B)).Connected ↔
        ((overlapGraph win).induce (F : Set A)).Connected := by
    let ins (a : ↥(F : Set A)) : ↥(map F : Set B) :=
      ⟨E a.val, Finset.mem_map_of_mem _ a.property⟩
    have surj : Function.Surjective ins := by
      rintro ⟨b, hbF⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hbF
      exact ⟨⟨a, ha⟩, rfl⟩
    let iso : (overlapGraph win).induce (F : Set A) ≃g
        (overlapGraph win').induce (map F : Set B) :=
      { toEquiv := Equiv.ofBijective ins
          ⟨fun a b h => Subtype.ext (E.injective (congrArg Subtype.val h)), surj⟩
        map_rel_iff' := by
          intro a b
          change (E a.val ≠ E b.val ∧ ¬ Disjoint (win' (E a.val)) (win' (E b.val))) ↔
            (a.val ≠ b.val ∧ ¬ Disjoint (win a.val) (win b.val))
          rw [hw', hw']
          exact and_congr (not_congr E.injective.eq_iff)
            (not_congr (disjoint_image_window f T _ _ hi (hw a.val) (hw b.val))) }
    exact iso.connected_iff.symm
  have pattern (F : Finset A) : Sos.EnlargedGas.mixedFamilyPattern win' (map F) = (Sos.EnlargedGas.mixedFamilyPattern win F).image f := by
    ext y
    simp only [Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b, hbF, hy⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hbF
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hw' a ▸ hy)
      exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
    · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
      exact ⟨E a, Finset.mem_map_of_mem _ ha, (hw' a).symm ▸ Finset.mem_image_of_mem _ hx⟩
  have sub (F : Finset A) : Sos.EnlargedGas.mixedFamilyPattern win F ⊆ T := by
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    exact hw a ha
  have exactPattern (F : Finset A) :
      Sos.EnlargedGas.mixedFamilyPattern win' (map F) = T.image f ↔ Sos.EnlargedGas.mixedFamilyPattern win F = T := by
    rw [pattern]
    refine ⟨fun eq => (Finset.image_injOn_powerset_of_injOn hi)
      (Finset.mem_powerset.mpr (sub F)) (Finset.mem_powerset.mpr Finset.Subset.rfl) eq,
      congrArg (Finset.image f)⟩
  have test (F : Finset A) :
      (IsSummand base win F ∧ Sos.EnlargedGas.mixedFamilyPattern win F = T) ↔
        (IsSummand base' win' (map F) ∧ Sos.EnlargedGas.mixedFamilyPattern win' (map F) = T.image f) := by
    refine and_congr ?_ (exactPattern F).symm
    unfold IsSummand
    have hn : F.Nonempty ↔ (map F).Nonempty := Finset.map_nonempty.symm
    exact and_congr hn (and_congr (compat F).symm (conn F).symm)
  exact ⟨map.subtypeEquiv test, fun _ => rfl⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀
local notation "S" => U.sectorEquiv s₀
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s₀
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "π" => projectPeriodicTile n a b
local notation "tiles" => auxiliaryLiftFirstTorusWindowFaceTiles U hn M

/-- A planar raw group whose whole intrinsic enlargement fits in the window. -/
abbrev AuxiliaryLiftFirstPlanarEnlargedAtom (t β : ℝ) (L : ℕ) (R : ℝ) :=
  {w : {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g} //
    auxiliaryLiftFirstPlanarEnlargement U φ T t β L R w.val ⊆ (T : Set _)}

/-- The exact enlarged planar tiles of a supported raw group. -/
def auxiliaryLiftFirstPlanarEnlargedAtomTiles (t β : ℝ) (L : ℕ) (R : ℝ)
    (w : AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R) : Finset (HexVertex × HexVertex) :=
  T.filter (· ∈ auxiliaryLiftFirstPlanarEnlargement U φ T t β L R w.val.val)

/-- The torus raw groups on the same window, in the common tile coordinates. -/
abbrev AuxiliaryLiftFirstTorusEnlargedWindowAtom (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :=
  let h := U.sectorEquiv.apply_symm_apply S₀
  let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
    TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
  {w : {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g ∧
      (periodicPatternSupport (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S)
        (InterfaceMatchingSector.Θ₂ S) (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support} //
    tiles (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR w.val) ⊆ T.image π}

/-- One final overlap group with exact enlarged planar pattern. -/
abbrev AuxiliaryLiftFirstPlanarSummand (t β : ℝ) (L : ℕ) (R : ℝ) :=
  SummandFiber (fun w : AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R => (H t).pattern w.val.val)
    (auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R) T

/-- One final overlap group on the same restricted torus window. -/
abbrev AuxiliaryLiftFirstTorusWindowSummand (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :=
  SummandFiber
    (fun w : AuxiliaryLiftFirstTorusEnlargedWindowAtom U hn M P T t β L hL R hR => tiles ((G t).pattern w.val.val))
    (fun w => tiles (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR w.val.val)) (T.image π)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- A term is one final overlap-connected group with exactly the enlarged
-- planar pattern. Projection to the matching gives one torus group with
-- the exact projected pattern. Each term retains its full signed weight.
theorem auxiliaryLiftFirst_planarFinalGroups_equiv_withRawData
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    ∃ e : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstTorusWindowSummand U hn M P T t β L hL R hR,
      ∀ w,
        (∏ g ∈ (e w).val, (G t).weight g.val.val) =
          (∏ g ∈ w.val, (H t).weight g.val.val) ∧
        ∀ f : ℕ → ℝ → ℝ,
          (∑ g ∈ (e w).val, f ((G t).pattern g.val.val).card
            (auxiliaryLiftFirstGasCost U s₀ g.val.val)) =
          ∑ g ∈ w.val, f ((H t).pattern g.val.val).card
            (auxiliaryLiftFirstPlanarGasCost U φ T g.val.val) := by
  have he := auxiliaryLiftFirst_planarAmbientRawGroups_enlargementTest U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t
  let f := he.choose
  have read := he.choose_spec
  let A := AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R
  let B := AuxiliaryLiftFirstTorusEnlargedWindowAtom U hn M P T t β L hL R hR
  let E : A ≃ B := f.subtypeEquiv fun w => ((read w).2.2.2 β L hL R hR).1
  let base (w : A) := (H t).pattern w.val.val
  let base' (g : B) := tiles ((G t).pattern g.val.val)
  let win := auxiliaryLiftFirstPlanarEnlargedAtomTiles U φ T t β L R
  let win' (g : B) := tiles (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR g.val.val)
  have hb (w : A) : base w ⊆ T := by
    intro u hu
    change u ∈ (H t).pattern w.val.val at hu
    simp only [GasData.pattern, Finset.mem_biUnion] at hu
    obtain ⟨x, _, hx⟩ := hu
    cases x with
    | inl x => exact (Finset.filter_subset _ _) hx
    | inr x => exact (Finset.filter_subset _ _) hx
  have hw (w : A) : win w ⊆ T := Finset.filter_subset _ _
  have hb' (w : A) : base' (E w) = (base w).image π := ((read w.val).2.1).symm
  have hw' (w : A) : win' (E w) = (win w).image π := by
    apply Finset.coe_injective
    have window : (win w : Set (HexVertex × HexVertex)) =
        auxiliaryLiftFirstPlanarEnlargement U φ T t β L R w.val.val := by
      ext x
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨w.property h, h⟩⟩
    rw [Finset.coe_image, window]
    exact (((read w.val).2.2.2 β L hL R hR).2 w.property).symm
  obtain ⟨e, h⟩ := auxiliaryLiftFirst_summandFiber_equiv_on_window E π T hinj base win base' win' hb hw hb' hw'
  refine ⟨e, fun w => ?_⟩
  rw [h w, Finset.prod_map]
  refine ⟨Finset.prod_congr rfl (fun g _ => (read g.val).1), fun obs => ?_⟩
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro g _
  have hc : ((G t).pattern (E g).val.val).card = (base g).card := by
    calc
      _ = (base' (E g)).card := by
        change _ = (cast (congrArg (fun D : InterfaceMatchingSector =>
          Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) (U.sectorEquiv.apply_symm_apply S₀))
          (auxiliaryLiftFirstGasPatternTiles U s₀ t (E g).val.val)).card
        have cast_card (A B : InterfaceMatchingSector) (h : A = B)
            (Y : Finset (PeriodicTile A.n A.Θ₁ A.Θ₂)) :
            (cast (congrArg (fun D : InterfaceMatchingSector =>
              Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h) Y).card = Y.card := by
          subst B
          rfl
        exact ((cast_card S S₀ (U.sectorEquiv.apply_symm_apply S₀)
          (auxiliaryLiftFirstGasPatternTiles U s₀ t (E g).val.val)).trans
          (auxiliaryLiftFirstGasPatternTiles_card U s₀ t (E g).val.val)).symm
      _ = _ := by rw [hb', Finset.card_image_of_injOn (hinj.mono (hb g))]
  exact congrArg₂ obs hc (read g.val).2.2.1.symm

/-- The signed weights in the raw-data-preserving final group correspondence. -/
theorem auxiliaryLiftFirst_planarFinalGroups_equiv
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    ∃ e : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstTorusWindowSummand U hn M P T t β L hL R hR,
      ∀ w, (∏ g ∈ (e w).val, (G t).weight g.val.val) =
        ∏ g ∈ w.val, (H t).weight g.val.val := by
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarFinalGroups_equiv_withRawData U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  exact ⟨e, fun w => (he w).1⟩

private theorem enlargedFiber_restrict {A X : Type} [DecidableEq X] (base win : A → Finset X)
    (Q : Finset X) :
    let Atom := {g : A // win g ⊆ Q}
    let incl : Atom ↪ A := Function.Embedding.subtype _
    ∃ E : SummandFiber (fun g : Atom => base g.val) (fun g => win g.val) Q ≃ SummandFiber base win Q,
      ∀ w, (E w).val = w.val.map incl := by
  intro Atom incl
  let b (a : Atom) := base a.val
  let w (a : Atom) := win a.val
  have equiv (F : Finset Atom) :
      IsSummand b w F ↔ IsSummand base win (F.map incl) := by
    let i (a : ↥(F : Set Atom)) : ↥(F.map incl : Set A) :=
      ⟨a.val.val, Finset.mem_map_of_mem _ a.property⟩
    have surj : Function.Surjective i := by
      rintro ⟨a, ha⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨⟨x, hx⟩, rfl⟩
    let iso : ((overlapGraph w).induce (F : Set Atom)) ≃g
        ((overlapGraph win).induce (F.map incl : Set A)) :=
      { toEquiv := Equiv.ofBijective i
          ⟨fun a z he =>
            Subtype.ext (incl.injective (congrArg (fun q : ↥(F.map incl : Set A) => q.val) he)), surj⟩
        map_rel_iff' := by
          intro a z
          change (incl a.val ≠ incl z.val ∧ ¬ Disjoint (w a.val) (w z.val)) ↔
            (a.val ≠ z.val ∧ ¬ Disjoint (w a.val) (w z.val))
          exact and_congr (not_congr incl.injective.eq_iff) Iff.rfl }
    refine and_congr Finset.map_nonempty.symm (and_congr ?_ iso.connected_iff)
    constructor
    · intro h a ha d hd hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd
      exact h hx hy (fun e => hne (congrArg incl e))
    · intro h a ha d hd hne
      exact h (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hd)
        (fun e => hne (incl.injective e))
  have pattern (F : Finset Atom) :
      Sos.EnlargedGas.mixedFamilyPattern win (F.map incl) = Sos.EnlargedGas.mixedFamilyPattern w F := by
    ext x
    simp only [Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, h⟩,
      by rintro ⟨a, ha, h⟩; exact ⟨incl a, ⟨a, ha, rfl⟩, h⟩⟩
  let f (F : SummandFiber b w Q) : SummandFiber base win Q :=
    ⟨F.val.map incl, (equiv F.val).mp F.property.1, (pattern F.val).trans F.property.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun F F' he =>
      Subtype.ext ((Finset.mapEmbedding incl).injective (congrArg Subtype.val he)), ?_⟩
    intro F'
    have inside (a : A) (ha : a ∈ F'.val) : win a ⊆ Q := by
      intro u hu
      exact F'.property.2 ▸ Finset.mem_biUnion.mpr ⟨a, ha, hu⟩
    let F := F'.val.subtype (fun a => win a ⊆ Q)
    have hF : F.map incl = F'.val := by
      ext a
      simp only [Finset.mem_map]
      exact ⟨by
        rintro ⟨b, hb, rfl⟩
        exact Finset.mem_subtype.mp hb,
        fun ha => ⟨⟨a, inside a ha⟩, Finset.mem_subtype.mpr ha, rfl⟩⟩
    have hs : IsSummand b w F := (equiv F).mpr (hF.symm ▸ F'.property.1)
    have hwin : Sos.EnlargedGas.mixedFamilyPattern w F = Q :=
      (pattern F).symm.trans (hF.symm ▸ F'.property.2)
    exact ⟨⟨F, hs, hwin⟩, Subtype.ext hF⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

private abbrev SectorTile (A : InterfaceMatchingSector) := PeriodicTile A.n A.Θ₁ A.Θ₂

private theorem rebase_torusTileFinset {A B : InterfaceMatchingSector} (h : A = B)
    (X : Finset (SectorTile A)) :
    cast (congrArg (fun D => Finset (SectorTile D)) h) X =
      X.image (cast (congrArg SectorTile h)) := by
  subst B
  exact Finset.image_id.symm

private theorem rebase_torusTileSubset {A B : InterfaceMatchingSector} (h : A = B)
    (X : Finset (SectorTile A)) (Y : Finset (SectorTile B)) :
    (cast (congrArg (fun D => Finset (SectorTile D)) h) X ⊆ Y) ↔
      X ⊆ cast (congrArg (fun D => Finset (SectorTile D)) h.symm) Y := by
  subst B
  rfl

private theorem rebase_matchingTiles {A B : InterfaceMatchingSector} (h : A = B)
    (Y : Finset (SectorTile B)) (hY : Y ⊆ canonicalMatchingTiles B.matching) :
    cast (congrArg (fun D => Finset (SectorTile D)) h.symm) Y ⊆ canonicalMatchingTiles A.matching := by
  subst B
  exact hY

private theorem rebase_patternSupport {A B : InterfaceMatchingSector} (h : A = B)
    (P : TorusPartialMatching (diagonalLattice B.n B.Θ₁ B.Θ₂))
    (Y : Finset (SectorTile B)) (hY : P.support = periodicPatternSupport B.n B.Θ₁ B.Θ₂ Y) :
    let P' := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
    let Y' := cast (congrArg (fun D => Finset (SectorTile D)) h.symm) Y
    P'.support = periodicPatternSupport A.n A.Θ₁ A.Θ₂ Y' := by
  subst B
  exact hY

private theorem castSummand_val {A X : Type} [DecidableEq X]
    (base win : A → Finset X) {Q R : Finset X} (h : Q = R)
    (w : SummandFiber base win Q) :
    (Equiv.cast (congrArg (SummandFiber base win) h) w).val = w.val := by
  subst R
  rfl

private abbrev NativeAtom (t : ℝ) :=
  {g : {c : (G t).Config // IsGroup (G t).ov c} // (G t).Valid g.val}

private theorem windowAtom_equiv_native (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let h := U.sectorEquiv.apply_symm_apply S₀
    let Q := cast (congrArg (fun D => Finset (SectorTile D)) h.symm) (T.image π)
    let w (g : NativeAtom U hn M t) := auxiliaryLiftFirstEnlargedTiles U s₀ t β L hL R hR g.val.val
    let A := {g : NativeAtom U hn M t // w g ⊆ Q}
    let B := AuxiliaryLiftFirstTorusEnlargedWindowAtom U hn M P T t β L hL R hR
    ∃ e : A ≃ B, ∀ g, (e g).val.val = g.val.val.val := by
  intro h Q w A B
  let P' : TorusPartialMatching (diagonalLattice (InterfaceMatchingSector.n S)
      (InterfaceMatchingSector.Θ₁ S) (InterfaceMatchingSector.Θ₂ S)) :=
    cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
  have hS : P'.support = periodicPatternSupport _ _ _ Q :=
    rebase_patternSupport h P (T.image π) hQ
  have hb (g : A) :=
    (auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s₀ t β L hL R hR g.val.val.val).trans g.property
  let e : A ≃ B :=
    { toFun := fun g => ⟨⟨g.val.val.val, g.val.property, g.val.val.property, by
          change _ ⊆ (P'.support : Set _)
          rw [hS]
          exact TiltedIsing.Impl.Lozenge.periodicPatternSupport_mono _ _ _ (hb g)⟩,
        (rebase_torusTileSubset h (w g.val) (T.image π)).mpr g.property⟩
      invFun := fun g => ⟨⟨⟨g.val.val, g.val.property.2.1⟩, g.val.property.1⟩,
        (rebase_torusTileSubset h (auxiliaryLiftFirstEnlargedTiles U s₀ t β L hL R hR g.val.val)
          (T.image π)).mp g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e, fun _ => rfl⟩

private theorem nativeSummand_reindex {A B X Y C : Type}
    [DecidableEq X] [DecidableEq Y]
    (base win : A → Finset X) (base' win' : B → Finset Y)
    (Q : Finset X) (R : Finset Y) (f : X → Y)
    (hf : Set.InjOn f (Q : Set X)) (hQ : Q.image f = R)
    (E : {g : A // win g ⊆ Q} ≃ B)
    (hb : ∀ g : {g : A // win g ⊆ Q}, base g.val ⊆ Q)
    (hb' : ∀ g, base' (E g) = (base g.val).image f)
    (hw' : ∀ g, win' (E g) = (win g.val).image f)
    (weight : A → ℝ) (weight' : B → ℝ)
    (hweight : ∀ g, weight' (E g) = weight g.val)
    (data : A → C) (data' : B → C) (hdata : ∀ g, data' (E g) = data g.val) :
    ∃ e : SummandFiber base win Q ≃ SummandFiber base' win' R,
      ∀ g,
        (∏ a ∈ (e g).val, weight' a) = (∏ a ∈ g.val, weight a) ∧
        ∀ f : C → ℝ, (∑ a ∈ (e g).val, f (data' a)) = ∑ a ∈ g.val, f (data a) := by
  obtain ⟨i, hi⟩ := enlargedFiber_restrict base win Q
  obtain ⟨j, hj⟩ := auxiliaryLiftFirst_summandFiber_equiv_on_window E f Q hf
    (fun g => base g.val) (fun g => win g.val) base' win' hb Subtype.property hb' hw'
  let J := j.trans (Equiv.cast (congrArg (SummandFiber base' win') hQ))
  have hJ (z : SummandFiber (fun g : {g : A // win g ⊆ Q} => base g.val) (fun g => win g.val) Q) :
      (J z).val = z.val.map E.toEmbedding := (castSummand_val base' win' hQ (j z)).trans (hj z)
  refine ⟨i.symm.trans J, fun F => ?_⟩
  let z := i.symm F
  have hz : i z = F := i.apply_symm_apply _
  refine ⟨?_, fun f => ?_⟩
  · change (∏ g ∈ (J z).val, weight' g) = ∏ g ∈ F.val, weight g
    refine Eq.trans ?_ (congrArg (fun d => ∏ g ∈ d.val, weight g) hz)
    rw [hJ z, hi z, Finset.prod_map, Finset.prod_map]
    exact Finset.prod_congr rfl (fun g _ => hweight g)
  · change (∑ g ∈ (J z).val, f (data' g)) = ∑ g ∈ F.val, f (data g)
    refine Eq.trans ?_ (congrArg (fun d => ∑ g ∈ d.val, f (data g)) hz)
    rw [hJ z, hi z, Finset.sum_map, Finset.sum_map]
    exact Finset.sum_congr rfl (fun g _ => congrArg f (hdata g))

/-- A window equivalence carrying the exact base, enlargement and signed weight of each
atom reindexes the final summands with those exact window tiles. -/
theorem auxiliaryLiftFirst_rebaseSummandFiber_of_window {A B X Y : Type}
    [DecidableEq X] [DecidableEq Y]
    (base win : A → Finset X) (base' win' : B → Finset Y)
    (Q : Finset X) (R : Finset Y) (f : X → Y)
    (hf : Set.InjOn f (Q : Set X)) (hQ : Q.image f = R)
    (E : {g : A // win g ⊆ Q} ≃ B)
    (hb : ∀ g : {g : A // win g ⊆ Q}, base g.val ⊆ Q)
    (hb' : ∀ g, base' (E g) = (base g.val).image f)
    (hw' : ∀ g, win' (E g) = (win g.val).image f)
    (weight : A → ℝ) (weight' : B → ℝ)
    (hweight : ∀ g, weight' (E g) = weight g.val) :
    ∃ e : SummandFiber base win Q ≃ SummandFiber base' win' R,
      ∀ g, (∏ a ∈ (e g).val, weight' a) = ∏ a ∈ g.val, weight a := by
  obtain ⟨e, he⟩ := nativeSummand_reindex base win base' win' Q R f hf hQ E hb hb' hw'
    weight weight' hweight (fun _ => ()) (fun _ => ()) (fun _ => rfl)
  exact ⟨e, fun g => (he g).1⟩

private theorem tileWindow_equiv_native (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let h := U.sectorEquiv.apply_symm_apply S₀
    let Q := cast (congrArg (fun D => Finset (SectorTile D)) h.symm) (T.image π)
    ∃ e : AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q ≃
        AuxiliaryLiftFirstTorusWindowSummand U hn M P T t β L hL R hR,
      ∀ w,
        (∏ g ∈ (e w).val, (G t).weight g.val.val) =
          auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q w ∧
        ∀ f : (G t).Config → ℝ,
          (∑ g ∈ (e w).val, f g.val.val) = ∑ g ∈ w.val, f g.val.val := by
  intro h Q
  let hcode := cast (congrArg SectorTile h)
  let b (g : NativeAtom U hn M t) := auxiliaryLiftFirstGasPatternTiles U s₀ t g.val.val
  let w (g : NativeAtom U hn M t) := auxiliaryLiftFirstEnlargedTiles U s₀ t β L hL R hR g.val.val
  let A := {g : NativeAtom U hn M t // w g ⊆ Q}
  let B := AuxiliaryLiftFirstTorusEnlargedWindowAtom U hn M P T t β L hL R hR
  let b' (g : B) := tiles ((G t).pattern g.val.val)
  let w' (g : B) := tiles (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR g.val.val)
  have hb (g : A) : b g.val ⊆ Q :=
    (auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s₀ t β L hL R hR _).trans g.property
  have e := windowAtom_equiv_native U hn M P T hQ t β L hL R hR
  let E : A ≃ B := e.choose
  have read (g : A) : (E g).val.val = g.val.val.val := e.choose_spec g
  have eQ : Q.image hcode = T.image π := by
    have eq (A B : InterfaceMatchingSector) (h : A = B) (Y : Finset (SectorTile B)) :
        (cast (congrArg (fun D => Finset (SectorTile D)) h.symm) Y).image
          (cast (congrArg SectorTile h)) = Y := by
      subst B
      exact Finset.image_id
    exact eq S S₀ h (T.image π)
  have hInj : Set.InjOn hcode (Q : Set (SectorTile S)) :=
    (Equiv.cast (congrArg SectorTile h)).injective.injOn
  exact nativeSummand_reindex b w b' w' Q (T.image π) hcode hInj eQ E hb
    (fun g => by
      change cast (congrArg (fun D => Finset (SectorTile D)) h)
        (auxiliaryLiftFirstGasPatternTiles U s₀ t (E g).val.val) = _
      rw [read]
      exact rebase_torusTileFinset h (b g.val))
    (fun g => by
      change cast (congrArg (fun D => Finset (SectorTile D)) h)
        (auxiliaryLiftFirstEnlargedTiles U s₀ t β L hL R hR (E g).val.val) = _
      rw [read]
      exact rebase_torusTileFinset h (w g.val))
    (fun g => (G t).weight g.val.val) (fun g => (G t).weight g.val.val)
    (fun g => congrArg (G t).weight (read g))
    (fun g => g.val.val) (fun g => g.val.val) read

/-- The signed planar coefficient for exactly one final overlap group. -/
def auxiliaryLiftFirstPlanarCoefficient (t β : ℝ) (L : ℕ) (R : ℝ) : ℝ :=
  ∑' w : AuxiliaryLiftFirstPlanarSummand U φ T t β L R, ∏ g ∈ w.val, (H t).weight g.val.val

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The raw footprint and enlargement tests use the same embedded window.
-- The final planar summands correspond bijectively to the unrestricted
-- exact torus summands, preserving the signed product of all occurrences.
theorem auxiliaryLiftFirst_planarSummand_equiv_activeTile_withRawData
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) (T.image π)
    ∃ e : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q,
      ∀ w,
        auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q (e w) =
          (∏ g ∈ w.val, (H t).weight g.val.val) ∧
        ∀ f : ℕ → ℝ → ℝ,
          (∑ g ∈ (e w).val, f ((G t).pattern g.val.val).card
            (auxiliaryLiftFirstGasCost U s₀ g.val.val)) =
          ∑ g ∈ w.val, f ((H t).pattern g.val.val).card
            (auxiliaryLiftFirstPlanarGasCost U φ T g.val.val) := by
  intro Q
  have hf := auxiliaryLiftFirst_planarFinalGroups_equiv_withRawData U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  have hg := tileWindow_equiv_native U hn M P T hQ t β L hL R hR
  let e := hf.choose.trans hg.choose.symm
  refine ⟨e, fun w => ?_⟩
  have hw := hg.choose_spec (hg.choose.symm (hf.choose w))
  have hz := hg.choose.apply_symm_apply (hf.choose w)
  refine ⟨(hw.1.symm.trans (congrArg (fun B => ∏ g ∈ B.val, (G t).weight g.val.val) hz)).trans
    (hf.choose_spec w).1, fun f => ?_⟩
  let obs (g : (G t).Config) := f ((G t).pattern g).card (auxiliaryLiftFirstGasCost U s₀ g)
  exact ((hw.2 obs).symm.trans (congrArg (fun B => ∑ g ∈ B.val, obs g.val.val) hz)).trans
    ((hf.choose_spec w).2 f)

/-- The signed-weight specialization of the embedded summand equivalence. -/
theorem auxiliaryLiftFirst_planarSummand_equiv_activeTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) (T.image π)
    ∃ e : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q,
      ∀ w, auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q (e w) =
        ∏ g ∈ w.val, (H t).weight g.val.val := by
  intro Q
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarSummand_equiv_activeTile_withRawData U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  exact ⟨e, fun w => (he w).1⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The same actual one-group summands give the planar and the active
-- matching's coefficients at the common exact enlarged pattern.
theorem auxiliaryLiftFirst_planarCoefficient_eq_activeTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstActiveTileCoefficient U s₀ β L hL R hR t
        (cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
          (U.sectorEquiv.apply_symm_apply S₀).symm) (T.image π)) := by
  have hf := auxiliaryLiftFirst_planarSummand_equiv_activeTile U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  have hm := rebase_matchingTiles (U.sectorEquiv.apply_symm_apply S₀) (T.image π) hmatch
  rw [auxiliaryLiftFirstActiveTileCoefficient_eq_tileSummandSum U s₀ t β L hL R hR _ hm]
  calc
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
        ∑' w, auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR _ (hf.choose w) :=
      tsum_congr fun w => (hf.choose_spec w).symm
    _ = _ := hf.choose.tsum_eq _

/-- The absolute weights of the individual planar final groups. -/
def auxiliaryLiftFirstPlanarAbsoluteSum (t β : ℝ) (L : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∑' w : AuxiliaryLiftFirstPlanarSummand U φ T t β L R,
    ENNReal.ofReal |∏ g ∈ w.val, (H t).weight g.val.val|

/-- The exact one-group correspondence also reindexes the absolute
labelled weights, including every marked multiplicity. -/
theorem auxiliaryLiftFirst_planarAbsoluteSum_eq_activeTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) (T.image π)
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
      ∑' w : AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q,
        ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q w| := by
  intro Q
  have hf := auxiliaryLiftFirst_planarSummand_equiv_activeTile U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  calc
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
        ∑' w, ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q (hf.choose w)| :=
      tsum_congr fun w => congrArg (fun r : ℝ => ENNReal.ofReal |r|) (hf.choose_spec w).symm
    _ = _ := hf.choose.tsum_eq (fun w : AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q =>
      ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q w|)

end
end TiltedIsing.Impl.RG
