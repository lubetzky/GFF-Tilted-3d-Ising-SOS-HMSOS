-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRawGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarLowCostTest

/-! # Low-cost enlargement of the corresponding actual marked raw groups -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private abbrev SectorTileFinset (S : InterfaceMatchingSector) :=
  Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)

private theorem retainedEnlargement_test_rebase {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (S : InterfaceMatchingSector) (h : U.sectorEquiv s = S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (ht : P.componentStabilizer root = ⊥)
    (Q : SectorTileFinset S) (hQ : P.support = periodicPatternSupport S.n S.Θ₁ S.Θ₂ Q)
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hT : (T : Set _) ⊆ φ.tiling)
    (hM : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hW : ∀ e ∈ T, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root)
    (hinj : Set.InjOn (projectPeriodicTile S.n S.Θ₁ S.Θ₂) (T : Set _))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (w : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g <
      ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card) :
    let π := projectPeriodicTile S.n S.Θ₁ S.Θ₂
    let raw := cast (congrArg SectorTileFinset h) (auxiliaryLiftFirstGasPatternTiles U s t g)
    let out := cast (congrArg SectorTileFinset h) (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g)
    ((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern w).image π = raw →
    raw ⊆ Q →
    ∀ E : AuxiliaryLiftFirstPlanarLongSlots U T t w L ≃ AuxiliaryLiftFirstLongSlots U s t g L,
      (∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
        let k := E j
        cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) '' D =
          auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val ∧
        ∀ f ∈ D, IsWBond (P.liftComponent root) f.1) →
      let A := π '' auxiliaryLiftFirstPlanarRetainedEnlargement U T t w L R
      let Q' : Set (PeriodicTile S.n S.Θ₁ S.Θ₂) := ↑Q
      let B : Set (PeriodicTile S.n S.Θ₁ S.Θ₂) := ↑out
      ((A ⊆ Q' ↔ B ⊆ Q') ∧ (A ⊆ Q' → A = B)) ∧
        (A ⊆ Q' → ∀ e ∈ auxiliaryLiftFirstPlanarRetainedEnlargement U T t w L R,
          e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root) := by
  subst S
  exact auxiliaryLiftFirst_planarLowCost_test_of_slotEquiv_withSupport U s P root hP ht Q hQ φ T
    hφ hT hM hW hinj t β L hL R hR g w hlow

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

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The equivalence acts on valid connected raw groups in the actual
-- matching and the planar sheet. Each low-cost group passes the same
-- full enlargement containment test and has the same projected result.
theorem auxiliaryLiftFirst_planarAmbientRawGroups_lowCostTest
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let h := U.sectorEquiv.apply_symm_apply S₀
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
    let A := {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g ∧
      (periodicPatternSupport (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S)
        (InterfaceMatchingSector.Θ₂ S) (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : B ≃ A, ∀ g,
      (G t).weight (e g).val = (H t).weight g.val ∧
      ∀ (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
        interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s₀ (e g).val <
          ((G t).pattern (e g).val).card →
        let W := π '' auxiliaryLiftFirstPlanarRetainedEnlargement U T t g.val L R
        let W' := auxiliaryLiftFirstTorusWindowFaceTiles U hn M
          (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR (e g).val)
        (W ⊆ (T.image π : Set (PeriodicTile n a b)) ↔ (W' : Set (PeriodicTile n a b)) ⊆ (T.image π : Set (PeriodicTile n a b))) ∧
          (W ⊆ (T.image π : Set (PeriodicTile n a b)) → W = (W' : Set (PeriodicTile n a b))) := by
  intro h Q A B
  have he := auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlots U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active t
  let e : B ≃ A := he.choose
  have re := he.choose_spec
  have hRef : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S₀) := by
    intro u hu
    have h' : u ∈ surfacePlaquetteImage φ.spin := hTiles hu
    exact auxiliaryLiftFirst_EnlargementWindow_subset S₀ (T.image π) hmatch
      ⟨φ.isPerfectMatching.1 u h' , (surfacePlaquetteImage_black_white _ h').1,
        Finset.mem_image_of_mem _ hu⟩
  have hw (u : HexVertex × HexVertex) (hu : u ∈ T) :
      u.1 ∈ P.liftComponent root ∧ u.2 ∈ P.liftComponent root :=
    ⟨hT ▸ (mem_triangleSupport_iff _ _).mpr ⟨u, hu, Or.inl rfl⟩,
      hT ▸ (mem_triangleSupport_iff _ _).mpr ⟨u, hu, Or.inr rfl⟩⟩
  refine ⟨e, fun g => ⟨(re g).1, ?_⟩⟩
  intro β L hL R hR low
  have raw := (re g).2.1
  have hs : (H t).pattern g.val ⊆ T := by
    intro u hu
    simp only [GasData.pattern, Finset.mem_biUnion] at hu
    obtain ⟨x, _, hx⟩ := hu
    cases x with
    | inl x => exact (Finset.filter_subset _ _) hx
    | inr x => exact (Finset.filter_subset _ _) hx
  have sub := raw ▸ Finset.image_subset_image (f := π) hs
  have slots := (re g).2.2 L (show 0 < L by omega)
  exact (retainedEnlargement_test_rebase U s₀ S₀ h P root hP ht (T.image π) hQ φ T hφ
    hTiles hRef hw hinj t β L hL R hR (e g).val g.val low raw sub slots.choose slots.choose_spec).1

/-- Planar enlargement uses the same high-cost test and the intrinsic
retained-row geometry of the marked configuration. -/
def auxiliaryLiftFirstPlanarEnlargement (t β : ℝ) (L : ℕ) (R : ℝ) (g : (H t).Config) :
    Set (HexVertex × HexVertex) :=
  if ((H t).pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstPlanarGasCost U φ T g then
    ↑((H t).pattern g)
  else
    auxiliaryLiftFirstPlanarRetainedEnlargement U T t g L R

private theorem castTileFinset_card {A B : InterfaceMatchingSector} (h : A = B)
    (F : SectorTileFinset A) : (cast (congrArg SectorTileFinset h) F).card = F.card := by
  subst B
  rfl

private theorem planarRetainedEnlargement_subset_tiling (t : ℝ) (g : (H t).Config) (L : ℕ) (R : ℝ)
    (hT : (T : Set _) ⊆ φ.tiling) (hraw : (H t).pattern g ⊆ T) :
    auxiliaryLiftFirstPlanarRetainedEnlargement U T t g L R ⊆ φ.tiling := by
  intro e he
  rcases he with he | he
  · obtain ⟨_, h⟩ := Set.mem_iUnion.mp he
    exact h.1
  · exact hT (hraw he.1)

private theorem tile_of_supported_triangle (hT : (T : Set _) ⊆ φ.tiling)
    {e : HexVertex × HexVertex} (he : e ∈ φ.tiling)
    (hv : e.1 ∈ triangleSupport T) : e ∈ T := by
  obtain ⟨q, hq, heq⟩ := (mem_triangleSupport_iff T e.1).mp hv
  obtain ⟨z, _, hz⟩ := φ.isPerfectMatching.2 e.1
  have eq : e = q := (hz e ⟨he, Or.inl rfl⟩).trans (hz q ⟨hT hq, heq⟩).symm
  exact eq.symm ▸ hq

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-- The bijection of actual valid raw groups preserves signed weight,
-- the raw pattern and the full cost. A planar enlargement lies inside
-- the lifted pattern exactly when the actual torus enlargement lies
-- inside its quotient. In that case projection gives the exact
-- torus enlargement, for either branch of the cost test.
theorem auxiliaryLiftFirst_planarAmbientRawGroups_enlargementTest
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let h := U.sectorEquiv.apply_symm_apply S₀
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂)) h.symm) P
    let A := {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g ∧
      (periodicPatternSupport (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S)
        (InterfaceMatchingSector.Θ₂ S) (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : B ≃ A, ∀ w,
      (G t).weight (e w).val = (H t).weight w.val ∧
      ((H t).pattern w.val).image π = auxiliaryLiftFirstTorusWindowFaceTiles U hn M
        ((G t).pattern (e w).val) ∧
      auxiliaryLiftFirstPlanarGasCost U φ T w.val = auxiliaryLiftFirstGasCost U s₀ (e w).val ∧
      ∀ (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
        let V := auxiliaryLiftFirstPlanarEnlargement U φ T t β L R w.val
        let W : Set (PeriodicTile n a b) := ↑(auxiliaryLiftFirstTorusWindowFaceTiles U hn M
          (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR (e w).val))
        (V ⊆ (T : Set _) ↔ W ⊆ (T.image π : Set (PeriodicTile n a b))) ∧
          (V ⊆ (T : Set _) → π '' V = W) := by
  intro h Q A B
  have he := auxiliaryLiftFirst_planarAmbientRawGroups_withLongSlotsAndCost U hn M P hP hM root ht
    φ T hT hTiles hmatch hinj hφ active t
  let e : B ≃ A := he.choose
  have re := he.choose_spec
  have hRef : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S₀) := by
    intro u hu
    have h' : u ∈ surfacePlaquetteImage φ.spin := hTiles hu
    exact auxiliaryLiftFirst_EnlargementWindow_subset S₀ (T.image π) hmatch
      ⟨φ.isPerfectMatching.1 u h', (surfacePlaquetteImage_black_white _ h').1,
        Finset.mem_image_of_mem _ hu⟩
  have hw (u : HexVertex × HexVertex) (hu : u ∈ T) :
      u.1 ∈ P.liftComponent root ∧ u.2 ∈ P.liftComponent root :=
    ⟨hT ▸ (mem_triangleSupport_iff _ _).mpr ⟨u, hu, Or.inl rfl⟩,
      hT ▸ (mem_triangleSupport_iff _ _).mpr ⟨u, hu, Or.inr rfl⟩⟩
  refine ⟨e, fun w => ⟨(re w).1, (re w).2.1, (re w).2.2.1, ?_⟩⟩
  intro β L hL R hR V W
  let g := (e w).val
  let F := (H t).pattern w.val
  have hs : F ⊆ T := by
    intro u hu
    change u ∈ (H t).pattern w.val at hu
    simp only [GasData.pattern, Finset.mem_biUnion] at hu
    obtain ⟨x, _, hx⟩ := hu
    cases x with
    | inl x => exact (Finset.filter_subset _ _) hx
    | inr x => exact (Finset.filter_subset _ _) hx
  have raw := (re w).2.1
  have cost := (re w).2.2.1
  have sub := raw ▸ Finset.image_subset_image (f := π) hs
  have hc : F.card = ((G t).pattern g).card :=
    (Finset.card_image_of_injOn (hinj.mono hs)).symm.trans
      ((congrArg Finset.card raw).trans
        ((castTileFinset_card h (auxiliaryLiftFirstGasPatternTiles U s₀ t g)).trans
          (auxiliaryLiftFirstGasPatternTiles_card U s₀ t g)))
  have split : F.card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstPlanarGasCost U φ T w.val ↔
      ((G t).pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s₀ g := by
    rw [hc, cost]
  have image_subset_T {D : Set (HexVertex × HexVertex)} (hd : D ⊆ (T : Set _)) :
      π '' D ⊆ (T.image π : Set (PeriodicTile n a b)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.mem_image_of_mem _ (hd hu)
  by_cases high : ((G t).pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s₀ g
  · have hV : V = (F : Set _) :=
      ite_eq_left (split.mpr high)
    have hWin := (auxiliaryLiftFirstGas_exists_enlargedWindow U s₀ t β g L hL R hR).choose_spec.2.2.1 high
    have hW : π '' (F : Set _) = W := by
      rw [← Finset.coe_image, raw]
      change _ = (auxiliaryLiftFirstTorusWindowFaceTiles U hn M
        (auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR g) : Set (PeriodicTile n a b))
      rw [show auxiliaryLiftFirstEnlargedWindow U s₀ t β L hL R hR g = (G t).pattern g from hWin]
    rw [hV, ← hW]
    exact ⟨⟨image_subset_T, fun _ => hs⟩, fun _ => rfl⟩
  · have hV : V = auxiliaryLiftFirstPlanarRetainedEnlargement U T t w.val L R :=
      ite_eq_right (fun h => high (split.mp h))
    have slots := (re w).2.2.2 L (show 0 < L by omega)
    have tests := retainedEnlargement_test_rebase U s₀ S₀ h P root hP ht (T.image π) hQ φ T hφ
      hTiles hRef hw hinj t β L hL R hR g w.val (lt_of_not_ge high)
      raw sub slots.choose slots.choose_spec
    have inWindow (hv : π '' V ⊆ (T.image π : Set (PeriodicTile n a b))) : V ⊆ (T : Set _) := by
      intro u hu
      have hq := hV ▸ hv
      have hu' := hV ▸ hu
      have ht' := planarRetainedEnlargement_subset_tiling U φ T t w.val L R hTiles hs hu'
      have htri := (tests.2 hq u hu').1
      have hvT : u.1 ∈ (triangleSupport T : Set HexVertex) := by
        rw [hT]
        exact htri
      exact tile_of_supported_triangle φ T hTiles ht' hvT
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hv
      exact tests.1.1.mp (hV ▸ image_subset_T hv)
    · intro hw
      exact inWindow (hV.symm ▸ tests.1.1.mpr hw)
    · intro hv
      exact hV.symm ▸ tests.1.2 (hV ▸ image_subset_T hv)

end
end TiltedIsing.Impl.RG
