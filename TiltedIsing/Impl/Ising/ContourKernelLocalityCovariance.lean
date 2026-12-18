-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalitySourceBridge
public import TiltedIsing.Impl.Ising.ContourKernelPeriodicTranslation

import Mathlib.Tactic

/-! # Translation covariance for contour windows

The full-lattice kernel is covariant under physical cube translations. On the periodic carrier,
the source covariance clause uses fixed translations of the quotient, with the reference interface
translated by the same quotient element.
-/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Ising.MatchingCylinder
open MeasureTheory
open ProbabilityTheory
open Filter Topology

namespace TiltedIsing.Impl.Ising

/-- Translate a cube by a physical displacement vector. -/
def contourKernelPhysicalTranslate (k : Cube) (x : Cube) : Cube :=
  k + x

/-- Translate a bond by the same common cube translation. -/
def contourKernelPhysicalTranslateBond (k : Cube) (b : Bond) : Bond :=
  (contourKernelPhysicalTranslate k b.1, b.2)

/-- The reference field seen after the physical cube translation. -/
def contourKernelPhysicalTranslateReference (k : Cube) (reference : Cube → Bool) : Cube → Bool :=
  fun x => reference (x - k)

private theorem contourKernelPhysicalTranslate_sub (k : Cube) (x : Cube) :
    contourKernelPhysicalTranslate k x - k = x := by
  simp [contourKernelPhysicalTranslate]

private theorem contourKernelPhysicalTranslate_distance (k : Cube) (x y : Cube) (r : ℕ) :
    planarDistanceWithin (contourKernelPhysicalTranslate k x)
      (contourKernelPhysicalTranslate k y) r ↔ planarDistanceWithin x y r := by
  simp [planarDistanceWithin, contourKernelPhysicalTranslate, Prod.add_def]

private theorem contourKernelPhysicalTranslateBond_injective (k : Cube) :
    Function.Injective (contourKernelPhysicalTranslateBond k) := by
  intro b b' h
  cases b with
  | mk x i =>
    cases b' with
    | mk y j =>
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslate] at h₁ h₂
      have hxy : x = y := by
        have h' := congrArg (fun z : Cube => z - k) h₁
        simpa using h'
      subst y
      subst j
      rfl

private theorem contourKernelPhysicalTranslate_add (k : Cube) (x y : Cube) :
    contourKernelPhysicalTranslate k (x + y) =
      contourKernelPhysicalTranslate k x + y := by
  simp [contourKernelPhysicalTranslate]
  abel

private theorem contourKernelPhysicalTranslate_comp (k : Cube) (x : Cube) :
    contourKernelPhysicalTranslate (-k) (contourKernelPhysicalTranslate k x) = x := by
  ext <;> simp [contourKernelPhysicalTranslate]

theorem contourKernelPhysicalTranslateBond_comp (k : Cube) (b : Bond) :
    contourKernelPhysicalTranslateBond (-k)
      (contourKernelPhysicalTranslateBond k b) = b := by
  cases b with
  | mk x i =>
    apply Prod.ext
    · exact contourKernelPhysicalTranslate_comp k x
    · rfl

theorem contourKernelPhysicalTranslateBond_plaquetteAdj (k : Cube) (p q : Bond) :
    TiltedIsing.PlaquetteAdj
        (contourKernelPhysicalTranslateBond k p)
        (contourKernelPhysicalTranslateBond k q) ↔
      TiltedIsing.PlaquetteAdj p q := by
  constructor
  · intro h
    unfold TiltedIsing.PlaquetteAdj at h
    rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
    refine ⟨?_, contourKernelPhysicalTranslate (-k) c, i, j, hij, ?_, ?_⟩
    · intro heq
      exact hne (congrArg (contourKernelPhysicalTranslateBond k) heq)
    · rcases hp with hp | hp | hp | hp
      · left
        have hp' := congrArg (contourKernelPhysicalTranslateBond (-k)) hp
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using hp'
      · right; left
        have hp' := congrArg (contourKernelPhysicalTranslateBond (-k)) hp
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using hp'
      · right; right; left
        have hp' := congrArg (contourKernelPhysicalTranslateBond (-k)) hp
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using hp'
      · right; right; right
        have hp' := congrArg (contourKernelPhysicalTranslateBond (-k)) hp
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using hp'
    · rcases hq with hq | hq | hq | hq
      · left
        have hq' := congrArg (contourKernelPhysicalTranslateBond (-k)) hq
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using hq'
      · right; left
        have hq' := congrArg (contourKernelPhysicalTranslateBond (-k)) hq
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using hq'
      · right; right; left
        have hq' := congrArg (contourKernelPhysicalTranslateBond (-k)) hq
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using hq'
      · right; right; right
        have hq' := congrArg (contourKernelPhysicalTranslateBond (-k)) hq
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using hq'
  · intro h
    rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
    refine ⟨?_, contourKernelPhysicalTranslate k c, i, j, hij, ?_, ?_⟩
    · intro heq
      apply hne
      have hpq := congrArg (contourKernelPhysicalTranslateBond (-k)) heq
      simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp,
        contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using hpq
    · rcases hp with hp | hp | hp | hp
      · left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using
          congrArg (contourKernelPhysicalTranslateBond k) hp
      · right; left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using
          congrArg (contourKernelPhysicalTranslateBond k) hp
      · right; right; left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using
          congrArg (contourKernelPhysicalTranslateBond k) hp
      · right; right; right
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using
          congrArg (contourKernelPhysicalTranslateBond k) hp
    · rcases hq with hq | hq | hq | hq
      · left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using
          congrArg (contourKernelPhysicalTranslateBond k) hq
      · right; left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq] using
          congrArg (contourKernelPhysicalTranslateBond k) hq
      · right; right; left
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using
          congrArg (contourKernelPhysicalTranslateBond k) hq
      · right; right; right
        simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslate_comp, Prod.mk.injEq,
          contourKernelPhysicalTranslate_add] using
          congrArg (contourKernelPhysicalTranslateBond k) hq

theorem contourKernelPhysicalTranslatedBoundary (k : Cube) (F : Cube → Bool) :
    planarFillingBoundary (fun x => F (x - k)) =
      contourKernelPhysicalTranslateBond k '' planarFillingBoundary F := by
  ext b
  rcases b with ⟨x, i⟩
  constructor
  · intro hb
    change F (x - k) ≠ F (x + TiltedIsing.unitVec i - k) at hb
    refine ⟨(x - k, i), ?_, ?_⟩
    · change F (x - k) ≠
        F ((x - k) + TiltedIsing.unitVec i)
      have hstep : x + TiltedIsing.unitVec i - k =
          (x - k) + TiltedIsing.unitVec i := by abel
      simpa [planarFillingBoundary, hstep] using hb
    · apply Prod.ext
      · simp [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslate]
      · rfl
  · rintro ⟨⟨y, j⟩, hy, hxy⟩
    have hbase : x - k = y := by
      have h := congrArg Prod.fst hxy
      change contourKernelPhysicalTranslate k y = x at h
      rw [← h]
      simp [contourKernelPhysicalTranslate]
    have hdir : j = i := congrArg Prod.snd hxy
    subst y
    subst j
    change F (x - k) ≠
      F (x + TiltedIsing.unitVec i - k)
    have hstep : x + TiltedIsing.unitVec i - k =
        (x - k) + TiltedIsing.unitVec i := by abel
    simpa [planarFillingBoundary, hstep] using hy

theorem contourKernelPlaquetteAdj_symm {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : TiltedIsing.PlaquetteAdj q p := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  exact ⟨hne.symm, c, i, j, hij, hq, hp⟩

theorem contourKernelPlanarPlaquetteGraph_adj_iff (p q : Bond) :
    planarPlaquetteGraph.Adj p q ↔ TiltedIsing.PlaquetteAdj p q := by
  rw [planarPlaquetteGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hpq | hqp⟩
    · exact hpq
    · exact contourKernelPlaquetteAdj_symm hqp
  · intro hpq
    exact ⟨hpq.1, Or.inl hpq⟩

/-- Translating a planar contour translates its zero-end filling. -/
@[expose] def contourKernelPhysicalTranslatePlanarContour (k : Cube)
    (γ : PlanarContour) : PlanarContour := by
  refine ⟨fun x => γ.filling (x - k), ?_, ?_, ?_, ?_⟩
  · have hsupp : {x | γ.filling (x - k) = true} =
        (fun x => contourKernelPhysicalTranslate k x) ''
          {x | γ.filling x = true} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨x - k, hx, ?_⟩
        simp [contourKernelPhysicalTranslate]
      · rintro ⟨y, hy, hxy⟩
        have hbase : x - k = y := by
          have h := congrArg (fun z : Cube => z - k) hxy
          simpa [contourKernelPhysicalTranslate] using h.symm
        simpa [hbase] using hy
    rw [hsupp]
    exact γ.filling_finite.image _
  · rw [contourKernelPhysicalTranslatedBoundary]
    exact Set.Nonempty.image _ γ.boundary_nonempty
  · rw [contourKernelPhysicalTranslatedBoundary]
    exact γ.boundary_finite.image _
  · let f : {p // p ∈ planarFillingBoundary γ.filling} →
        {p // p ∈ planarFillingBoundary (fun x => γ.filling (x - k))} :=
      fun p => ⟨contourKernelPhysicalTranslateBond k p.1, by
        rw [contourKernelPhysicalTranslatedBoundary]
        exact Set.mem_image_of_mem _ p.2⟩
    have hsurj : Function.Surjective f := by
      intro p
      have hp : p.1 ∈ contourKernelPhysicalTranslateBond k ''
          planarFillingBoundary γ.filling := by
        simpa only [contourKernelPhysicalTranslatedBoundary] using p.2
      rcases (Set.mem_image _ _ _).mp hp with ⟨q, hq, hqp⟩
      exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩
    let hhom : (planarPlaquetteGraph.induce
        (planarFillingBoundary γ.filling)).Hom
        (planarPlaquetteGraph.induce
          (planarFillingBoundary (fun x => γ.filling (x - k)))) := by
      refine ⟨f, ?_⟩
      intro p q hpq
      simp only [SimpleGraph.induce_adj] at hpq ⊢
      have hpq' : TiltedIsing.PlaquetteAdj p.1 q.1 :=
        (contourKernelPlanarPlaquetteGraph_adj_iff p.1 q.1).mp hpq
      exact (contourKernelPlanarPlaquetteGraph_adj_iff _ _).mpr
        ((contourKernelPhysicalTranslateBond_plaquetteAdj k p.1 q.1).2 hpq')
    have hsurjHom : Function.Surjective hhom := by
      change Function.Surjective f
      exact hsurj
    exact SimpleGraph.Connected.map
      (G := planarPlaquetteGraph.induce (planarFillingBoundary γ.filling))
      (H := planarPlaquetteGraph.induce
        (planarFillingBoundary (fun x => γ.filling (x - k))))
      hhom hsurjHom γ.boundary_connected

/-- Planar contours are extensional in their zero-end filling. -/
theorem contourKernelPlanarContour_ext_of_filling_eq {γ δ : PlanarContour}
    (h : γ.filling = δ.filling) : γ = δ := by
  cases γ with
  | mk f hf hn hb hc =>
    cases δ with
    | mk g hg hn' hb' hc' =>
      dsimp at h
      subst g
      congr 1

/-- A physical cube translation acts bijectively on planar contours. -/
@[expose] def contourKernelPhysicalTranslatePlanarContourEquiv (k : Cube) :
    PlanarContour ≃ PlanarContour where
  toFun := contourKernelPhysicalTranslatePlanarContour k
  invFun := contourKernelPhysicalTranslatePlanarContour (-k)
  left_inv := by
    intro γ
    apply contourKernelPlanarContour_ext_of_filling_eq
    funext x
    simp [contourKernelPhysicalTranslatePlanarContour,
      Prod.sub_def, Prod.add_def]
  right_inv := by
    intro γ
    apply contourKernelPlanarContour_ext_of_filling_eq
    funext x
    simp [contourKernelPhysicalTranslatePlanarContour,
      Prod.sub_def, Prod.add_def]

/-- Translation preserves contour size because it bijects the plaquette boundary. -/
theorem contourKernelPhysicalTranslatePlanarContour_size (k : Cube) (γ : PlanarContour) :
    planarContourSize (contourKernelPhysicalTranslatePlanarContour k γ) =
      planarContourSize γ := by
  change (planarFillingBoundary (fun x => γ.filling (x - k))).ncard =
    (planarFillingBoundary γ.filling).ncard
  rw [contourKernelPhysicalTranslatedBoundary]
  exact (contourKernelPhysicalTranslateBond_injective k).injOn.ncard_image

/-- Filling parity at a translated cube is the old filling parity at its preimage. -/
theorem contourKernelPhysicalTranslatePlanarContour_filling
    (k : Cube) (γ : PlanarContour) (x : Cube) :
    (contourKernelPhysicalTranslatePlanarContour k γ).filling
        (contourKernelPhysicalTranslate k x) = γ.filling x := by
  change γ.filling (contourKernelPhysicalTranslate k x - k) = γ.filling x
  simp [contourKernelPhysicalTranslate]

/-- The filling support translates by the same physical cube vector. -/
theorem contourKernelPhysicalTranslateFillingSupport (k : Cube) (F : Cube → Bool) :
    {x | F (x - k) = true} =
      (contourKernelPhysicalTranslate k) '' {x | F x = true} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hx
    exact ⟨x - k, hx, by simp [contourKernelPhysicalTranslate]⟩
  · rintro ⟨y, hy, hxy⟩
    have hbase : x - k = y := by
      have h := congrArg (fun z : Cube => z - k) hxy
      simpa [contourKernelPhysicalTranslate] using h.symm
    simpa [hbase] using hy

/-- The cube anchors of translated bonds translate with their bond. -/
def contourKernelBondAnchors (S : Set Bond) : Set Cube :=
  {x | ∃ p ∈ S, x = p.1}

theorem contourKernelPhysicalTranslateBondAnchors (k : Cube) (S : Set Bond) :
    contourKernelBondAnchors (contourKernelPhysicalTranslateBond k '' S) =
      (contourKernelPhysicalTranslate k) '' contourKernelBondAnchors S := by
  ext x
  simp only [contourKernelBondAnchors, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases hb with ⟨p, hp, rfl⟩
    refine ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨p, hp, hpy⟩, rfl⟩
    refine ⟨contourKernelPhysicalTranslateBond k p, ?_, ?_⟩
    · exact ⟨p, hp, rfl⟩
    · simpa [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslate] using
        congrArg (contourKernelPhysicalTranslate k) hpy

/-- Translation sends the filled region and its contour anchors together. -/
theorem contourKernelPhysicalTranslatePlanarContour_region (k : Cube) (γ : PlanarContour) :
    planarContourRegion (contourKernelPhysicalTranslatePlanarContour k γ) =
      (contourKernelPhysicalTranslate k) '' planarContourRegion γ := by
  change {x | γ.filling (x - k) = true} ∪
      contourKernelBondAnchors
        (planarFillingBoundary (fun x => γ.filling (x - k))) =
    (contourKernelPhysicalTranslate k) ''
      ({x | γ.filling x = true} ∪ contourKernelBondAnchors
        (planarFillingBoundary γ.filling))
  rw [contourKernelPhysicalTranslateFillingSupport,
    contourKernelPhysicalTranslatedBoundary, contourKernelPhysicalTranslateBondAnchors,
    Set.image_union]

/-- Translation sends the enlarged contour support and its unit neighborhood together. -/
theorem contourKernelPhysicalTranslatePlanarContour_hat (k : Cube) (γ : PlanarContour) :
    planarContourHat (contourKernelPhysicalTranslatePlanarContour k γ) =
      (contourKernelPhysicalTranslate k) '' planarContourHat γ := by
  unfold planarContourHat
  rw [contourKernelPhysicalTranslatePlanarContour_region]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hyx⟩
    refine ⟨x - k, ?_, ?_⟩
    · refine ⟨z, hz, ?_⟩
      apply (contourKernelPhysicalTranslate_distance k z (x - k) 1).mp
      simpa [contourKernelPhysicalTranslate] using hyx
    · simp [contourKernelPhysicalTranslate]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hy
    refine ⟨contourKernelPhysicalTranslate k z, ?_, ?_⟩
    · exact ⟨z, hz, rfl⟩
    · exact (contourKernelPhysicalTranslate_distance k z y 1).2 hzy

/-- The full-lattice radius neighborhood commutes with physical cube translations. -/
theorem contourKernelPhysicalTranslate_cubeNeighborhood (k : Cube) (A : Finset Cube) (r : ℕ) :
    planarCubeNeighborhood (A.image (contourKernelPhysicalTranslate k)) r =
      (contourKernelPhysicalTranslate k) '' planarCubeNeighborhood A r := by
  ext x
  constructor
  · rintro ⟨a, ha, hax⟩
    rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
    refine ⟨x - k, ?_, ?_⟩
    · exact ⟨a₀, ha₀, (contourKernelPhysicalTranslate_distance k a₀
        (x - k) r).mp (by simpa [contourKernelPhysicalTranslate] using hax)⟩
    · simp [contourKernelPhysicalTranslate]
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨a, ha, hay⟩
    refine ⟨contourKernelPhysicalTranslate k a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    exact (contourKernelPhysicalTranslate_distance k a y r).2 hay

/-- The local enlarged-support filter is invariant under translating its window and contour. -/
theorem contourKernelPhysicalTranslatePlanarContour_allowedNear_iff
    (k : Cube) (A : Finset Cube) (r : ℕ) (γ : PlanarContour) :
    planarContourAllowedNear A r γ ↔
      planarContourAllowedNear (A.image (contourKernelPhysicalTranslate k)) r
        (contourKernelPhysicalTranslatePlanarContour k γ) := by
  change planarContourHat γ ⊆ planarCubeNeighborhood A r ↔
    planarContourHat (contourKernelPhysicalTranslatePlanarContour k γ) ⊆
      planarCubeNeighborhood (A.image (contourKernelPhysicalTranslate k)) r
  rw [contourKernelPhysicalTranslatePlanarContour_hat,
    contourKernelPhysicalTranslate_cubeNeighborhood]
  constructor
  · intro h x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact Set.mem_image_of_mem _ (h hy)
  · intro h x hx
    have hx' : contourKernelPhysicalTranslate k x ∈
        (contourKernelPhysicalTranslate k) '' planarCubeNeighborhood A r := h
          (Set.mem_image_of_mem _ hx)
    rcases hx' with ⟨y, hy, hxy⟩
    have : contourKernelPhysicalTranslate k x = contourKernelPhysicalTranslate k y := hxy.symm
    have hxy' := congrArg (contourKernelPhysicalTranslate (-k)) this
    have hxy'' : x = y := by simpa [contourKernelPhysicalTranslate_comp] using hxy'
    simpa [hxy''] using hy

/-- The induced bijection on directed bonds. -/
@[expose] def contourKernelPhysicalTranslateBondEquiv (k : Cube) : Bond ≃ Bond where
  toFun := contourKernelPhysicalTranslateBond k
  invFun := contourKernelPhysicalTranslateBond (-k)
  left_inv := contourKernelPhysicalTranslateBond_comp k
  right_inv := by
    intro b
    simpa [neg_neg] using contourKernelPhysicalTranslateBond_comp (-k) b

/-- A translated reference disagreement is the translated old disagreement set. -/
theorem contourKernelPhysicalTranslateReferenceDisagreement (k : Cube)
    (reference : Cube → Bool) :
    fullLatticeReferenceDisagreement (contourKernelPhysicalTranslateReference k reference) =
      contourKernelPhysicalTranslateBond k '' fullLatticeReferenceDisagreement reference := by
  ext b
  rcases b with ⟨x, i⟩
  simp only [fullLatticeReferenceDisagreement, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hb
    refine ⟨(x - k, i), ?_, ?_⟩
    · have hstep : x + TiltedIsing.unitVec i - k =
          (x - k) + TiltedIsing.unitVec i := by abel
      simpa [Prod.fst, Prod.snd, contourKernelPhysicalTranslateReference, hstep] using hb
    · apply Prod.ext
      · simp [contourKernelPhysicalTranslateBond, contourKernelPhysicalTranslate]
      · rfl
  · rintro ⟨⟨y, j⟩, hy, hby⟩
    change contourKernelPhysicalTranslateBond k (y, j) = (x, i) at hby
    have hx : x = contourKernelPhysicalTranslate k y := by
      have h := congrArg Prod.fst hby
      simpa [contourKernelPhysicalTranslateBond] using h.symm
    have hi : i = j := by
      have h := congrArg Prod.snd hby
      exact h.symm
    subst x
    subst i
    have hstep : k + y + TiltedIsing.unitVec j -
        k = y + TiltedIsing.unitVec j := by abel
    simpa [Prod.fst, Prod.snd, contourKernelPhysicalTranslateReference,
      contourKernelPhysicalTranslate, hstep] using hy

/-- Translation preserves compatibility with the correspondingly translated reference. -/
theorem contourKernelPhysicalTranslateCompatible_iff (k : Cube)
    (reference : Cube → Bool) (γ : PlanarContour) :
    fullLatticeContourCompatibleWithReference reference γ ↔
      fullLatticeContourCompatibleWithReference
        (contourKernelPhysicalTranslateReference k reference)
        (contourKernelPhysicalTranslatePlanarContour k γ) := by
  unfold fullLatticeContourCompatibleWithReference
  change (¬ ∃ p ∈ planarFillingBoundary γ.filling,
      ∃ q ∈ fullLatticeReferenceDisagreement reference,
        p = q ∨ TiltedIsing.PlaquetteAdj p q) ↔
    (¬ ∃ p ∈ planarFillingBoundary (fun x =>
        γ.filling (x - k)),
      ∃ q ∈ fullLatticeReferenceDisagreement
        (contourKernelPhysicalTranslateReference k reference),
        p = q ∨ TiltedIsing.PlaquetteAdj p q)
  rw [contourKernelPhysicalTranslatedBoundary,
    contourKernelPhysicalTranslateReferenceDisagreement]
  constructor
  · intro h ⟨p, hp, q, hq, hrel⟩
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    apply h
    refine ⟨p₀, hp₀, q₀, hq₀, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl ((contourKernelPhysicalTranslateBondEquiv k).injective heq)
    · exact Or.inr ((contourKernelPhysicalTranslateBond_plaquetteAdj k p₀ q₀).mp hadj)
  · intro h ⟨p, hp, q, hq, hrel⟩
    apply h
    refine ⟨contourKernelPhysicalTranslateBond k p, ?_,
      contourKernelPhysicalTranslateBond k q, ?_, ?_⟩
    · exact Set.mem_image_of_mem _ hp
    · exact Set.mem_image_of_mem _ hq
    rcases hrel with heq | hadj
    · exact Or.inl (congrArg (contourKernelPhysicalTranslateBond k) heq)
    · exact Or.inr ((contourKernelPhysicalTranslateBond_plaquetteAdj k p q).mpr hadj)

/-- Translation identifies a finite window with the translated window by precomposition with
the inverse physical rerooting. -/
@[expose] noncomputable def contourKernelWindowEquiv (k : Cube) (A : Finset Cube) :
    (A → Bool) ≃ (A.image (contourKernelPhysicalTranslate k) → Bool) where
  toFun σ := fun y => σ ⟨contourKernelPhysicalTranslate (-k) y.1, by
    rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
    rw [← hxy]
    rw [contourKernelPhysicalTranslate_comp]
    exact hx⟩
  invFun τ := fun x => τ ⟨contourKernelPhysicalTranslate k x.1,
    Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  left_inv := by
    intro σ
    funext x
    simp [contourKernelPhysicalTranslate_comp]
  right_inv := by
    intro τ
    funext y
    have hy : contourKernelPhysicalTranslate k
        (contourKernelPhysicalTranslate (-k) y.1) = y.1 := by
      simpa [neg_neg] using contourKernelPhysicalTranslate_comp (-k) y.1
    change τ ⟨contourKernelPhysicalTranslate k
      (contourKernelPhysicalTranslate (-k) y.1), _⟩ = τ y
    simp only [hy]

/-- The fixed-reference restricted spin-window law is covariant under physical translations. -/
theorem fullLatticeReferenceLocalWindowPMF_map_translate
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) (k : Cube) :
    (fullLatticeReferenceLocalWindowPMF β reference A r).map
        (contourKernelWindowEquiv k A) =
      fullLatticeReferenceLocalWindowPMF
        β (contourKernelPhysicalTranslateReference k reference)
        (A.image (contourKernelPhysicalTranslate k)) r := by
  classical
  let U := fullLatticeReferenceLocalContours reference A r
  let V := fullLatticeReferenceLocalContours
    (contourKernelPhysicalTranslateReference k reference)
    (A.image (contourKernelPhysicalTranslate k)) r
  let e := contourKernelPhysicalTranslatePlanarContourEquiv k
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  let π := ContourGas.finiteLaw (G := fullLatticeContourGas) z U
  let ρ := ContourGas.finiteLaw (G := fullLatticeContourGas) z V
  have hallowed (γ : PlanarContour) :
      γ ∈ (U : Set PlanarContour) ↔ e γ ∈ (V : Set PlanarContour) := by
    change γ ∈ fullLatticeReferenceLocalContours reference A r ↔
      e γ ∈ fullLatticeReferenceLocalContours
        (contourKernelPhysicalTranslateReference k reference)
        (A.image (contourKernelPhysicalTranslate k)) r
    rw [mem_fullLatticeReferenceLocalContours, mem_fullLatticeReferenceLocalContours]
    constructor
    · rintro ⟨hcompat, hnear⟩
      exact ⟨(contourKernelPhysicalTranslateCompatible_iff k reference γ).mp hcompat,
        (contourKernelPhysicalTranslatePlanarContour_allowedNear_iff k A r γ).mp hnear⟩
    · rintro ⟨hcompat, hnear⟩
      exact ⟨(contourKernelPhysicalTranslateCompatible_iff k reference γ).mpr hcompat,
        (contourKernelPhysicalTranslatePlanarContour_allowedNear_iff k A r γ).mpr hnear⟩
  have hcompatible : ∀ γ δ,
      ContourGas.Compatible fullLatticeContourGas γ δ ↔
        ContourGas.Compatible fullLatticeContourGas (e γ) (e δ) := by
    intro γ δ
    unfold ContourGas.Compatible fullLatticeContourGas
    simp only [ContourGasCarrier.compatible]
    change (¬ ∃ p ∈ planarFillingBoundary γ.filling,
        ∃ q ∈ planarFillingBoundary δ.filling,
          p = q ∨ TiltedIsing.PlaquetteAdj p q) ↔
      (¬ ∃ p ∈ planarFillingBoundary (fun x =>
          γ.filling (x - k)),
        ∃ q ∈ planarFillingBoundary (fun x =>
          δ.filling (x - k)),
          p = q ∨ TiltedIsing.PlaquetteAdj p q)
    rw [contourKernelPhysicalTranslatedBoundary, contourKernelPhysicalTranslatedBoundary]
    constructor
    · intro h ⟨p, hp, q, hq, hrel⟩
      rcases hp with ⟨p₀, hp₀, rfl⟩
      rcases hq with ⟨q₀, hq₀, rfl⟩
      apply h
      refine ⟨p₀, hp₀, q₀, hq₀, ?_⟩
      rcases hrel with heq | hadj
      · exact Or.inl ((contourKernelPhysicalTranslateBondEquiv k).injective heq)
      · exact Or.inr ((contourKernelPhysicalTranslateBond_plaquetteAdj k p₀ q₀).mp hadj)
    · intro h ⟨p, hp, q, hq, hrel⟩
      apply h
      refine ⟨contourKernelPhysicalTranslateBond k p, ?_,
        contourKernelPhysicalTranslateBond k q, ?_, ?_⟩
      · exact Set.mem_image_of_mem _ hp
      · exact Set.mem_image_of_mem _ hq
      rcases hrel with heq | hadj
      · exact Or.inl (congrArg (contourKernelPhysicalTranslateBond k) heq)
      · exact Or.inr ((contourKernelPhysicalTranslateBond_plaquetteAdj k p q).mpr hadj)
  have hactivity : ∀ γ, z γ = z (e γ) := by
    intro γ
    apply Subtype.ext
    change Real.exp (-β * (planarContourSize γ : ℝ)) =
      Real.exp (-β *
        (planarContourSize (contourKernelPhysicalTranslatePlanarContour k γ) : ℝ))
    rw [contourKernelPhysicalTranslatePlanarContour_size]
  have hobserve :
      ∀ F : ContourGas.GasAllowedFamily
          (G := fullLatticeContourGas) (U : Set PlanarContour),
        contourKernelWindowEquiv k A
            (planarContourWindowSpins reference A F.val.val) =
          planarContourWindowSpins
            (contourKernelPhysicalTranslateReference k reference)
            (A.image (contourKernelPhysicalTranslate k))
            ((gasAllowedFamilyEquiv
              (G := fullLatticeContourGas) (H := fullLatticeContourGas)
              (L := (U : Set PlanarContour)) (M := (V : Set PlanarContour))
              e hallowed hcompatible F).val.val) := by
    intro F
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv
      (G := fullLatticeContourGas) (H := fullLatticeContourGas)
      (L := (U : Set PlanarContour)) (M := (V : Set PlanarContour))
      e hallowed hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    funext y
    rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
    have hy : (⟨contourKernelPhysicalTranslate k x,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ :
        A.image (contourKernelPhysicalTranslate k)) = y :=
      Subtype.ext hxy
    subst y
    have hcount :
        (X.filter (fun γ => γ.filling x = true)).card =
          (Y.filter (fun γ =>
            γ.filling (contourKernelPhysicalTranslate k x) = true)).card := by
      have hfilter : Y.filter (fun γ =>
          γ.filling (contourKernelPhysicalTranslate k x) = true) =
          (X.filter (fun γ => γ.filling x = true)).map e.toEmbedding := by
        calc
          _ = (X.map e.toEmbedding).filter (fun γ =>
                γ.filling (contourKernelPhysicalTranslate k x) = true) := by
                  rw [hfamily]
                  rfl
          _ = (X.filter (fun γ =>
                (e γ).filling (contourKernelPhysicalTranslate k x) = true)).map
                  e.toEmbedding := Finset.filter_map
          _ = _ := by
            have hpred : X.filter (fun γ =>
                (e γ).filling (contourKernelPhysicalTranslate k x) = true) =
                X.filter (fun γ => γ.filling x = true) := by
              apply Finset.filter_congr
              intro γ hγ
              change (contourKernelPhysicalTranslatePlanarContour k γ).filling
                (contourKernelPhysicalTranslate k x) = true ↔ γ.filling x = true
              rw [contourKernelPhysicalTranslatePlanarContour_filling]
            rw [hpred]
      rw [hfilter]
      exact (Finset.card_map e.toEmbedding).symm
    have hreference :
        contourKernelPhysicalTranslateReference k reference
          (contourKernelPhysicalTranslate k x) = reference x := by
      simp [contourKernelPhysicalTranslateReference, contourKernelPhysicalTranslate]
    have hparity :
        (X.filter (fun γ => γ.filling x = true)).card % 2 = 1 ↔
          (Y.filter (fun γ =>
            γ.filling (contourKernelPhysicalTranslate k x) = true)).card % 2 = 1 := by
      rw [hcount]
    simp [contourKernelWindowEquiv, planarContourWindowSpins,
      contourKernelPhysicalTranslate_comp, hreference]
    exact hparity
  have hpmf := finiteGasObservablePMF_eq_of_equiv
      (G := fullLatticeContourGas) (H := fullLatticeContourGas)
      (e := e) (hallowed := hallowed) (hcompatible := hcompatible)
      (hactivity := hactivity) (π := π) (ρ := ρ)
      (L := (U : Set PlanarContour)) (M := (V : Set PlanarContour))
      (observeG := fun X => contourKernelWindowEquiv k A
        (planarContourWindowSpins reference A X))
      (observeH := planarContourWindowSpins
        (contourKernelPhysicalTranslateReference k reference)
        (A.image (contourKernelPhysicalTranslate k))) (hobserve := hobserve)
  unfold fullLatticeReferenceLocalWindowPMF
  simp only [U, V, z, finiteGasObservablePMF, PMF.map_comp, Function.comp_def]
  exact hpmf

/-- The full-lattice kernel window is within one switching error of its restricted local gas. -/
theorem fullLatticeContourKernelWindow_eventDifference_le_local :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ (reference : Cube → Bool)
        (A : Finset Cube) (r : ℕ), ∀ E : Set (A → Bool),
        |(fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ)
              reference A).real E -
          (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| ≤
            C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βp, C, c, hβp, hC, hc, hswitch⟩ := planarContourRestrictedGasTV_radius
  let β₀ := max βp fullLatticeContourKernelThreshold
  let hβ₀ : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_max_right βp fullLatticeContourKernelThreshold
  refine ⟨β₀, hβ₀, C, c,
    lt_of_lt_of_le hβp (le_max_left βp fullLatticeContourKernelThreshold), hC, hc, ?_⟩
  intro β hβ reference A r E
  have hβmax : max βp fullLatticeContourKernelThreshold ≤ β := by
    simpa [β₀] using hβ
  have hβp' : βp ≤ β :=
    le_trans (le_max_left βp fullLatticeContourKernelThreshold) hβmax
  have hβkernel : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀ hβ
  let M := Classical.choose (fullLatticeCubeBox_eventually_contains A) + r
  have hfinite : ∀ᶠ m : ℕ in atTop,
      |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
        (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| ≤
          C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    refine eventually_atTop.2 ⟨M, ?_⟩
    intro m hm
    exact fullLatticeContourBoxWindow_eventDifference_le_local
      βp C c hβp hC hc hswitch β hβp' reference A r m
      (by simpa [M] using hm) E
  have hbox := fullLatticeContourKernelWindow_event_converges
    β hβkernel reference A E
  have hdiff : Tendsto
      (fun m => |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
        (fullLatticeReferenceLocalWindowMeasure β reference A r).real E|)
      atTop (𝓝 |(fullLatticeContourKernelWindowMeasure β hβkernel reference A).real E -
        (fullLatticeReferenceLocalWindowMeasure β reference A r).real E|) := by
    exact (hbox.sub tendsto_const_nhds).abs
  exact le_of_tendsto_of_tendsto hdiff tendsto_const_nhds hfinite

/-- The periodic spin-window limit is within one switching error of its confined local gas.
This is the limit form of the cutoff estimate: eventually every contour retained by the local
filter is in the physical-height cutoff, and the cutoff window laws converge to the selected
local-limit kernel (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorLocalLimitWindow_eventDifference_le_local :
    ∃ β₀ : ℝ,
      ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (r : ℕ), ∀ E : Set (A → Bool),
                |((matchingSectorFixedReferenceLocalLimitJointMeasure
                    β (le_trans hβ₀ hβ) n Θ₁ Θ₂ M reference).map
                    (fun p => A.restrict p.1)).real E -
                  (matchingSectorFixedReferenceLocalWindowMeasure
                    β n Θ₁ Θ₂ M reference A r).real E| ≤
                    C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βp, C, c, hβp, hC, hc, hcutoff⟩ :=
    matchingSectorCutoffWindow_eventDifference_le_local
  let β₀ := max βp matchingSectorFixedReferenceLocalLimitThreshold
  let hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_max_right βp matchingSectorFixedReferenceLocalLimitThreshold
  refine ⟨β₀, hβ₀, C, c,
    lt_of_lt_of_le hβp (le_max_left βp matchingSectorFixedReferenceLocalLimitThreshold),
    hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r E
  have hβmax : max βp matchingSectorFixedReferenceLocalLimitThreshold ≤ β := by
    simpa [β₀] using hβ
  have hβp' : βp ≤ β :=
    (le_max_left βp matchingSectorFixedReferenceLocalLimitThreshold).trans hβmax
  have hβlimit : matchingSectorFixedReferenceLocalLimitThreshold ≤ β := hβ₀.trans hβ
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let localLaw := matchingSectorFixedReferenceLocalWindowMeasure
    β n Θ₁ Θ₂ M reference A r
  let cutoffLaw := fun m =>
    (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
  let limitLaw := (matchingSectorFixedReferenceLocalLimitJointMeasure
    β hβlimit n Θ₁ Θ₂ M reference).map (fun p => A.restrict p.1)
  obtain ⟨m₀, hm₀, hlocal₀⟩ :=
    matchingSectorFixedInterfaceLocalContours_eventually_subset
      n Θ₁ Θ₂ M reference A r
  have hlocalEventually : ∀ᶠ m : ℕ in atTop,
      U ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference := by
    refine eventually_atTop.2 ⟨m₀, ?_⟩
    intro m hmm
    exact hlocal₀.trans
      (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hmm)
  have hfinite : ∀ᶠ m : ℕ in atTop,
      |(cutoffLaw m).real E - localLaw.real E| ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    filter_upwards [hlocalEventually] with m hm
    exact hcutoff β hβp' n Θ₁ Θ₂ M reference A r m hm E
  have hconv := matchingSectorLocalLimitWindow_event_converges
    β hβlimit n Θ₁ Θ₂ M reference A E
  have hdiff : Tendsto (fun m => |(cutoffLaw m).real E - localLaw.real E|)
      atTop (𝓝 |limitLaw.real E - localLaw.real E|) := by
    have hconv' : Tendsto (fun m => (cutoffLaw m).real E - localLaw.real E)
        atTop (𝓝 (limitLaw.real E - localLaw.real E)) := by
      simpa [cutoffLaw, localLaw, limitLaw] using hconv.sub tendsto_const_nhds
    exact hconv'.abs
  exact le_of_tendsto_of_tendsto hdiff tendsto_const_nhds hfinite

/-- Periodic and planar kernel windows obey the common-neighborhood comparison from the source.
The proof routes both infinite-volume laws through their identical fixed-reference restricted gas;
the quotient chart identity is the carrier lift (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingSectorQuotientPulledLocalLimitWindowMeasure
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset Cube) : MeasureTheory.Measure (A → Bool) := by
  classical
  exact ((matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference).map
    (fun p => (matchingSectorWindowImage
      (L := contourSectorLattice n Θ₁ Θ₂ M) A).restrict p.1)).map
      (matchingSectorWindowPullback (L := contourSectorLattice n Θ₁ Θ₂ M) A)

theorem matchingSectorPeriodicFullLatticeKernelWindow_eventDifference :
    ∃ β₀ : ℝ,
      ∃ hβp₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ hβf₀ : fullLatticeContourKernelThreshold ≤ β₀,
          ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (referenceQ : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (reference : Cube → Bool) (D A : Finset Cube) (r : ℕ),
          IsContourKernelLocalGraphEmbedding
              (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube) →
          (∀ x ∈ A, x ∈ D) →
          (∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) →
          (∀ x ∈ D, reference x = referenceQ
            (QuotientAddGroup.mk x : CubeClass
              (contourSectorLattice n Θ₁ Θ₂ M))) →
          ∀ E : Set (A → Bool),
            |(matchingSectorQuotientPulledLocalLimitWindowMeasure
                β (le_trans hβp₀ hβ) n Θ₁ Θ₂ M referenceQ A).real E -
              (fullLatticeContourKernelWindowMeasure β
                (le_trans hβf₀ hβ) reference A).real E| ≤
                C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βp, hβpThreshold, Cp, cp, hβppos, hCp, hcp, hperiodic⟩ :=
    matchingSectorLocalLimitWindow_eventDifference_le_local
  obtain ⟨βf, hβfThreshold, Cf, cf, hβfpos, hCf, hcf, hfull⟩ :=
    fullLatticeContourKernelWindow_eventDifference_le_local
  let β₀ := max βp βf
  have hβp₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_trans hβpThreshold (le_max_left βp βf)
  have hβf₀ : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_trans hβfThreshold (le_max_right βp βf)
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβppos (le_max_left βp βf)
  refine ⟨β₀, hβp₀, hβf₀, Cp + Cf, min cp cf, hβ₀pos,
    add_pos hCp hCf, lt_min hcp hcf, ?_⟩
  intro β hβ n Θ₁ Θ₂ M referenceQ reference D A r hGraph hA hretained href E
  have hβp : βp ≤ β := (le_max_left βp βf).trans hβ
  have hβf : βf ≤ β := (le_max_right βp βf).trans hβ
  have hβperiodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β :=
    hβpThreshold.trans hβp
  have hβfull : fullLatticeContourKernelThreshold ≤ β := hβfThreshold.trans hβf
  have hβpos : 0 ≤ β := (le_of_lt hβ₀pos).trans hβ
  classical
  let pull := matchingSectorWindowPullback
    (L := contourSectorLattice n Θ₁ Θ₂ M) A
  let periodicWindow := (matchingSectorFixedReferenceLocalLimitJointMeasure
      β hβperiodic n Θ₁ Θ₂ M referenceQ).map (fun p =>
        (matchingSectorWindowImage
          (L := contourSectorLattice n Θ₁ Θ₂ M) A).restrict p.1)
  let periodicOnA := periodicWindow.map pull
  let periodicLocal := matchingSectorFixedReferenceLocalWindowMeasure
    β n Θ₁ Θ₂ M referenceQ
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r
  let periodicLocalOnA := periodicLocal.map pull
  let planarReference := fun x => referenceQ
    (QuotientAddGroup.mk x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
  let planarLocal := fullLatticeReferenceLocalWindowMeasure β planarReference A r
  let planarKernel := fullLatticeContourKernelWindowMeasure β hβfull reference A
  have hpull : Measurable pull := measurable_of_finite _
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  have hcardNat := matchingSectorWindowImage_card_le
    (L := contourSectorLattice n Θ₁ Θ₂ M) A
  have hcard : ((matchingSectorWindowImage
      (L := contourSectorLattice n Θ₁ Θ₂ M) A).card : ℝ) ≤ (A.card : ℝ) :=
    by exact_mod_cast hcardNat
  have hreferenceNear : ∀ x ∈ planarCubeNeighborhood A r,
      planarReference x = reference x := by
    intro x hx
    obtain ⟨a, ha, hdist⟩ := hx
    apply (href x (hretained x ⟨a, ha,
      planarDistanceWithin_mono hdist (by omega)⟩)).symm
  have hlocalPMF := matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_fullLattice
    β n Θ₁ Θ₂ M D A r hGraph hA hretained referenceQ
  have hlocalBridge : periodicLocal.map pull =
      fullLatticeReferenceLocalWindowMeasure β planarReference A r := by
    change (matchingSectorFixedReferenceLocalWindowPMF
        β n Θ₁ Θ₂ M referenceQ
          (matchingSectorWindowImage
            (L := contourSectorLattice n Θ₁ Θ₂ M) A) r).toMeasure.map pull =
      (fullLatticeReferenceLocalWindowPMF β planarReference A r).toMeasure
    rw [PMF.toMeasure_map pull
      (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M referenceQ
        (matchingSectorWindowImage
          (L := contourSectorLattice n Θ₁ Θ₂ M) A) r) hpull]
    exact congrArg PMF.toMeasure hlocalPMF
  have hlocalRef : planarLocal =
      fullLatticeReferenceLocalWindowMeasure β reference A r := by
    exact congrArg PMF.toMeasure
      (fullLatticeReferenceLocalWindowPMF_eq_of_agree_near
        β planarReference reference A r hreferenceNear)
  have hperiodicBound := hperiodic β hβp n Θ₁ Θ₂ M referenceQ
    (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r
    (pull ⁻¹' E)
  have hperiodicOnA : |periodicOnA.real E - periodicLocalOnA.real E| ≤
      Cp * ((matchingSectorWindowImage
        (L := contourSectorLattice n Θ₁ Θ₂ M) A).card : ℝ) *
        Real.exp (-cp * β * r) := by
    change |(periodicWindow.map pull).real E - (periodicLocal.map pull).real E| ≤ _
    rw [MeasureTheory.map_measureReal_apply hpull hE,
      MeasureTheory.map_measureReal_apply hpull hE]
    exact hperiodicBound
  have hfullBound := hfull β hβf reference A r E
  have hfullOnA : |planarKernel.real E -
      (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| ≤
      Cf * (A.card : ℝ) * Real.exp (-cf * β * r) := by
    simpa [planarKernel] using hfullBound
  have hdecayP : Real.exp (-cp * β * r) ≤ Real.exp (-min cp cf * β * r) := by
    apply Real.exp_le_exp.mpr
    have hcoeff := mul_le_mul_of_nonneg_right (min_le_left cp cf) hβpos
    have harg := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg r : 0 ≤ (r : ℝ))
    linarith
  have hdecayF : Real.exp (-cf * β * r) ≤ Real.exp (-min cp cf * β * r) := by
    apply Real.exp_le_exp.mpr
    have hcoeff := mul_le_mul_of_nonneg_right (min_le_right cp cf) hβpos
    have harg := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg r : 0 ≤ (r : ℝ))
    linarith
  have hperiodicFinal : |periodicOnA.real E - periodicLocalOnA.real E| ≤
      Cp * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by
    calc
      _ ≤ Cp * ((matchingSectorWindowImage
          (L := contourSectorLattice n Θ₁ Θ₂ M) A).card : ℝ) *
            Real.exp (-cp * β * r) := hperiodicOnA
      _ ≤ Cp * (A.card : ℝ) * Real.exp (-cp * β * r) := by
        gcongr
      _ ≤ Cp * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by
        gcongr
  have hfullFinal : |planarKernel.real E -
      (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| ≤
      Cf * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by
    exact hfullOnA.trans (by gcongr)
  have hmid : periodicLocalOnA.real E =
      (fullLatticeReferenceLocalWindowMeasure β reference A r).real E := by
    calc
      periodicLocalOnA.real E = planarLocal.real E :=
        congrArg (fun μ : MeasureTheory.Measure (A → Bool) => μ.real E) hlocalBridge
      _ = (fullLatticeReferenceLocalWindowMeasure β reference A r).real E :=
        congrArg (fun μ : MeasureTheory.Measure (A → Bool) => μ.real E) hlocalRef
  have hlocalFull : |periodicLocalOnA.real E - planarKernel.real E| ≤
      Cf * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by
    rw [hmid]
    simpa [abs_sub_comm, planarKernel] using hfullFinal
  have htriangle : |periodicOnA.real E - planarKernel.real E| ≤
      |periodicOnA.real E - periodicLocalOnA.real E| +
        |periodicLocalOnA.real E - planarKernel.real E| := by
    calc
      _ = |(periodicOnA.real E - periodicLocalOnA.real E) +
          (periodicLocalOnA.real E - planarKernel.real E)| := by
            congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  calc
    _ ≤ Cp * (A.card : ℝ) * Real.exp (-min cp cf * β * r) +
        Cf * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by
          exact htriangle.trans (add_le_add hperiodicFinal hlocalFull)
    _ = (Cp + Cf) * (A.card : ℝ) * Real.exp (-min cp cf * β * r) := by ring

/- Statement — matchingSectorPeriodicFullLatticeKernelWindow_eventDifference
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

theorem matchingSectorPeriodicFullLatticeKernelWindow_eventDifference:
 ∃ β₀ : ℝ,
 ∃ hβp₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
 ∃ hβf₀ : fullLatticeContourKernelThreshold ≤ β₀,
 ∃ C c: ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
 ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (referenceQ: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
 (reference: Cube → Bool) (D A: Finset Cube) (r: ℕ),
 IsContourKernelLocalGraphEmbedding
 (contourSectorLattice n Θ₁ Θ₂ M) (D: Set Cube) →
 (∀ x ∈ A, x ∈ D) →
 (∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) →
 (∀ x ∈ D, reference x = referenceQ
 (QuotientAddGroup.mk x: CubeClass
 (contourSectorLattice n Θ₁ Θ₂ M))) →
 ∀ E: Set (A → Bool),
 |(matchingSectorQuotientPulledLocalLimitWindowMeasure
 β (le_trans hβp₀ hβ) n Θ₁ Θ₂ M referenceQ A).real E -
 (fullLatticeContourKernelWindowMeasure β
 (le_trans hβf₀ hβ) reference A).real E| ≤
 C * (A.card: ℝ) * Real.exp (-c * β * r)

- hβp₀ and hβf₀ supply the periodic and planar threshold witnesses.
- hGraph, hA, and hretained are the embedding and retained radius-(r+1) window.
- href states agreement of the periodic and planar references throughout the retained chart.
- The conclusion is the quotient-pulled periodic/full-lattice kernel comparison.
- The proof routes through the equal restricted spin-window law and both switching bounds. -/

/-- The full-lattice spin kernel is covariant under physical cube translations. A horizontal
translation followed by the common vertical reroot from the rooted-history action is one such
translation vector. -/
theorem fullLatticeContourKernelWindowMeasure_map_translate :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ (reference : Cube → Bool)
        (A : Finset Cube) (k : Cube),
        (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference A).map
            (contourKernelWindowEquiv k A) =
          fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ)
            (contourKernelPhysicalTranslateReference k reference)
            (A.image (contourKernelPhysicalTranslate k)) := by
  obtain ⟨β₀, hβ₀, C, c, hβ₀pos, hC, hc, hlocalBound⟩ :=
    fullLatticeContourKernelWindow_eventDifference_le_local
  refine ⟨β₀, hβ₀, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ reference A k
  classical
  let A' := A.image (contourKernelPhysicalTranslate k)
  let e := contourKernelWindowEquiv k A
  let reference' := contourKernelPhysicalTranslateReference k reference
  let μ := fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference A
  let ν := fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference' A'
  have hinj : Function.Injective (contourKernelPhysicalTranslate k) := by
    intro x y hxy
    have h := congrArg (contourKernelPhysicalTranslate (-k)) hxy
    simpa [contourKernelPhysicalTranslate_comp] using h
  have hcard : A'.card = A.card := by
    exact Finset.card_image_of_injective A hinj
  have hmeas : Measurable e := measurable_of_finite _
  apply MeasureTheory.Measure.ext_of_measureReal_singleton
  intro y
  have hpre : e ⁻¹' ({y} : Set (A' → Bool)) = {e.symm y} := by
    ext x
    change e x = y ↔ x = e.symm y
    constructor
    · intro hxy
      calc
        x = e.symm (e x) := (e.left_inv x).symm
        _ = e.symm y := congrArg e.symm hxy
    · intro hxy
      rw [hxy, e.apply_symm_apply]
  have hmapReal : (μ.map e).real {y} = μ.real {e.symm y} := by
    rw [MeasureTheory.map_measureReal_apply hmeas (measurableSet_singleton y), hpre]
  have hlocalMap (r : ℕ) :
      (fullLatticeReferenceLocalWindowMeasure β reference A r).map e =
        fullLatticeReferenceLocalWindowMeasure β reference' A' r := by
    change (fullLatticeReferenceLocalWindowPMF β reference A r).toMeasure.map e =
      (fullLatticeReferenceLocalWindowPMF β reference' A' r).toMeasure
    rw [PMF.toMeasure_map e
      (fullLatticeReferenceLocalWindowPMF β reference A r) hmeas]
    exact congrArg PMF.toMeasure
      (fullLatticeReferenceLocalWindowPMF_map_translate β reference A r k)
  have hlocalReal {r : ℕ} :
      (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y} =
        (fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} := by
    have h := congrArg
      (fun m : MeasureTheory.Measure (A' → Bool) => m.real {y}) (hlocalMap r)
    rw [MeasureTheory.map_measureReal_apply hmeas (measurableSet_singleton y), hpre] at h
    exact h
  have herror (r : ℕ) :
      |(μ.map e).real {y} - ν.real {y}| ≤
        2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    have h₁ := hlocalBound β hβ reference A r {e.symm y}
    have h₂ := hlocalBound β hβ reference' A' r {y}
    rw [hcard] at h₂
    have h₂' : |(fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
        ν.real {y}| ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) := by
      simpa [abs_sub_comm] using h₂
    calc
      _ = |(μ.real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y}) +
          ((fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y}) +
          ((fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
            ν.real {y})| := by
              rw [hmapReal, hlocalReal]
              congr 1 <;> ring
      _ ≤ |(μ.real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y}) +
          ((fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y})| +
          |(fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
            ν.real {y}| := abs_add_le _ _
      _ ≤ (|(μ.real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y})| +
          |(fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y}|) +
          |(fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
            ν.real {y}| := by
              gcongr
              exact abs_add_le _ _
      _ = |(μ.real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y})| +
          |(fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y}| +
          |(fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
            ν.real {y}| := by ring
      _ = |(μ.real {e.symm y} -
            (fullLatticeReferenceLocalWindowMeasure β reference A r).real {e.symm y})| +
          |(fullLatticeReferenceLocalWindowMeasure β reference' A' r).real {y} -
            ν.real {y}| := by rw [hlocalReal, sub_self, abs_zero, add_zero]
      _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) +
          C * (A.card : ℝ) * Real.exp (-c * β * r) := add_le_add h₁ h₂'
      _ = _ := by ring
  have hcb : 0 < c * β := mul_pos hc (lt_of_lt_of_le hβ₀pos hβ)
  have harg : Tendsto (fun r : ℕ => (c * β) * (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hcb
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  have hboundTendsto : Tendsto
      (fun r : ℕ => 2 * C * (A.card : ℝ) * Real.exp (-c * β * r))
      atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun _ : ℕ => 2 * C * (A.card : ℝ)) atTop
        (𝓝 (2 * C * (A.card : ℝ))) := tendsto_const_nhds
    convert hcoeff.mul hexp using 1
    · funext r
      simp only [Function.comp_apply]
      congr 1
      ring
    · simp
  have hconst : Tendsto (fun _ : ℕ => |(μ.map e).real {y} - ν.real {y}|)
      atTop (𝓝 |(μ.map e).real {y} - ν.real {y}|) := tendsto_const_nhds
  have habs_le : |(μ.map e).real {y} - ν.real {y}| ≤ 0 :=
    le_of_tendsto_of_tendsto hconst hboundTendsto
      (Filter.Eventually.of_forall herror)
  have hreal : (μ.map e).real {y} = ν.real {y} := by
    have hz := abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))
    exact sub_eq_zero.mp hz
  simpa [μ, ν] using hreal

/-- The fixed-reference periodic local-limit spin law is covariant under each fixed translation
of the quotient cylinder. The finite confined contour law is translated by the carrier
equivalence, and its switching error vanishes as the confinement radius tends to infinity
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation :
    ∃ β₀ : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
          ∀ (n Θ₁ Θ₂ : ℕ+)
            (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
            (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
            (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (g : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
            let hβlimit := hβ₀.trans hβ
            let A' := A.map (periodicCubeTranslateEquiv g).toEmbedding
            let e := periodicWindowEquiv g A
            ((matchingSectorFixedReferenceLocalLimitJointMeasure
                β hβlimit n Θ₁ Θ₂ M reference).map
                (fun p => A.restrict p.1)).map e =
              (matchingSectorFixedReferenceLocalLimitJointMeasure
                β hβlimit n Θ₁ Θ₂ M (periodicReferenceTranslate g reference)).map
                (fun p => A'.restrict p.1) := by
  obtain ⟨β₀, hβ₀threshold, C, c, hβ₀pos, hC, hc, hlocal⟩ :=
    matchingSectorLocalLimitWindow_eventDifference_le_local
  refine ⟨β₀, hβ₀threshold, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A g
  let hβlimit : matchingSectorFixedReferenceLocalLimitThreshold ≤ β :=
    hβ₀threshold.trans hβ
  let A' := A.map (periodicCubeTranslateEquiv g).toEmbedding
  let e := periodicWindowEquiv g A
  let μ := (matchingSectorFixedReferenceLocalLimitJointMeasure
    β hβlimit n Θ₁ Θ₂ M reference).map (fun p => A.restrict p.1)
  let ν := (matchingSectorFixedReferenceLocalLimitJointMeasure
    β hβlimit n Θ₁ Θ₂ M (periodicReferenceTranslate g reference)).map
      (fun p => A'.restrict p.1)
  haveI : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    haveI : MeasureTheory.IsProbabilityMeasure
        (matchingSectorFixedReferenceLocalLimitJointMeasure
          β hβlimit n Θ₁ Θ₂ M reference) :=
      matchingSectorFixedReferenceLocalLimitJointMeasure_probability
        β hβlimit n Θ₁ Θ₂ M reference
    dsimp [μ]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  haveI : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    haveI : MeasureTheory.IsProbabilityMeasure
        (matchingSectorFixedReferenceLocalLimitJointMeasure
          β hβlimit n Θ₁ Θ₂ M (periodicReferenceTranslate g reference)) :=
      matchingSectorFixedReferenceLocalLimitJointMeasure_probability
        β hβlimit n Θ₁ Θ₂ M (periodicReferenceTranslate g reference)
    dsimp [ν]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  haveI : MeasureTheory.IsProbabilityMeasure (μ.map e) := by
    refine ⟨?_⟩
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  apply Measure.ext
  intro E hE
  have hcard : A'.card = A.card := by simp [A']
  have herror : ∀ r : ℕ,
      |(μ.map e).real E - ν.real E| ≤
        2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    intro r
    let localMu := (matchingSectorFixedReferenceLocalWindowPMF
      β n Θ₁ Θ₂ M reference A r).toMeasure
    let localMu' := (matchingSectorFixedReferenceLocalWindowPMF
      β n Θ₁ Θ₂ M (periodicReferenceTranslate g reference) A' r).toMeasure
    have hlocalMapR : localMu.map e = localMu' := by
      dsimp [localMu, localMu']
      rw [PMF.toMeasure_map e
        (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference A r)
        (by fun_prop)]
      exact congrArg PMF.toMeasure
        (matchingSectorFixedReferenceLocalWindowPMF_map_translate
          β M reference A r g)
    have hmapLimit : (μ.map e).real E = μ.real (e ⁻¹' E) :=
      MeasureTheory.map_measureReal_apply (by fun_prop) hE
    have hmapLocal : (localMu.map e).real E = localMu.real (e ⁻¹' E) :=
      MeasureTheory.map_measureReal_apply (by fun_prop) hE
    have hleft : |(μ.map e).real E - (localMu.map e).real E| ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
      rw [hmapLimit, hmapLocal]
      simpa [μ, localMu, hβlimit, matchingSectorFixedReferenceLocalWindowMeasure] using
        hlocal β hβ n Θ₁ Θ₂ M reference A r (e ⁻¹' E)
    have hright : |ν.real E - localMu'.real E| ≤
        C * (A'.card : ℝ) * Real.exp (-c * β * r) := by
      simpa [ν, localMu', hβlimit, A',
        matchingSectorFixedReferenceLocalWindowMeasure] using
        hlocal β hβ n Θ₁ Θ₂ M (periodicReferenceTranslate g reference) A' r E
    have hmid : (localMu.map e).real E = localMu'.real E := by rw [hlocalMapR]
    have hright' : |localMu'.real E - ν.real E| ≤
        C * (A'.card : ℝ) * Real.exp (-c * β * r) := by
      rw [abs_sub_comm]
      exact hright
    have hright'' : |(localMu.map e).real E - ν.real E| ≤
        C * (A'.card : ℝ) * Real.exp (-c * β * r) := by
      rw [hmid]
      exact hright'
    calc
      |(μ.map e).real E - ν.real E| ≤
          |(μ.map e).real E - (localMu.map e).real E| +
            |(localMu.map e).real E - ν.real E| := abs_sub_le _ _ _
      _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) +
          C * (A'.card : ℝ) * Real.exp (-c * β * r) :=
            add_le_add hleft hright''
      _ = 2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by rw [hcard]; ring
  have hcbeta : 0 < c * β := mul_pos hc (lt_of_lt_of_le hβ₀pos hβ)
  have harg : Tendsto (fun r : ℕ => (c * β) * (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hcbeta
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  have hcoeff : Tendsto (fun _ : ℕ => 2 * C * (A.card : ℝ)) atTop
      (𝓝 (2 * C * (A.card : ℝ))) := tendsto_const_nhds
  have hboundTendsto : Tendsto
      (fun r : ℕ => 2 * C * (A.card : ℝ) * Real.exp (-c * β * r))
      atTop (𝓝 0) := by
    convert hcoeff.mul hexp using 1
    · funext r
      simp only [Function.comp_apply]
      congr 1
      ring
    · simp
  have hconst : Tendsto (fun _ : ℕ => |(μ.map e).real E - ν.real E|)
      atTop (𝓝 |(μ.map e).real E - ν.real E|) := tendsto_const_nhds
  have habs_le : |(μ.map e).real E - ν.real E| ≤ 0 :=
    le_of_tendsto_of_tendsto hconst hboundTendsto
      (Filter.Eventually.of_forall herror)
  have hreal : (μ.map e).real E = ν.real E := by
    have hz := abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))
    exact sub_eq_zero.mp hz
  apply (ENNReal.toReal_eq_toReal_iff'
    (by finiteness) (by finiteness)).mp
  simpa only [Measure.real] using hreal

/- Statement — `matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation`
(Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation :
    ∃ β₀ : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
          ∀ (n Θ₁ Θ₂ : ℕ+)
            (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
            (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
            (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (g : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
            let hβlimit := hβ₀.trans hβ
            let A' := A.map (periodicCubeTranslateEquiv g).toEmbedding
            let e := periodicWindowEquiv g A
            ((matchingSectorFixedReferenceLocalLimitJointMeasure
                β hβlimit n Θ₁ Θ₂ M reference).map
                (fun p => A.restrict p.1)).map e =
              (matchingSectorFixedReferenceLocalLimitJointMeasure
                β hβlimit n Θ₁ Θ₂ M (periodicReferenceTranslate g reference)).map
                (fun p => A'.restrict p.1)
```

- `β₀` is the low-temperature threshold and `hβ₀` ensures the periodic local limit exists
  (Proposition 6.25 [`prop:ising-contour-kernel`]).
- `reference`, `M`, `A`, and `g` are the fixed interface, quotient carrier, finite observation
  window, and fixed quotient translation (Proposition 6.25 [`prop:ising-contour-kernel`]).
- `A'` and `e` translate the window and spin assignments by the same quotient translation
  (Proposition 6.25 [`prop:ising-contour-kernel`]).
- The conclusion is covariance of the periodic local-limit window law with the translated
  reference (Proposition 6.25 [`prop:ising-contour-kernel`]). -/

/-- Use a theorem proof to refer definitionally to the proposition it proves. -/
def contourKernelStatementOfProof {P : Prop} (_ : P) : Prop := P

/-- The locality-versions package: reference locality, finite-height cutoff comparison,
periodic-to-planar comparison, the noncontractible-path size cost, full-lattice and fixed-periodic
translation covariance, and measurability of the limiting spin laws (Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_localityVersionsNode :
    contourKernelStatementOfProof fullLatticeContourKernel_referenceLocality ∧
    contourKernelStatementOfProof matchingSectorCutoffWindow_to_localLimit_eventDistance ∧
    contourKernelStatementOfProof matchingSectorPeriodicFullLatticeKernelWindow_eventDifference ∧
    contourKernelStatementOfProof matchingSectorRemovedPathMass_ge_radius ∧
    contourKernelStatementOfProof fullLatticeContourKernelWindowMeasure_map_translate ∧
    contourKernelStatementOfProof
      matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation ∧
    (∀ (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
      (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
      (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
      ProbabilityTheory.IsMarkovKernel (matchingSectorFixedReferenceLocalLimitKernel
        β hβ n Θ₁ Θ₂ M reference)) ∧
    (∀ (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
      (reference : Cube → Bool) (A : Finset Cube),
      MeasureTheory.IsProbabilityMeasure
        (fullLatticeContourKernelWindowMeasure β hβ reference A)) := by
  exact ⟨by exact fullLatticeContourKernel_referenceLocality,
    by exact matchingSectorCutoffWindow_to_localLimit_eventDistance,
    by exact matchingSectorPeriodicFullLatticeKernelWindow_eventDifference,
    by exact matchingSectorRemovedPathMass_ge_radius,
    by exact fullLatticeContourKernelWindowMeasure_map_translate,
    by exact matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation,
    fun β hβ n Θ₁ Θ₂ M reference => inferInstance,
    fun β hβ reference A => inferInstance⟩

/- Statement — `prop:ising-contour-kernel#locality-versions`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_localityVersionsNode:
 contourKernelStatementOfProof fullLatticeContourKernel_referenceLocality ∧
 contourKernelStatementOfProof matchingSectorCutoffWindow_to_localLimit_eventDistance ∧
 contourKernelStatementOfProof matchingSectorPeriodicFullLatticeKernelWindow_eventDifference ∧
 contourKernelStatementOfProof matchingSectorRemovedPathMass_ge_radius ∧
 contourKernelStatementOfProof fullLatticeContourKernelWindowMeasure_map_translate ∧
 contourKernelStatementOfProof
 matchingSectorFixedReferenceLocalLimitWindowMeasure_map_fixedTranslation ∧
 (∀ (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
 (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
 ProbabilityTheory.IsMarkovKernel (matchingSectorFixedReferenceLocalLimitKernel
 β hβ n Θ₁ Θ₂ M reference)) ∧
 (∀ (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
 (reference: Cube → Bool) (A: Finset Cube),
 MeasureTheory.IsProbabilityMeasure
 (fullLatticeContourKernelWindowMeasure β hβ reference A))
```

- The first conjunct is reference locality for the full-lattice reconstructed spin law
 (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; its constants are uniform in both references and the window).
- The second conjunct is the cutoff-to-infinite-height window comparison (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
- The third conjunct is the periodic quotient-to-full-lattice comparison with the retained
 graph-embedding chart and matching references (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
- The fourth conjunct is the path size lower bound used when a noncontractible contour leaves
 the common neighborhood (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
- The fifth conjunct is full-lattice covariance under any cube translation. The common-root
 action is the horizontal displacement plus its shared vertical reroot (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
- The sixth conjunct is covariance of the periodic fixed-reference kernel under each fixed
 quotient translation, with the translated reference and window (Proposition 6.25 [`prop:ising-contour-kernel`]).
- The final two conjuncts record probability-kernel measurability for the periodic local limit
 and full-lattice finite-window laws (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

end TiltedIsing.Impl.Ising
end

