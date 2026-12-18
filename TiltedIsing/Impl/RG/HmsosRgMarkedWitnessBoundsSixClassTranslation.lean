-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClass
public import TiltedIsing.Impl.RG.HmsosRgCovariance
public import TiltedIsing.Impl.RG.CanonicalTranslationGeometry
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetMeasure

import Mathlib.Tactic

/-!
# Translation covariance of the six-class witness family

The existential six-class presentations are transported by translating their
quotient tiles, the periodic reference, and the six ball centers together.
This is the geometric covariance used by the marked RG record.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- Translation of a planar edge in the diagonal coordinates. -/
def hmsosRgSixClassTranslatePlanarEdge (t : HexCoord)
    (e : HexVertex × HexVertex) : HexVertex × HexVertex :=
  (translateHex t e.1, translateHex t e.2)

/-- Translation of a quotient vertex using the source tile-coordinate shift. -/
def hmsosRgSixClassTranslateQuotientVertex (n Θ₁ Θ₂ : ℕ+) (t : HexCoord)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  canonicalVertexTranslation n Θ₁ Θ₂ t v

/-- The matching translation sends a quotient edge to the edge with both
endpoints translated by the same torus vector. -/
def hmsosRgSixClassTranslateQuotientEdge (n Θ₁ Θ₂ : ℕ+) (t : HexCoord)
    (e : Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  Sym2.map (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t) e

/-- Translation of a point on the continuous diagonal torus. -/
def hmsosRgSixClassTranslateTorusPoint (n Θ₁ Θ₂ : ℕ+) (t : HexCoord)
    (x : FlatDiagonalTorus n Θ₁ Θ₂) : FlatDiagonalTorus n Θ₁ Θ₂ :=
  x + flatTorusProjection n Θ₁ Θ₂ (realHex (sortingTranslation t))

theorem hmsosRgSixClass_translateHex_bijective (t : HexCoord) :
    Function.Bijective (translateHex t) := by
  constructor
  · intro v w h
    have hh := congrArg (fun z : HexVertex => translateHex (-t) z) h
    simpa [translateHex] using hh
  · intro v
    exact ⟨translateHex (-t) v, by ext <;> simp [translateHex] <;> abel⟩

theorem hmsosRgSixClass_translateEdge_involutive (t : HexCoord)
    (e : HexVertex × HexVertex) :
    hmsosRgSixClassTranslatePlanarEdge (-t)
      (hmsosRgSixClassTranslatePlanarEdge t e) = e := by
  cases e with
  | mk a b => simp [hmsosRgSixClassTranslatePlanarEdge, translateHex]

theorem hmsosRgSixClass_canonicalVertex_add (n Θ₁ Θ₂ : ℕ+)
    (t : HexCoord) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ (-t)
        (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t v) = v := by
  rcases v with ⟨q, b⟩
  have hs : sortingTranslation (-t) = -sortingTranslation t := by
    ext <;> simp [sortingTranslation] <;> omega
  change (q + QuotientAddGroup.mk (sortingTranslation t) +
      QuotientAddGroup.mk (sortingTranslation (-t)), b) = (q, b)
  rw [hs, QuotientAddGroup.mk_neg]
  simp

theorem hmsosRgSixClass_canonicalVertex_add_rev (n Θ₁ Θ₂ : ℕ+)
    (t : HexCoord) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t
        (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ (-t) v) = v := by
  simpa only [neg_neg] using hmsosRgSixClass_canonicalVertex_add n Θ₁ Θ₂ (-t) v

theorem hmsosRgSixClass_canonicalVertex_bijective (n Θ₁ Θ₂ : ℕ+)
    (t : HexCoord) :
    Function.Bijective (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t) := by
  constructor
  · intro v w h
    have hh := congrArg (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ (-t)) h
    simpa only [hmsosRgSixClass_canonicalVertex_add] using hh
  · intro v
    exact ⟨hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ (-t) v,
      hmsosRgSixClass_canonicalVertex_add_rev n Θ₁ Θ₂ t v⟩

/-- A translated planar matching remains a perfect honeycomb matching. -/
theorem hmsosRgSixClass_perfect_translate
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (t : HexCoord) :
    IsPerfectHoneycombMatching (Set.image (hmsosRgSixClassTranslatePlanarEdge t) φ) := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := (Set.mem_image _ _ _).mp he
    exact honeycomb_translate_adj t (hφ.1 f hf)
  · intro v
    obtain ⟨e, he, heuniq⟩ := hφ.2 (translateHex (-t) v)
    let e' := hmsosRgSixClassTranslatePlanarEdge t e
    have hv : v = translateHex t (translateHex (-t) v) := by
      ext <;> simp [translateHex] <;> abel
    have hmem : e' ∈ Set.image (hmsosRgSixClassTranslatePlanarEdge t) φ :=
      (Set.mem_image _ _ _).mpr ⟨e, he.1, rfl⟩
    have hinc : v = e'.1 ∨ v = e'.2 := by
      dsimp [e', hmsosRgSixClassTranslatePlanarEdge]
      rcases he.2 with hv' | hv'
      · exact Or.inl (by rw [← hv']; exact hv)
      · exact Or.inr (by rw [← hv']; exact hv)
    refine ⟨e', ⟨hmem, hinc⟩, ?_⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := (Set.mem_image _ _ _).mp hf.1
    have hvg : translateHex (-t) v = g.1 ∨ translateHex (-t) v = g.2 := by
      rcases hf.2 with hvf | hvf
      · left
        calc
          translateHex (-t) v = translateHex (-t) (translateHex t g.1) :=
            congrArg (translateHex (-t)) hvf
          _ = g.1 := by ext <;> simp [translateHex] <;> abel
      · right
        calc
          translateHex (-t) v = translateHex (-t) (translateHex t g.2) :=
            congrArg (translateHex (-t)) hvf
          _ = g.2 := by ext <;> simp [translateHex] <;> abel
    have hge : g = e := heuniq g ⟨hg, hvg⟩
    simpa [e', hmsosRgSixClassTranslatePlanarEdge] using congrArg
      (hmsosRgSixClassTranslatePlanarEdge t) hge

/-- Translation commutes with quotient projection. -/
theorem hmsosRgSixClass_quotientCanonical_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (v : HexVertex) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) (translateHex (sortingTranslation t) v) =
      hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t
        (quotientHex (diagonalLattice n Θ₁ Θ₂) v) :=
  canonicalVertexTranslation_mk t v

/-- Translating a torus ball translates its center and its points by the same
continuous torus vector. -/
theorem hmsosRgSixClass_flatTorusBall_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (c : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ) :
    flatTorusBall n Θ₁ Θ₂ (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t c) R =
      Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t)
        (flatTorusBall n Θ₁ Θ₂ c R) := by
  let w := realHex (sortingTranslation t)
  let d := flatTorusProjection n Θ₁ Θ₂ w
  have proj_add (p q : DiagonalPoint) :
      flatTorusProjection n Θ₁ Θ₂ (p + q) =
        flatTorusProjection n Θ₁ Θ₂ p + flatTorusProjection n Θ₁ Θ₂ q := by
    simp [flatTorusProjection, QuotientAddGroup.mk_add]
  have proj_sub (p q : DiagonalPoint) :
      flatTorusProjection n Θ₁ Θ₂ (p - q) =
        flatTorusProjection n Θ₁ Θ₂ p - flatTorusProjection n Θ₁ Θ₂ q := by
    calc
      flatTorusProjection n Θ₁ Θ₂ (p - q) =
          flatTorusProjection n Θ₁ Θ₂ (p + -q) := by congr 1 <;> abel
      _ = flatTorusProjection n Θ₁ Θ₂ p + flatTorusProjection n Θ₁ Θ₂ (-q) :=
        proj_add _ _
      _ = _ := by
        change QuotientAddGroup.mk p + QuotientAddGroup.mk (-q) =
          QuotientAddGroup.mk p - QuotientAddGroup.mk q
        rw [QuotientAddGroup.mk_neg]
        simp [sub_eq_add_neg]
  have dist_sub (p q : DiagonalPoint) :
      periodDistance true (p - w) (q - w) = periodDistance true p q :=
    periodDistance_diagonal_eq_of_sub_eq (by abel)
  have dist_add (p q : DiagonalPoint) :
      periodDistance true (p + w) (q + w) = periodDistance true p q :=
    periodDistance_diagonal_eq_of_sub_eq (by abel)
  ext z
  constructor
  · rintro ⟨p, q, hp, hq, hd⟩
    have hzd : flatTorusProjection n Θ₁ Θ₂ (p - w) = z - d := by
      rw [proj_sub, hp]
    refine ⟨z - d, ⟨p - w, q - w, hzd, ?_, ?_⟩, ?_⟩
    · calc
        flatTorusProjection n Θ₁ Θ₂ (q - w) =
            flatTorusProjection n Θ₁ Θ₂ q - d := by
          exact proj_sub q w
        _ = c := by
          rw [hq]
          change c + d - d = c
          exact add_sub_cancel_right c d
    · simpa [dist_sub] using hd
    · change z - d + d = z
      abel
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, q, hp, hq, hd⟩ := hx
    refine ⟨p + w, q + w, ?_, ?_, ?_⟩
    · rw [proj_add, hp]
      rfl
    · rw [proj_add, hq]
      rfl
    · simpa [dist_add] using hd

/-- The union of the six-class ball centers obeys the same translation law. -/
theorem hmsosRgSixClass_flatTorusBallUnion_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (centers : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂
        ((centers.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t) : Set _)) R =
      Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t)
        (flatTorusBallUnion n Θ₁ Θ₂ (centers : Set _) R) := by
  ext z
  simp only [Set.mem_image, flatTorusBallUnion, Set.mem_iUnion,
    Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨c₀, hc₀, hcc⟩ := hc
    subst c
    have hz' : z ∈ Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t)
        (flatTorusBall n Θ₁ Θ₂ c₀ R) := by
      rw [← hmsosRgSixClass_flatTorusBall_translate n Θ₁ Θ₂ t c₀ R]
      exact hz
    obtain ⟨x, hx, hxz⟩ :=
      (Set.mem_image _ _ _).mp hz'
    exact ⟨x, ⟨c₀, hc₀, hx⟩, hxz⟩
  · rintro ⟨x, ⟨c, hc, hx⟩, hxz⟩
    refine ⟨hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t c,
      ⟨c, hc, rfl⟩, ?_⟩
    rw [← hxz, hmsosRgSixClass_flatTorusBall_translate n Θ₁ Θ₂ t c R]
    exact Set.mem_image_of_mem _ hx

/-- Translating a torus set translates its full planar lift. -/
theorem hmsosRgSixClass_flatTorusPreimage_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (flatTorusProjection n Θ₁ Θ₂) ⁻¹'
        (Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t) A) =
      Set.image (fun x : DiagonalPoint => x + realHex (sortingTranslation t))
        ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) := by
  let w := realHex (sortingTranslation t)
  let d := flatTorusProjection n Θ₁ Θ₂ w
  have hprojAdd (x : DiagonalPoint) :
      flatTorusProjection n Θ₁ Θ₂ (x + w) =
        flatTorusProjection n Θ₁ Θ₂ x + d := by
    simp [d, w, flatTorusProjection, QuotientAddGroup.mk_add]
  have hprojSub (x : DiagonalPoint) :
      flatTorusProjection n Θ₁ Θ₂ (x - w) =
        flatTorusProjection n Θ₁ Θ₂ x - d := by
    have h := hprojAdd (x - w)
    have hxw : (x - w) + w = x := sub_add_cancel x w
    rw [hxw] at h
    calc
      flatTorusProjection n Θ₁ Θ₂ (x - w) =
          (flatTorusProjection n Θ₁ Θ₂ (x - w) + d) - d := by simp
      _ = flatTorusProjection n Θ₁ Θ₂ x - d := by rw [← h]
  ext x
  constructor
  · intro hx
    refine ⟨x - w, ?_, ?_⟩
    · change flatTorusProjection n Θ₁ Θ₂ (x - realHex (sortingTranslation t)) ∈ A
      change flatTorusProjection n Θ₁ Θ₂ x ∈
        Set.image (fun z : FlatDiagonalTorus n Θ₁ Θ₂ => z + d) A at hx
      have hx' := hx
      obtain ⟨z, hz, hzx⟩ := (Set.mem_image _ _ _).mp hx'
      have hproj : flatTorusProjection n Θ₁ Θ₂ (x - w) = z := by
        rw [hprojSub, hzx.symm]
        abel
      rw [hproj]
      exact hz
    · simp [w]
  · rintro ⟨x₀, hx₀, rfl⟩
    change flatTorusProjection n Θ₁ Θ₂ x₀ ∈ A at hx₀
    have hA₀ : flatTorusProjection n Θ₁ Θ₂ x₀ ∈ A := hx₀
    have himage : flatTorusProjection n Θ₁ Θ₂ (x₀ + w) ∈
        Set.image (fun z : FlatDiagonalTorus n Θ₁ Θ₂ => z + d) A := by
      apply (Set.mem_image _ _ _).mpr
      refine ⟨flatTorusProjection n Θ₁ Θ₂ x₀, hA₀, ?_⟩
      exact (hprojAdd x₀).symm
    change flatTorusProjection n Θ₁ Θ₂ (x₀ + w) ∈
      Set.image (fun z : FlatDiagonalTorus n Θ₁ Θ₂ => z + d) A
    exact himage

/-- The closure of a translated matching in a translated open region is the
translated closure. -/
theorem hmsosRgSixClass_tilingClosure_translate
    (t : HexCoord) (φ : Set (HexVertex × HexVertex)) (A : Set DiagonalPoint)
    (hA : IsOpen A)
    (hA' : IsOpen (Set.image (fun x : DiagonalPoint => x + realHex t) A)) :
    tilingClosure (Set.image (hmsosRgSixClassTranslatePlanarEdge t) φ)
        (Set.image (fun x : DiagonalPoint => x + realHex t) A) =
      Set.image (hmsosRgSixClassTranslatePlanarEdge t) (tilingClosure φ A) := by
  ext e
  constructor
  · intro he
    rw [mem_tilingClosure_open_iff _ hA' e] at he
    obtain ⟨e₀, he₀, rfl⟩ := (Set.mem_image _ _ _).mp he.1
    rcases he.2 with ⟨y, ⟨hyR, hyA⟩⟩
    obtain ⟨y₀, hy₀, rfl⟩ := (Set.mem_image _ _ _).mp hyA
    have hyR₀ : y₀ ∈ lozengeRegion e₀ :=
      (lozengeRegion_translate_mem t e₀ y₀).mp (by
        simpa [hmsosRgSixClassTranslatePlanarEdge, translatedEdge] using hyR)
    have heclose : e₀ ∈ tilingClosure φ A :=
      (mem_tilingClosure_open_iff φ hA e₀).mpr ⟨he₀, ⟨y₀, hyR₀, hy₀⟩⟩
    exact (Set.mem_image _ _ _).mpr ⟨e₀, heclose, rfl⟩
  · intro he
    obtain ⟨e₀, he₀, rfl⟩ := (Set.mem_image _ _ _).mp he
    rw [mem_tilingClosure_open_iff φ hA e₀] at he₀
    obtain ⟨heφ, ⟨x, hxR, hxA⟩⟩ := he₀
    apply (mem_tilingClosure_open_iff _ hA' _).mpr
    refine ⟨(Set.mem_image _ _ _).mpr ⟨e₀, heφ, rfl⟩,
      ⟨x + realHex t, (lozengeRegion_translate_mem t e₀ x).mpr hxR,
        (Set.mem_image _ _ _).mpr ⟨x, hxA, rfl⟩⟩⟩

/-- Quotient closure support commutes with simultaneous translation of the
reference tiling and the torus region, including every planar lift. -/
theorem hmsosRgSixClass_quotientClosure_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord)
    (φ : Set (HexVertex × HexVertex)) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hA : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A))
    (hA' : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      (Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t) A)))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ quotientTilingClosureSupport n Θ₁ Θ₂
        (Set.image (hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t)) φ)
        (Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t) A) ↔
      ∃ a ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A,
        hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t a = v := by
  classical
  have hpre := hmsosRgSixClass_flatTorusPreimage_translate n Θ₁ Θ₂ t A
  have hAtrans : IsOpen (Set.image
      (fun x : DiagonalPoint => x + realHex (sortingTranslation t))
      ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A)) := by
    rw [← hpre]
    exact hA'
  have hclosure := hmsosRgSixClass_tilingClosure_translate (sortingTranslation t)
    φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) hA hAtrans
  have hnew := mem_quotientTilingClosureSupport n Θ₁ Θ₂
    (Set.image (hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t)) φ)
    (Set.image (hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t) A) v
  have hold := mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A v
  constructor
  · intro hvnew
    obtain ⟨u, e, he, hu, hv⟩ := hnew.mp hvnew
    rw [hpre, hclosure] at he
    obtain ⟨e₀, he₀, rfl⟩ := (Set.mem_image _ _ _).mp he
    rcases hu with hu | hu
    · refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.1, ?_, ?_⟩
      · exact (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A
          (quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.1)).mpr
            ⟨e₀.1, e₀, he₀, Or.inl rfl, rfl⟩
      · have hu' : u = translateHex (sortingTranslation t) e₀.1 := by
          simpa [hmsosRgSixClassTranslatePlanarEdge] using hu
        have hv' : quotientHex (diagonalLattice n Θ₁ Θ₂)
            (translateHex (sortingTranslation t) e₀.1) = v := by
          rw [← hu']
          exact hv
        calc
          hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t
              (quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.1) =
              quotientHex (diagonalLattice n Θ₁ Θ₂)
                (translateHex (sortingTranslation t) e₀.1) :=
            (hmsosRgSixClass_quotientCanonical_translate n Θ₁ Θ₂ t e₀.1).symm
          _ = v := hv'
    · refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.2, ?_, ?_⟩
      · exact (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A
          (quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.2)).mpr
            ⟨e₀.2, e₀, he₀, Or.inr rfl, rfl⟩
      · have hu' : u = translateHex (sortingTranslation t) e₀.2 := by
          simpa [hmsosRgSixClassTranslatePlanarEdge] using hu
        have hv' : quotientHex (diagonalLattice n Θ₁ Θ₂)
            (translateHex (sortingTranslation t) e₀.2) = v := by
          rw [← hu']
          exact hv
        calc
          hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t
              (quotientHex (diagonalLattice n Θ₁ Θ₂) e₀.2) =
              quotientHex (diagonalLattice n Θ₁ Θ₂)
                (translateHex (sortingTranslation t) e₀.2) :=
            (hmsosRgSixClass_quotientCanonical_translate n Θ₁ Θ₂ t e₀.2).symm
          _ = v := hv'
  · rintro ⟨a, ha, hav⟩
    have holdA := mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A a
    obtain ⟨u, e, he, hu, hquot⟩ := holdA.mp ha
    apply hnew.mpr
    refine ⟨translateHex (sortingTranslation t) u,
      hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t) e,
      ?_, ?_, ?_⟩
    · have hclosureMem :
          hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t) e ∈
            Set.image (hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t))
              (tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A)) :=
        (Set.mem_image _ _ _).mpr ⟨e, he, rfl⟩
      rw [hpre, hclosure]
      exact hclosureMem
    · rcases hu with hu | hu
      · exact Or.inl (by simp [hmsosRgSixClassTranslatePlanarEdge, hu])
      · exact Or.inr (by simp [hmsosRgSixClassTranslatePlanarEdge, hu])
    · calc
        quotientHex (diagonalLattice n Θ₁ Θ₂)
            (translateHex (sortingTranslation t) u) =
            hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t
              (quotientHex (diagonalLattice n Θ₁ Θ₂) u) :=
          hmsosRgSixClass_quotientCanonical_translate n Θ₁ Θ₂ t u
        _ = v := by rw [hquot]; exact hav

/-- Decoding a translated tile pattern is the quotient-edge image of its
original decoded pattern (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem hmsosRgSixClass_periodicTilePattern_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicTilePattern n Θ₁ Θ₂ (canonicalPatternTranslation t P) =
      (periodicTilePattern n Θ₁ Θ₂ P).image
        (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) :=
  by
    classical
    ext e
    simp [canonicalPatternTranslation_decodes]

/-- Translating a decoded subpattern translates its triangle support by the
same quotient action. -/
theorem hmsosRgSixClass_periodicTilePattern_support_translate
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hS : S ⊆ p.tiles) (t : HexCoord) :
    TorusPatterns.lozengePatternSupport
        (periodicTilePattern n Θ₁ Θ₂
          (canonicalPatternTranslation t (p.physicalSubpattern S))) =
      (TorusPatterns.lozengePatternSupport S).image
        (canonicalVertexTranslation n Θ₁ Θ₂ t) := by
  rw [periodicTilePattern_support, canonicalPatternTranslation_support,
    ← periodicTilePattern_support, p.physicalSubpattern_pattern S hS]

/-- A union of open flat balls remains open after taking the full planar
lift. -/
theorem hmsosRgSixClass_ballUnionPreimage_open
    (n Θ₁ Θ₂ : ℕ+) (C : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ) :
    IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      flatTorusBallUnion n Θ₁ Θ₂ C R) := by
  have hopen : IsOpen (flatTorusBallUnion n Θ₁ Θ₂ C R) := by
    rw [flatTorusBallUnion]
    refine isOpen_iUnion fun c => ?_
    refine isOpen_iUnion fun hc => ?_
    exact isOpen_flatTorusBall n Θ₁ Θ₂ c R
  exact hopen.preimage (continuous_quotient_mk' :
    Continuous (flatTorusProjection n Θ₁ Θ₂))

/-- A translated planar tile has the translated black anchor and the same
orientation label. -/
theorem hmsosRgSixClass_projectPeriodicTile_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂
        (hmsosRgSixClassTranslatePlanarEdge (sortingTranslation t) e) =
      canonicalTileTranslation n Θ₁ Θ₂ t (projectPeriodicTile n Θ₁ Θ₂ e) := by
  cases e with
  | mk a b =>
    apply Prod.ext
    · by_cases hb : a.2
      · simpa [projectPeriodicTile, hmsosRgSixClassTranslatePlanarEdge,
          canonicalTileTranslation, translateHex, quotientHex, hb,
          QuotientAddGroup.mk_add]
      · simpa [projectPeriodicTile, hmsosRgSixClassTranslatePlanarEdge,
          canonicalTileTranslation, translateHex, quotientHex, hb,
          QuotientAddGroup.mk_add]
    · exact edgeOrientation_translateSurfaceEdge (sortingTranslation t) a b

theorem hmsosRgSixClass_sym2Map_injective {α β : Type*}
    (f : α → β) (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b hab
  induction a using Sym2.ind with
  | _ x y =>
    induction b using Sym2.ind with
    | _ z w =>
      simp only [Sym2.map_mk] at hab
      rcases Sym2.eq_iff.mp hab with h | h
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hf h.1, hf h.2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hf h.1, hf h.2⟩)

/-- Each orientation graph edge is preserved by quotient translation, even
when a short torus identifies two indexed neighbors. -/
theorem hmsosRgSixClass_orientationEdge_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (o : Fin 3)
    (e : Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    e ∈ (periodicOrientationGraph (diagonalLattice n Θ₁ Θ₂) o).edgeSet ↔
      Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t) e ∈
        (periodicOrientationGraph (diagonalLattice n Θ₁ Θ₂) o).edgeSet := by
  induction e using Sym2.ind with
  | _ v w =>
    simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, periodicOrientationGraph]
    rw [canonicalVertexTranslation_neighbor]
    constructor
    · intro h
      simpa using congrArg (canonicalVertexTranslation n Θ₁ Θ₂ t) h
    · intro h
      have hh : canonicalVertexTranslation n Θ₁ Θ₂ t w =
          canonicalVertexTranslation n Θ₁ Θ₂ t (quotientNeighbor
            (diagonalLattice n Θ₁ Θ₂) v o) := by
        simpa using h
      exact (hmsosRgSixClass_canonicalVertex_bijective n Θ₁ Θ₂ t).1 hh

/-- The orientation-selected edge sets commute with torus translation. -/
theorem hmsosRgSixClass_periodicOrientedTiles_translate
    (n Θ₁ Θ₂ : ℕ+) (t : HexCoord) (o : Fin 3)
    (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    periodicOrientedTiles o (P.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))) =
      (periodicOrientedTiles o P).image
        (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) := by
  classical
  ext e
  simp only [periodicOrientedTiles, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, horient⟩
    exact ⟨e₀, ⟨he₀, (hmsosRgSixClass_orientationEdge_translate n Θ₁ Θ₂ t o e₀).mpr horient⟩, rfl⟩
  · rintro ⟨e₀, ⟨he₀, horient⟩, rfl⟩
    exact ⟨⟨e₀, he₀, rfl⟩,
      (hmsosRgSixClass_orientationEdge_translate n Θ₁ Θ₂ t o e₀).mp horient⟩

/-- Translate every field of a six-class presentation. The class labels and
their exceptional-orientation budgets stay fixed; all geometry moves by the
same torus translation. -/
def hmsosRgSixClassTranslatePresentation
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (t : HexCoord) :
    PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s
      (canonicalVertexTranslation n Θ₁ Θ₂ t root) := by
  classical
  let shift := sortingTranslation t
  let transEdge := hmsosRgSixClassTranslatePlanarEdge shift
  let transVertex := canonicalVertexTranslation n Θ₁ Θ₂ t
  let transPoint := hmsosRgSixClassTranslateTorusPoint n Θ₁ Θ₂ t
  let transMatching := hmsosRgSixClassTranslateMatching p.periodic shift
  let transTiling := Set.image transEdge p.tiling
  let translateSub (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
    canonicalPatternTranslation t (p.physicalSubpattern S)
  let decodeSub (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
    periodicTilePattern n Θ₁ Θ₂ (translateSub S)
  have hS_classes (i : Fin 6) : p.classes i ⊆ p.tiles := p.subsets.1 i
  have hS_remainder : p.remainder ⊆ p.tiles := p.subsets.2
  have hdecodeTiles : decodeSub p.tiles = p.tiles.image (Sym2.map transVertex) := by
    dsimp [decodeSub, translateSub]
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _)]
  have hdecodeClass (i : Fin 6) :
      decodeSub (p.classes i) = (p.classes i).image (Sym2.map transVertex) := by
    dsimp [decodeSub, translateSub]
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern (p.classes i) (hS_classes i)]
  have hdecodeRemainder :
      decodeSub p.remainder = p.remainder.image (Sym2.map transVertex) := by
    dsimp [decodeSub, translateSub]
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.remainder hS_remainder]
  have hsubset (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
      (hS : S ⊆ p.tiles) :
      (translateSub S : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' transTiling := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨a, ha, hqeq⟩ := p.physicalSubpattern_subset_tiling S hq₀
    refine ⟨transEdge a, Set.mem_image_of_mem _ ha, ?_⟩
    dsimp [transEdge, shift]
    rw [hmsosRgSixClass_projectPeriodicTile_translate]
    rw [hqeq]
  have htransAgreement : ∀ e ∈ transTiling,
      transMatching.val e.1 = edgeOrientation e.1 e.2 := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := (Set.mem_image _ _ _).mp he
    apply (hmsosRgSixClassTranslateMatching_agreement p.periodic shift
      (transEdge e₀)).2
    have hback (v : HexVertex) : translateHex (-shift) (translateHex shift v) = v := by
      ext <;> simp [translateHex] <;> abel
    change p.periodic.val (translateHex (-shift) (translateHex shift e₀.1)) =
      edgeOrientation (translateHex (-shift) (translateHex shift e₀.1))
        (translateHex (-shift) (translateHex shift e₀.2))
    rw [hback, hback]
    exact p.agreement e₀ he₀
  have htransPerfect : IsPerfectHoneycombMatching transTiling := by
    exact hmsosRgSixClass_perfect_translate p.tiling p.perfect shift
  have htransTilesMatching : TorusPatterns.IsLozengeMatching (decodeSub p.tiles) :=
    periodicTilePattern_matching n Θ₁ Θ₂ transTiling htransPerfect transMatching
      htransAgreement (translateSub p.tiles) (hsubset p.tiles (Finset.Subset.refl _))
  have hconnPhysical :
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ (p.physicalSubpattern p.tiles) : Set _)).Connected := by
    rw [← periodicTilePattern_support,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _)]
    exact p.connected
  have htransConnected :
      ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport (decodeSub p.tiles) : Set _)).Connected := by
    rw [periodicTilePattern_support]
    exact canonicalPatternTranslation_connected t (p.physicalSubpattern p.tiles) hconnPhysical
  have htransRoot : canonicalVertexTranslation n Θ₁ Θ₂ t root ∈
      TorusPatterns.lozengePatternSupport (decodeSub p.tiles) := by
    rw [hmsosRgSixClass_periodicTilePattern_support_translate
      p p.tiles (Finset.Subset.refl _) t]
    exact Finset.mem_image.mpr ⟨root, p.rooted, rfl⟩
  have htransSize : (decodeSub p.tiles).card = s := by
    calc
      (decodeSub p.tiles).card = (translateSub p.tiles).card := by
        exact periodicTilePattern_card n Θ₁ Θ₂ transTiling htransPerfect transMatching
          htransAgreement (translateSub p.tiles) (hsubset p.tiles (Finset.Subset.refl _))
      _ = (p.physicalSubpattern p.tiles).card := by
        simp [translateSub, canonicalPatternTranslation]
      _ = p.tiles.card := p.physicalSubpattern_card p.tiles (Finset.Subset.refl _)
      _ = s := p.size_eq
  have hclosureOpen (i : Fin 6) : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      flatTorusBallUnion n Θ₁ Θ₂ (p.centers i : Set _) R) :=
    hmsosRgSixClass_ballUnionPreimage_open n Θ₁ Θ₂ (p.centers i : Set _) R
  have hclosureOpen' (i : Fin 6) : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      (Set.image transPoint
        (flatTorusBallUnion n Θ₁ Θ₂ (p.centers i : Set _) R))) := by
    rw [← hmsosRgSixClass_flatTorusBallUnion_translate n Θ₁ Θ₂ t (p.centers i) R]
    exact hmsosRgSixClass_ballUnionPreimage_open n Θ₁ Θ₂
      ((p.centers i).image transPoint : Set _) R
  have htransClosure (i : Fin 6) :
      TorusPatterns.lozengePatternSupport (decodeSub (p.classes i)) =
        quotientTilingClosureSupport n Θ₁ Θ₂ transTiling
          (flatTorusBallUnion n Θ₁ Θ₂ ((p.centers i).image transPoint : Set _) R) := by
    ext v
    rw [hmsosRgSixClass_periodicTilePattern_support_translate p
      (p.classes i) (hS_classes i) t, p.closure_eq i]
    let oldBall := flatTorusBallUnion n Θ₁ Θ₂ (p.centers i : Set _) R
    have hclosure := hmsosRgSixClass_quotientClosure_translate n Θ₁ Θ₂ t
      p.tiling oldBall (hclosureOpen i) (hclosureOpen' i) v
    have hball : flatTorusBallUnion n Θ₁ Θ₂
        ((p.centers i).image transPoint : Set _) R = Set.image transPoint oldBall :=
      hmsosRgSixClass_flatTorusBallUnion_translate n Θ₁ Θ₂ t (p.centers i) R
    have hclosure' : v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ transTiling
        (flatTorusBallUnion n Θ₁ Θ₂ ((p.centers i).image transPoint : Set _) R) ↔
        ∃ a ∈ quotientTilingClosureSupport n Θ₁ Θ₂ p.tiling oldBall,
          transVertex a = v := by
      rw [hball]
      simpa [transTiling, transVertex, hmsosRgSixClassTranslateQuotientVertex] using hclosure
    constructor
    · intro hv
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hv
      exact hclosure'.mpr ⟨a, ha, hav⟩
    · intro hv
      obtain ⟨a, ha, hav⟩ := hclosure'.mp hv
      exact Finset.mem_image.mpr ⟨a, ha, hav⟩
  have hclassSize (i : Fin 6) :
      (periodicOrientedTiles (p.orientations i) (decodeSub (p.classes i))).card =
        (periodicOrientedTiles (p.orientations i) (p.classes i)).card := by
    rw [hdecodeClass, hmsosRgSixClass_periodicOrientedTiles_translate]
    exact Finset.card_image_of_injective _
      (hmsosRgSixClass_sym2Map_injective _
        (hmsosRgSixClass_canonicalVertex_bijective n Θ₁ Θ₂ t).1)
  have hremSize : (decodeSub p.remainder).card = p.remainder.card := by
    rw [hdecodeRemainder]
    exact Finset.card_image_of_injective _
      (hmsosRgSixClass_sym2Map_injective _
        (hmsosRgSixClass_canonicalVertex_bijective n Θ₁ Θ₂ t).1)
  refine {
    tiles := decodeSub p.tiles
    classes := fun i => decodeSub (p.classes i)
    remainder := decodeSub p.remainder
    orientations := p.orientations
    matching := htransTilesMatching
    size_eq := htransSize
    union_eq := ?_
    tiling := transTiling
    perfect := htransPerfect
    periodic := transMatching
    agreement := htransAgreement
    centers := fun i => (p.centers i).image transPoint
    subset_tiling := ?_
    connected := htransConnected
    rooted := htransRoot
    closure_eq := htransClosure
    remainder_le := ?_
    exceptional_le := ?_ }
  · rw [hdecodeTiles, hdecodeRemainder]
    simp only [hdecodeClass]
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp he
      rw [p.union_eq] at ha
      rcases Finset.mem_union.mp ha with hclass | hrem
      · obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp hclass
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, hai, hae⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, hrem, hae⟩)
    · intro he
      rcases Finset.mem_union.mp he with hclass | hrem
      · obtain ⟨i, _, himage⟩ := Finset.mem_biUnion.mp hclass
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp himage
        apply Finset.mem_image.mpr
        refine ⟨a, ?_, hae⟩
        rw [p.union_eq]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, ha⟩)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hrem
        apply Finset.mem_image.mpr
        refine ⟨a, ?_, hae⟩
        rw [p.union_eq]
        exact Finset.mem_union_right _ ha
  · letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
      TiltedIsing.Impl.Lozenge.geometryPeriodicTilesQuotientDecidableEq
    intro e he
    change e ∈ periodicTilePattern n Θ₁ Θ₂ (translateSub p.tiles) at he
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp he
    have hqproj : q ∈ projectPeriodicTile n Θ₁ Θ₂ '' transTiling :=
      hsubset p.tiles (Finset.Subset.refl _) hq
    obtain ⟨a, ha, hproj⟩ := hqproj
    refine ⟨a, ha, ?_⟩
    calc
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(a.1, a.2) =
          periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ a) :=
        (periodicTileEdge_project n Θ₁ Θ₂ a (htransPerfect.1 a ha)).symm
      _ = periodicTileEdge n Θ₁ Θ₂ q := congrArg (periodicTileEdge n Θ₁ Θ₂) hproj
      _ = e := heq
  · rw [hremSize]
    exact p.remainder_le
  · have hsum :
        (∑ i, ((periodicOrientedTiles (p.orientations i)
          (decodeSub (p.classes i))).card : ℝ)) =
        (∑ i, ((periodicOrientedTiles (p.orientations i) (p.classes i)).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact_mod_cast hclassSize i
    rw [hsum]
    exact p.exceptional_le

private theorem hmsosRgSixClassPresentation_tiles_cast
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (h : s = s') (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (h ▸ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s' root).tiles = p.tiles := by
  cases h
  rfl

/-- Translating a physical marked witness preserves its exact six-class
membership, carrying its root, tiling, and six ball centers together
(§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem markedWitnessFamily_sym2MapTranslation
    (C β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hW : W ∈ markedWitnessFamily C β n Θ₁ Θ₂) (t : HexCoord) :
    W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) ∈
      markedWitnessFamily C β n Θ₁ Θ₂ := by
  classical
  obtain ⟨hsize, root, p, hp⟩ := hW
  let p' := hmsosRgSixClassTranslatePresentation p t
  have hpTiles : p'.tiles =
      W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) := by
    change periodicTilePattern n Θ₁ Θ₂
      (canonicalPatternTranslation t (p.physicalSubpattern p.tiles)) = _
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _), hp]
  have hs : p.tiles.card =
      (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card := by
    calc
      p.tiles.card = W.card := congrArg Finset.card hp
      _ = p'.tiles.card := p'.size_eq.symm
      _ = (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card :=
        congrArg Finset.card hpTiles
  have hs' : W.card =
      (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card := by
    calc
      W.card = p'.tiles.card := p'.size_eq.symm
      _ = (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card :=
        congrArg Finset.card hpTiles
  let p'' : PeriodicSixUnionPresentation n Θ₁ Θ₂
      (historyRadius β)
      (C * (historyThinThreshold β + historyLength β / historyBudget β))
      (C * historyRadius β ^ 2 / historyLength β)
      (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card
      (canonicalVertexTranslation n Θ₁ Θ₂ t root) := hs' ▸ p'
  have hp'' : p''.tiles =
      W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) := by
    rw [hmsosRgSixClassPresentation_tiles_cast hs' p']
    exact hpTiles
  change historyBudget β ≤
      (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card ∧
    ∃ root' : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      ∃ p''' : PeriodicSixUnionPresentation n Θ₁ Θ₂
        (historyRadius β)
        (C * (historyThinThreshold β + historyLength β / historyBudget β))
        (C * historyRadius β ^ 2 / historyLength β)
        (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card root',
      p'''.tiles =
      W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))
  refine ⟨?_, ⟨canonicalVertexTranslation n Θ₁ Θ₂ t root, p'', hp''⟩⟩
  calc
    historyBudget β ≤ W.card := hsize
    _ = (W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))).card := by
      have hcard := Finset.card_image_of_injective W
        (hmsosRgSixClass_sym2Map_injective (canonicalVertexTranslation n Θ₁ Θ₂ t)
          (by
            change Function.Injective
              (hmsosRgSixClassTranslateQuotientVertex n Θ₁ Θ₂ t)
            exact (hmsosRgSixClass_canonicalVertex_bijective n Θ₁ Θ₂ t).1))
      exact_mod_cast hcard.symm

/-- The duplicate-free generic carrier of source six-class witnesses is
translation covariant (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem hmsosRgSixClassWitnessFamily_translation_covariant
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P Q : RGTorusPattern T) (hPQ : rgTorusTranslationRelated T P Q) :
    (P ∈ hmsosRgSixClassWitnessFamily K hK β T hT ↔
      Q ∈ hmsosRgSixClassWitnessFamily K hK β T hT) := by
  classical
  let periods := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  obtain ⟨t, ht⟩ := hmsosRgPattern_translation T periods.1 periods.2.1
    periods.2.2 hL P Q hPQ
  have hdecode : periodicTilePattern periods.1 periods.2.1 periods.2.2
      (hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL Q.1) =
      (periodicTilePattern periods.1 periods.2.1 periods.2.2
        (hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL P.1)).image
        (Sym2.map (canonicalVertexTranslation periods.1 periods.2.1 periods.2.2 t)) := by
    rw [ht, hmsosRgSixClass_periodicTilePattern_translate]
  constructor
  · intro hP
    have hsource := (mem_hmsosRgSixClassWitnessFamily K hK β T hT P).mp hP
    have htranslated := markedWitnessFamily_sym2MapTranslation
      hmsosRgSixClassConstant β periods.1 periods.2.1 periods.2.2
      (periodicTilePattern periods.1 periods.2.1 periods.2.2
        (hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL P.1)) hsource t
    rw [← hdecode] at htranslated
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT Q).mpr htranslated
  · intro hQ
    have hsource := (mem_hmsosRgSixClassWitnessFamily K hK β T hT Q).mp hQ
    have htranslated := markedWitnessFamily_sym2MapTranslation
      hmsosRgSixClassConstant β periods.1 periods.2.1 periods.2.2
      (periodicTilePattern periods.1 periods.2.1 periods.2.2
        (hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL Q.1)) hsource (-t)
    have hpatBack : canonicalPatternTranslation (-t)
        (hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL Q.1) =
        hmsosRgPattern T periods.1 periods.2.1 periods.2.2 hL P.1 := by
      rw [ht, canonicalPatternTranslation_inverse]
    have hdouble := congrArg
      (periodicTilePattern periods.1 periods.2.1 periods.2.2) hpatBack
    rw [hmsosRgSixClass_periodicTilePattern_translate] at hdouble
    rw [hdouble] at htranslated
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT P).mpr htranslated

end
end TiltedIsing.Impl.RG

end
