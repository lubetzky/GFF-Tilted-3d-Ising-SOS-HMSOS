-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstCommonBulk
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarTranslation
import TiltedIsing.Impl.RG.HmsosRgCovariance
import TiltedIsing.Impl.RG.PeriodicLocalityLiftConfinement

/-! # Translation of the canonical lift-first small-pattern branch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

private theorem diagonalDistance_translate (x y : DiagonalPoint) (u : HexCoord) :
    periodDistance true (x + realHex u) (y + realHex u) = periodDistance true x y := by
  simp [periodDistance, triangularDistanceSq, Prod.add_def]

private theorem tile_eq_of_blackVertex_and_projection (x y : HexVertex × HexVertex)
    (hX : honeycomb.Adj x.1 x.2) (hY : honeycomb.Adj y.1 y.2)
    (h : x.1 = y.1) (he : projectPeriodicTile n a b x = projectPeriodicTile n a b y) : x = y := by
  have hi : edgeOrientation x.1 x.2 = edgeOrientation y.1 y.2 := congrArg Prod.snd he
  apply Prod.ext h
  calc
    x.2 = lozengeNeighbor x.1 (edgeOrientation x.1 x.2) := (lozengeNeighbor_edgeOrientation hX).symm
    _ = lozengeNeighbor y.1 (edgeOrientation y.1 y.2) := congrArg₂ lozengeNeighbor h hi
    _ = y.2 := lozengeNeighbor_edgeOrientation hY

private theorem geometricLift_translate_charts
    (W : Finset (PeriodicTile n a b)) (hW : W.Nonempty)
    (t : HexCoord) (o o' : DiagonalPoint) (r : ℝ) (hr : 12 * r < (n : ℕ))
    (hproj : (rgGeometricLift W o r).image (projectPeriodicTile n a b) = W)
    (hproj' : (rgGeometricLift (canonicalPatternTranslation t W) o' r).image
      (projectPeriodicTile n a b) = canonicalPatternTranslation t W) :
    ∃ d : HexCoord, rgGeometricLift (canonicalPatternTranslation t W) o' r =
      translatedPattern d (rgGeometricLift W o r) := by
  let F := rgGeometricLift W o r
  let F' := rgGeometricLift (canonicalPatternTranslation t W) o' r
  let e := canonicalTileTranslation n a b t
  let v := sortingTranslation t
  obtain ⟨w, hw⟩ := hW
  have hw₁ : w ∈ F.image (projectPeriodicTile n a b) := hproj.symm ▸ hw
  have hw₂ : e w ∈ F'.image (projectPeriodicTile n a b) :=
    hproj'.symm ▸ Finset.mem_map_of_mem e.toEmbedding hw
  obtain ⟨x, hx, hxt⟩ := Finset.mem_image.mp hw₁
  obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp hw₂
  have hx_read := (mem_rgGeometricLift W o r x).mp hx
  have hy_read := (mem_rgGeometricLift (canonicalPatternTranslation t W) o' r y).mp hy
  let d := y.1.1 - x.1.1
  have hd : translateHex d x.1 = y.1 := by
    apply Prod.ext
    · change x.1.1 + (y.1.1 - x.1.1) = y.1.1
      abel
    · exact hx_read.2.2.2.1.trans hy_read.2.2.2.1.symm
  have hpres : projectPeriodicTile n a b (translatedEdge v x) = projectPeriodicTile n a b y :=
    (physicalProjection_translate t x).trans ((congrArg e hxt).trans hyt.symm)
  have hper : d - v ∈ Λ := by
    have h := congrArg Prod.fst hpres.symm
    have hq : quotientHex Λ y.1 = quotientHex Λ (translateHex v x.1) := by
      simpa only [projectPeriodicTile, hx_read.2.2.2.1, hy_read.2.2.2.1,
        translatedEdge, translateHex, ite_true] using h
    have hp := ((quotientHex_eq_iff Λ _ _).mp hq).1
    change y.1.1 - (x.1.1 + v) ∈ Λ at hp
    rwa [show d - v = y.1.1 - (x.1.1 + v) by dsimp [d]; abel]
  have proj (g : HexVertex × HexVertex) (hg : g.1.2 = true) :
      projectPeriodicTile n a b (translatedEdge d g) = e (projectPeriodicTile n a b g) := by
    have h : translatedEdge d g = translatedEdge (d - v) (translatedEdge v g) := by
      apply Prod.ext <;> apply Prod.ext
      · change g.1.1 + d = g.1.1 + v + (d - v)
        abel
      · rfl
      · change g.2.1 + d = g.2.1 + v + (d - v)
        abel
      · rfl
    have hg' : (translatedEdge v g).1.2 = true := hg
    rw [h]
    exact (projectPeriodicTile_translate_period (d - v) hper _ hg').trans (physicalProjection_translate t g)
  have distance (a b c : DiagonalPoint) (ha : periodDistance true a c ≤ r)
      (hb : periodDistance true b c ≤ r) : periodDistance true a b ≤ 2 * r := by
    have he : periodDistance true c b = periodDistance true b c := by
      simpa only [periodDistance_eq_orthonormal_dist] using
        (dist_comm (diagonalEuclideanEquiv c) (diagonalEuclideanEquiv b))
    linarith [periodDistance_diagonal_triangle a c b]
  have align (g : HexVertex × HexVertex) (hg : g ∈ F) (f' : HexVertex × HexVertex) (hf' : f' ∈ F')
      (hf : projectPeriodicTile n a b (translatedEdge d g) = projectPeriodicTile n a b f') :
      translatedEdge d g = f' := by
    have h₀ := (mem_rgGeometricLift W o r g).mp hg
    have h₁ := (mem_rgGeometricLift (canonicalPatternTranslation t W) o' r f').mp hf'
    have d₀ : periodDistance true (triangleCenter (translateHex d g.1)) (triangleCenter y.1) ≤ 2 * r := by
      rw [← hd, triangleCenter_translateHex, triangleCenter_translateHex, diagonalDistance_translate]
      exact distance (triangleCenter g.1) (triangleCenter x.1) o h₀.1 hx_read.1
    have d₁ : periodDistance true (triangleCenter f'.1) (triangleCenter y.1) ≤ 2 * r :=
      distance (triangleCenter f'.1) (triangleCenter y.1) o' h₁.1 hy_read.1
    have he : quotientHex Λ (translateHex d g.1) = quotientHex Λ f'.1 := by
      have eq := congrArg Prod.fst hf
      simpa only [projectPeriodicTile, h₀.2.2.2.1, h₁.2.2.2.1,
        translatedEdge, translateHex, ite_true] using eq
    have hlead := quotientHex_injOn_centerBall (triangleCenter y.1) (2 * r) (by linarith) d₀ d₁ he
    exact tile_eq_of_blackVertex_and_projection _ _ (honeycomb_translate_adj d h₀.2.2.1) h₁.2.2.1 hlead hf
  refine ⟨d, ?_⟩
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have hp' : projectPeriodicTile n a b p ∈ canonicalPatternTranslation t W :=
      ((mem_rgGeometricLift (canonicalPatternTranslation t W) o' r p).mp hp).2.2.2.2
    obtain ⟨q, hq, hq'⟩ := Finset.mem_map.mp hp'
    obtain ⟨g, hg, hgt⟩ := Finset.mem_image.mp (hproj.symm ▸ hq)
    have hg' := ((mem_rgGeometricLift W o r g).mp hg).2.2.2.1
    exact Finset.mem_map.mpr ⟨g, hg, align g hg p hp
      ((proj g hg').trans ((congrArg e hgt).trans hq'))⟩
  · rintro hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hp
    have h := (mem_rgGeometricLift W o r g).mp hg
    have hq : e (projectPeriodicTile n a b g) ∈ canonicalPatternTranslation t W :=
      Finset.mem_map_of_mem _ h.2.2.2.2
    obtain ⟨q, hq', hqt⟩ := Finset.mem_image.mp (hproj'.symm ▸ hq)
    have he := align g hg q hq' ((proj g h.2.2.2.1).trans hqt.symm)
    change translatedEdge d g ∈ F'
    rw [he]
    exact hq'

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The canonical Step 4 small-pattern reader is translation invariant for
-- the actual chosen chart, including all planar-only extensions.
theorem interfaceRgTorusCoefficientLiftFirst_translation_of_small {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (hn : 1000 ≤ (n : ℕ)) (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = Λ) (P Q : RGTorusPattern T)
    (h : rgTorusTranslationRelated T P Q)
    (hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val)) :
    interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ P =
      interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ Q := by
  obtain ⟨v, hv⟩ := hmsosRgPattern_translation T n a b hΛ P Q h
  let W := hmsosRgPattern T n a b hΛ P.val
  let W' := hmsosRgPattern T n a b hΛ Q.val
  have hc := hmsosRgPattern_connected T n a b hΛ P
  have hc' := hmsosRgPattern_connected T n a b hΛ Q
  have hb := hmsosRgPattern_black T n a b hΛ P.val
  have hb' := hmsosRgPattern_black T n a b hΛ Q.val
  have hW : W' = canonicalPatternTranslation v W := hv
  have hsmall' : IsSmallCanonicalPattern K hK W' := by
    rw [hW]
    exact (isSmallCanonicalPattern_translation K hK W v).mpr hs
  let c := liftFirst_exists_liftCenter W hb hc
  let c' := liftFirst_exists_liftCenter W' hb' hc'
  let D := periodicLocalityCutoff K hK * (n : ℕ)
  have hr : 12 * (D + 1) < (n : ℕ) := by
    have hnR : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
    have hd : D ≤ (n : ℝ) / 1000 :=
      (mul_le_mul_of_nonneg_right (periodicLocalityCutoff_le K hK) (Nat.cast_nonneg (n : ℕ))).trans_eq (by ring)
    linarith
  have hne : W.Nonempty := by
    by_contra hn'
    have he : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn'
    obtain ⟨q⟩ := hc.nonempty
    have hq : q.val ∈ periodicPatternSupport n a b W := q.property
    simp [he, periodicPatternSupport] at hq
  have im : (rgGeometricLift W c.choose (D + 1)).image (projectPeriodicTile n a b) = W := by
    convert rgGeometricLift_image W hb c.choose D hs c.choose_spec using 1
    ext z
    simp only [Finset.mem_image]
  let o' := c'.choose
  have geom : rgGeometricLift W' o' (D + 1) = rgGeometricLift (canonicalPatternTranslation v W) o' (D + 1) :=
    congrArg (fun Z => rgGeometricLift Z o' (D + 1)) hW
  have im₀ : (rgGeometricLift W' o' (D + 1)).image (projectPeriodicTile n a b) = W' := by
    change (rgGeometricLift W' c'.choose (D + 1)).image (projectPeriodicTile n a b) = W'
    convert rgGeometricLift_image W' hb' c'.choose D hsmall' c'.choose_spec using 1
    ext z
    simp only [Finset.mem_image]
  have im' : (rgGeometricLift (canonicalPatternTranslation v W) o' (D + 1)).image
      (projectPeriodicTile n a b) = canonicalPatternTranslation v W :=
    (congrArg (Finset.image (projectPeriodicTile n a b)) geom.symm).trans
      (im₀.trans hW)
  obtain ⟨d, hd⟩ := geometricLift_translate_charts W hne v c.choose o' (D + 1) hr im im'
  have eP : hmsosRgPlanarEdges (interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs) =
      rgGeometricLift W c.choose (D + 1) := by
    exact hmsosRgPatternOfEdges_edges _ _ _ _ _
  have eQ : hmsosRgPlanarEdges (interfaceRgLiftFirstGeometricLift K hK hn T hΛ Q hsmall') =
      rgGeometricLift W' c'.choose (D + 1) := by
    exact hmsosRgPatternOfEdges_edges _ _ _ _ _
  let A := interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs
  let B := interfaceRgLiftFirstGeometricLift K hK hn T hΛ Q hsmall'
  have hAB : rgPlanarTranslationRelated A B := by
    refine ⟨d, ?_⟩
    rw [← hmsosRgPlanarEdges_coe A, ← hmsosRgPlanarEdges_coe B]
    have he : hmsosRgPlanarEdges B = translatedPattern d (hmsosRgPlanarEdges A) := by
      change hmsosRgPlanarEdges (interfaceRgLiftFirstGeometricLift K hK hn T hΛ Q hsmall') = _
      rw [eQ, eP]
      exact geom.trans hd
    rw [he]
    exact Finset.coe_map _ _
  rw [(interfaceRgLiftFirstGeometricLift_spec K hK hn T hΛ P hs).2.2 U t β hβ L hL R hR,
    (interfaceRgLiftFirstGeometricLift_spec K hK hn T hΛ Q hsmall').2.2 U t β hβ L hL R hR]
  exact interfaceRgPlanarCoefficientLiftFirst_translation U t β L R A B hAB

end
end TiltedIsing.Impl.RG
