-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryConnectivity
public import TiltedIsing.Impl.Lozenge.GeometryEnumeration
public import TiltedIsing.Impl.Lozenge.GeometryDiameter

/-!
# Deterministic geometric stack witnesses

The source construction in the proof of Proposition 3.6 [`prop:stack-witness`] uses all retained rows of the original
cover. The enlargement, its class cores, and its matching are those already proved.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric SimpleGraph

/-- Membership in the actual endpoint support of a lozenge pattern. -/
@[simp] theorem mem_triangleSupport_iff (T : Finset (HexVertex × HexVertex)) (v : HexVertex) :
    v ∈ triangleSupport T ↔ ∃ e ∈ T, v = e.1 ∨ v = e.2 := by
  simp [triangleSupport]

/-- Taking triangle support preserves inclusion of actual patterns. -/
theorem triangleSupport_mono {T W : Finset (HexVertex × HexVertex)} (h : T ⊆ W) :
    triangleSupport T ⊆ triangleSupport W := by
  intro v hv
  obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff T v).mp hv
  exact (mem_triangleSupport_iff W v).mpr ⟨e, h he, hv⟩

/-- Every extracted row is a subpattern of the original cover, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem retainedRow_tiles_subset {ι : Type*} [Fintype ι]
    (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece) (L : ℝ)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (j : ↥(retainedRows pieces L)) : (retainedRow pieces L j).tiles ⊆ T := by
  intro e he
  rw [hcover]
  apply Finset.mem_biUnion.mpr
  refine ⟨j.val, Finset.mem_univ _, ?_⟩
  rwa [retainedRow_piece pieces L j]

/-- The enlargement's actual triangle support is connected, the proof of Proposition 3.6 [`prop:stack-witness`].
The equality hypothesis identifies the finite carrier with the deterministic
construction; no geometric or counting estimate is assumed. -/
theorem stackEnlargement_connected_of_eq {ι : Type*} [Fintype ι]
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T W : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece)
    {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R) (hT : (T : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)))
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (hW : (W : Set _) = stackEnlargement φ T pieces L R) :
    (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected := by
  classical
  have hTW : T ⊆ W := by
    intro e he
    rw [← Finset.mem_coe, hW]
    exact subset_stackEnlargement φ T pieces L hR hT hcover he
  have hVTW : (triangleSupport T : Set HexVertex) ⊆ triangleSupport W :=
    triangleSupport_mono hTW
  obtain ⟨root⟩ := hconn.nonempty
  apply honeycomb.induce_connected_of_patches root.val (hVTW root.property)
  intro v hv
  obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff W v).mp hv
  have heW : e ∈ stackEnlargement φ T pieces L R := by rw [← hW]; exact he
  rcases heW with heU | he₀
  · obtain ⟨j, hej⟩ := Set.mem_iUnion.mp heU
    let J := retainedRow pieces L j
    have hJpos : 0 < J.length := by
      have hlen := retainedRow_length pieces L j
      have : (0 : ℝ) < J.length := lt_of_lt_of_le hL hlen
      exact_mod_cast this
    let U := (straightTube_finite φ hφ J hR).toFinset
    have hU : (U : Set _) = straightTube φ J R := Set.Finite.coe_toFinset _
    have hconnU : (honeycomb.induce (triangleSupport U : Set HexVertex)).Connected :=
      straightTube_connected φ hφ J hJpos hR
    have hUW : U ⊆ W := by
      intro f hf
      rw [← Finset.mem_coe, hW]
      apply Or.inl
      apply Set.mem_iUnion.mpr
      exact ⟨j, by rwa [← hU]⟩
    have hrowT : (J.tiles : Set (HexVertex × HexVertex)) ⊆ (T : Set (HexVertex × HexVertex)) := by
      intro f hf
      exact retainedRow_tiles_subset T pieces L hcover j hf
    have he₀ : J.tile 0 ∈ J.tiles := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hJpos, rfl⟩
    have he₀T : J.tile 0 ∈ T := hrowT he₀
    have he₀U : J.tile 0 ∈ U := by
      rw [← Finset.mem_coe, hU]
      exact J.tiles_subset_straightTube φ (fun f hf => hT (hrowT hf)) hR he₀
    have hmeet : ((triangleSupport T : Set HexVertex) ∩ triangleSupport U).Nonempty :=
      ⟨(J.tile 0).1, (mem_triangleSupport_iff _ _).mpr ⟨_, he₀T, Or.inl rfl⟩,
        (mem_triangleSupport_iff _ _).mpr ⟨_, he₀U, Or.inl rfl⟩⟩
    have hc := honeycomb.induce_union_connected hconn.preconnected hconnU.preconnected hmeet
    have hsub : (triangleSupport T : Set HexVertex) ∪ triangleSupport U ⊆ triangleSupport W := by
      intro w hw
      exact hw.elim (fun hh => hVTW hh) (fun hh => triangleSupport_mono hUW hh)
    have hvU : v ∈ triangleSupport U :=
      (mem_triangleSupport_iff _ _).mpr ⟨e, by rwa [← hU] at hej, hve⟩
    exact ⟨_, hsub, Or.inl root.property, Or.inr hvU,
      hc.preconnected ⟨root.val, Or.inl root.property⟩ ⟨v, Or.inr hvU⟩⟩
  · have heT := (Finset.mem_sdiff.mp he₀).1
    have hvT : v ∈ triangleSupport T := (mem_triangleSupport_iff _ _).mpr ⟨e, heT, hve⟩
    exact ⟨_, hVTW, root.property, hvT, hconn.preconnected root ⟨v, hvT⟩⟩

/-- `prop:stack-witness#tube-union-bounds`, the proof of Proposition 3.6 [`prop:stack-witness`]. The absolute
radius constants depend only on the original cover multiplicity. -/
theorem stackWitness_tubeUnionBounds (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ W : Finset (HexVertex × HexVertex),
        (W : Set _) = stackEnlargement φ T pieces L R ∧
        T ⊆ W ∧ (W : Set _) ⊆ φ ∧
        (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected ∧
        diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
          diam (diagonalEuclidean '' coveredRegion (T : Set _)) + C * R ∧
        (W.card : ℝ) ≤ C * R * T.card := by
  classical
  obtain ⟨C, hC, hb⟩ := stackEnlargement_quantitativeBounds C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hconn hcover hpieces hmult hmass
  obtain ⟨hf, hTW, hWφ, hd, hc⟩ := hb R L B m hR hL hB hm ι φ hφ T pieces hT hcover hpieces hmult hmass
  let W := hf.toFinset
  have hW : (W : Set _) = stackEnlargement φ T pieces L R := hf.coe_toFinset
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos (by linarith))) hL
  refine ⟨W, hW, ?_, ?_, stackEnlargement_connected_of_eq φ hφ T W pieces hLpos hR hT hcover hconn hW, ?_, ?_⟩
  · intro e he
    rw [← Finset.mem_coe, hW]
    exact hTW he
  · rwa [hW]
  · rwa [hW]
  · rw [← hW, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hc
    have hc' : ENNReal.ofReal (W.card : ℝ) ≤ ENNReal.ofReal (C * R * T.card) := by
      simpa only [ENNReal.ofReal_natCast] using hc
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hc'

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness#tube-union-bounds`

```lean
theorem stackWitness_tubeUnionBounds (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ W : Finset (HexVertex × HexVertex),
        (W : Set _) = stackEnlargement φ T pieces L R ∧
        T ⊆ W ∧ (W : Set _) ⊆ φ ∧
        (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected ∧
        diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
          diam (diagonalEuclidean '' coveredRegion (T : Set _)) + C * R ∧
        (W.card : ℝ) ≤ C * R * T.card
```

* Constant scope: `C₀`, `hC₀`, then `∃ C, 0 < C`, before all scales and covers.
* Source scales: `R L B m`, with `2 ≤ R`, `C * R ^ 2 ≤ L`, `C * L ≤ B`, `1 ≤ m`.
* Full-plane tiling and its finite connected pattern: `φ`, matching premise, `T`,
  `(T : Set _) ⊆ φ`, and connected induced triangle support.
* Given cover: `pieces`, union equality, piece-count and tile-multiplicity premises.
* Mass hypothesis: `B * m ≤ T.card`.
* Deterministic construction: `W` and equality with `stackEnlargement`, which uses all retained rows.
* Contains T and remains in the tiling: `T ⊆ W` and `(W : Set _) ⊆ φ`.
* Connectivity: the connected induced honeycomb triangle support of `W`.
* Diameter conclusion: the displayed `diam W ≤ diam T + C * R` in the Υ chart.
* Total-tile conclusion: `(W.card : ℝ) ≤ C * R * T.card`.

-/
