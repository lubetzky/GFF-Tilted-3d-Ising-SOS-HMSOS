-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusStabilizer
public import TiltedIsing.Impl.RG.PeriodicLocalityOutputGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching

/-! # Finite lifts have trivial period stabilizer

The canonical Interface extension uses the period stabilizer of one
connected planar lift (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). A finite
lift cannot be invariant under a nonzero lattice translation; this is the
geometric fact used after the SOS small-pattern embedding supplies the
finite lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge

/-- A finite nonempty set of hexagons has no nonzero diagonal translation
stabilizer. -/
theorem finiteHexSet_translation_eq_zero (S : Set HexVertex) (hS : S.Finite)
    (hSne : S.Nonempty) (t : HexCoord)
    (ht : ∀ v, translateHex t v ∈ S ↔ v ∈ S) : t = 0 := by
  classical
  let F := hS.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨v, hv⟩ := hSne
    exact ⟨v, hS.mem_toFinset.mpr hv⟩
  have himage : F.image (translateHex t) = F := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hS.mem_toFinset.mpr ((ht u).2 (hS.mem_toFinset.mp hu))
    · intro hv
      refine ⟨translateHex (-t) v, ?_, ?_⟩
      · apply hS.mem_toFinset.mpr
        have hvS := hS.mem_toFinset.mp hv
        have hback : translateHex t (translateHex (-t) v) = v := by
          ext <;> simp [translateHex] <;> abel
        have htu : translateHex t (translateHex (-t) v) ∈ S := by
          simpa [hback] using hvS
        exact (ht (translateHex (-t) v)).1 htu
      · ext <;> simp [translateHex] <;> abel
  have hinj : Function.Injective (translateHex t) := translateHex_injective t
  have hsum := congrArg (fun T : Finset HexVertex => ∑ v ∈ T, (v.1.1 : ℤ)) himage
  rw [Finset.sum_image (fun _ _ _ _ heq => hinj heq)] at hsum
  have hsumX : (∑ v ∈ F, (v.1.1 : ℤ)) + (F.card : ℤ) * t.1 =
      ∑ v ∈ F, (v.1.1 : ℤ) := by
    simpa [translateHex, Finset.sum_add_distrib, nsmul_eq_mul, mul_comm] using hsum
  have hcard : 0 < (F.card : ℤ) := by
    exact_mod_cast (Finset.card_pos.mpr hFne)
  have htx : t.1 = 0 := by nlinarith
  have hsumY := congrArg (fun T : Finset HexVertex => ∑ v ∈ T, (v.1.2 : ℤ)) himage
  rw [Finset.sum_image (fun _ _ _ _ heq => hinj heq)] at hsumY
  have hsumY' : (∑ v ∈ F, (v.1.2 : ℤ)) + (F.card : ℤ) * t.2 =
      ∑ v ∈ F, (v.1.2 : ℤ) := by
    simpa [translateHex, Finset.sum_add_distrib, nsmul_eq_mul, mul_comm] using hsumY
  have hty : t.2 = 0 := by nlinarith
  ext <;> assumption

/-- If one connected lift is finite, its period stabilizer is trivial.
The component is nonempty because it contains its selected root. -/
theorem TorusPartialMatching.componentStabilizer_eq_bot_of_finite
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L)
    (root : P.liftSupport) (hfinite : (P.liftComponent root).Finite) :
    P.componentStabilizer root = ⊥ := by
  apply AddSubgroup.ext
  intro t
  constructor
  · intro ht
    have hroot : root.val ∈ P.liftComponent root :=
      ⟨root.property, SimpleGraph.Reachable.refl _⟩
    have hnonempty : (P.liftComponent root).Nonempty := ⟨root.val, hroot⟩
    have hzero := finiteHexSet_translation_eq_zero (P.liftComponent root)
      hfinite hnonempty t.val (by
        intro v
        exact ht v)
    exact Subtype.ext hzero
  · intro ht
    have hval : t.val = 0 := congrArg Subtype.val ht
    have htzero : t = 0 := Subtype.ext hval
    rw [htzero]
    simp [TorusPartialMatching.componentStabilizer]

/-- A finite connected planar lift in the Interface pattern class has no
nonzero diagonal period stabilizer. The theorem applies directly to the
finite lift produced by `interfaceInput_smallPatternEmbedding`; it is the
finite-support form of the Interface small-pattern stabilizer assertion
(Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceInput_embeddedPattern_translation_eq_zero
    (P : TiltedIsing.Impl.Sos.SosPlanarHistoryPattern) (t : HexCoord)
    (hP : translatedPattern t P.tiles = P.tiles) :
    t = 0 := by
  have htranslated : translatedPattern t P.tiles =
      P.tiles.image (fun e => (translateHex t e.1, translateHex t e.2)) := by
    simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image]
    rfl
  have hsupportImage :
      (triangleSupport P.tiles).image (translateHex t) = triangleSupport P.tiles := by
    rw [← TiltedIsing.Impl.RG.triangleSupport_image_endpoints,
      ← htranslated, hP]
  have hfinite : (triangleSupport P.tiles : Set HexVertex).Finite :=
    Finset.finite_toSet _
  have hne : (triangleSupport P.tiles : Set HexVertex).Nonempty := by
    obtain ⟨v, hv⟩ := P.connected.nonempty
    exact ⟨v, hv⟩
  apply finiteHexSet_translation_eq_zero (triangleSupport P.tiles : Set HexVertex)
    hfinite hne t
  intro v
  constructor
  · intro hv
    have hi : translateHex t v ∈ (triangleSupport P.tiles).image (translateHex t) := by
      rw [hsupportImage]
      exact hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hi
    have huv' : u = v := translateHex_injective t huv
    simpa [huv'] using hu
  · intro hv
    have hi : translateHex t v ∈ (triangleSupport P.tiles).image (translateHex t) :=
      Finset.mem_image.mpr ⟨v, hv, rfl⟩
    rw [hsupportImage] at hi
    exact hi

end TiltedIsing.Impl.Interface
end

/-!
## Interface small-pattern stabilizer

### `finiteHexSet_translation_eq_zero`

```lean
theorem finiteHexSet_translation_eq_zero (S: Set HexVertex) (hS: S.Finite)
 (hSne: S.Nonempty) (t: HexCoord)
 (ht: ∀ v, translateHex t v ∈ S ↔ v ∈ S): t = 0
```

* `S` is the actual connected lifted support; `hS` is its finiteness and `hSne` its root-bearing nonemptiness.
* `t` is a diagonal lattice translation, and `ht` is invariance of the entire support.
* The conclusion rules out every nonzero period translation.

### `TorusPartialMatching.componentStabilizer_eq_bot_of_finite`

```lean
theorem TorusPartialMatching.componentStabilizer_eq_bot_of_finite
 {L: AddSubgroup HexCoord} (P: TorusPartialMatching L)
 (root: P.liftSupport) (hfinite: (P.liftComponent root).Finite):
 P.componentStabilizer root = ⊥
```

* `P, root` are the source partial matching and a root in its full lifted support.
* `hfinite` is the finite planar-lift property supplied by small-pattern embedding.
* The conclusion is the trivial-stabilizer premise consumed by the planar label transport.
-/
