-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusHistoryTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTorusWindowGas
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching

/-! # Translation of the exact normalized blocks in a torus pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

private theorem quotientShift_neighbor (t : HexCoord) (v : QuotientHexVertex Λ) (i : Fin 3) :
    auxiliaryLiftFirstTorusVertexTranslation t (quotientNeighbor Λ v i) =
      quotientNeighbor Λ (auxiliaryLiftFirstTorusVertexTranslation t v) i := by
  cases hv : v.2 <;> simp [auxiliaryLiftFirstTorusVertexTranslation,
    canonicalVertexTranslation, quotientNeighbor, add_right_comm, hv]

/-- Translate both labelled endpoints of every selected dimer on the torus. -/
def auxiliaryLiftFirstTranslateTorusWindow (t : HexCoord) (P : TorusPartialMatching Λ) :
    TorusPartialMatching Λ where
  labels := P.labels.map
    ((auxiliaryLiftFirstTorusVertexTranslation t).prodCongr (Equiv.refl (Fin 3))).toEmbedding
  unique_label := by
    intro v i j hi hj
    obtain ⟨⟨p, k⟩, hp, hk⟩ := Finset.mem_map.mp hi
    obtain ⟨⟨q, l⟩, hq, hl⟩ := Finset.mem_map.mp hj
    change (auxiliaryLiftFirstTorusVertexTranslation t p, k) = (v, i) at hk
    change (auxiliaryLiftFirstTorusVertexTranslation t q, l) = (v, j) at hl
    have h := (auxiliaryLiftFirstTorusVertexTranslation t).injective
      ((Prod.mk.inj hk).1.trans (Prod.mk.inj hl).1.symm)
    subst q
    exact (Prod.mk.inj hk).2.symm.trans ((P.unique_label p k l hp hq).trans (Prod.mk.inj hl).2)
  paired := by
    intro v i hi
    obtain ⟨⟨p, k⟩, hp, hk⟩ := Finset.mem_map.mp hi
    change (auxiliaryLiftFirstTorusVertexTranslation t p, k) = (v, i) at hk
    rcases Prod.mk.inj hk with ⟨hv, rfl⟩
    exact Finset.mem_map.mpr ⟨(quotientNeighbor Λ p k, k), P.paired p k hp,
      Prod.ext ((quotientShift_neighbor t p k).trans (congrArg (fun x => quotientNeighbor Λ x k) hv)) rfl⟩

private theorem translatedTorusWindow_mem_liftSupport (t : HexCoord)
    (P : TorusPartialMatching Λ) (q : HexVertex) :
    translateHex (sortingTranslation t) q ∈ (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport ↔
      q ∈ P.liftSupport := by
  change (∃ i, (quotientHex Λ (translateHex (sortingTranslation t) q), i) ∈
    (auxiliaryLiftFirstTranslateTorusWindow t P).labels) ↔ ∃ i, (quotientHex Λ q, i) ∈ P.labels
  have ht : quotientHex Λ (translateHex (sortingTranslation t) q) =
      auxiliaryLiftFirstTorusVertexTranslation t (quotientHex Λ q) := by
    exact canonicalVertexTranslation_mk t q
  rw [ht]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨p, j⟩, hp, hp'⟩ := Finset.mem_map.mp hi
    change (auxiliaryLiftFirstTorusVertexTranslation t p, j) =
      (auxiliaryLiftFirstTorusVertexTranslation t (quotientHex Λ q), i) at hp'
    have he := (auxiliaryLiftFirstTorusVertexTranslation t).injective (Prod.mk.inj hp').1
    exact ⟨j, he ▸ hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_map.mpr ⟨(quotientHex Λ q, i), hi, rfl⟩⟩

-- Statement (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Apply the normalized history correspondence to the actual partial matching.
-- It preserves membership in the translated window and the exact block weight.
theorem auxiliaryLiftFirst_torusWindowBlocks_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) (P : TorusPartialMatching Λ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let Q := auxiliaryLiftFirstTranslateTorusWindow t P
    let source := interfaceMatchingSectorOf n a b hn M
    let target := interfaceMatchingSectorOf n a b hn N
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ hp : auxiliaryPeriodMap source = auxiliaryPeriodMap target,
      physicalInterfaceCubeTranslate u (auxiliaryReference source) = auxiliaryReference target ∧
      ∃ E : AuxiliaryLiftFirstTorusWindowBlock hn M P ≃ AuxiliaryLiftFirstTorusWindowBlock hn N Q,
        ∀ B, (E B).val.val.history.interface = physicalInterfaceCubeTranslate u B.val.val.history.interface ∧
          (E B).val.val.history.excess = B.val.val.history.excess ∧
          auxiliaryLiftFirstExpandedFaces (E B).val.val =
            (auxiliaryLiftFirstExpandedFaces B.val.val).map
              (auxiliaryLiftFirst_cylFaceTranslation hp u).toEmbedding := by
  dsimp only
  obtain ⟨u, hu, hp, href, e, he⟩ := auxiliaryLiftFirst_torusNormalizedBlock_translate hn t M
  have contained (B) :
      auxiliaryLiftFirstTriangleWindow B.val ⊆ P.liftSupport ↔
        auxiliaryLiftFirstTriangleWindow (e B).val ⊆ (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport := by
    rw [(he B).2.2.1]
    constructor
    · rintro h _ ⟨q, hq, rfl⟩
      exact (translatedTorusWindow_mem_liftSupport t P q).mpr (h hq)
    · intro h q hq
      exact (translatedTorusWindow_mem_liftSupport t P q).mp (h ⟨q, hq, rfl⟩)
  exact ⟨u, hu, hp, href, e.subtypeEquiv contained,
    fun B => ⟨(he B.val).1, (he B.val).2.1, (he B.val).2.2.2⟩⟩

end
end TiltedIsing.Impl.RG
