-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicWallCover

/-! # Spatial covariance of the deterministic periodic witness

See the proof of Proposition 3.10 [`prop:periodic-witness`]; §3.1.4 [`sec:hmsos-rg-input`]; §4.1.1 [`sec:canonical-extension`]. The witness is read using
all covering representatives of its active complete walls. This avoids
any compatibility assumption on arbitrary representative choices.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalPeriodicWitnessSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalPeriodicWitnessTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Exact membership covariance for the complete tube at any column. -/
theorem periodicWallTube_latticeShift_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (x : Square) (d : Fin 2)
    (R : ℝ) (p : PeriodicTile n Θ₁ Θ₂) :
    canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v) p ∈
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (periodicReferenceSortedShift φ v).spin)
        ((periodicReferenceSortedShift φ v).wallRow x d) R ↔
      p ∈ projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (φ.wallRow (x+(v.1,v.2.1)) d) R := by
  rw [periodicReferenceSortedShift_wallRow,projectedTube_latticeShift]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v)).injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

/-- The full deterministic witness, including the bad-support tubes,
is spatially covariant on every transverse torus. -/
theorem periodicFootprintWitness_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R) :
    periodicFootprintWitness (periodicReferenceSortedShift φ v) (canonicalSupportTranslation v D) L R hR =
      canonicalPatternTranslation (-diagProj v) (periodicFootprintWitness φ D L R hR) := by
  let E := canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v)
  have hm (x : Square) :
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈
        periodicFootprintNeighborhood n Θ₁ Θ₂ (canonicalSupportTranslation v D) ↔
      QuotientAddGroup.mk (x+(v.1,v.2.1)) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    rw [periodicFootprintNeighborhood_latticeShift,mem_canonicalSupportTranslation,
      QuotientAddGroup.mk_add]
  have hn (x : Square) (d : Fin 2) :
      sortingNeighbor (x+(v.1,v.2.1)) d = sortingNeighbor x d+(v.1,v.2.1) := by
    unfold sortingNeighbor
    abel
  have hl (x : Square) (d : Fin 2) :
      ((periodicReferenceSortedShift φ v).wallRow x d).length =
        (φ.wallRow (x+(v.1,v.2.1)) d).length := by
    rw [periodicReferenceSortedShift_wallRow]
    rfl
  ext t
  obtain ⟨p,rfl⟩ := E.surjective t
  have hi (F : Finset (PeriodicTile n Θ₁ Θ₂)) :
      E p ∈ canonicalPatternTranslation (-diagProj v) F ↔ p ∈ F := by
    simp [canonicalPatternTranslation,E]
  rw [hi,mem_periodicFootprintWitness_iff_coverWall,mem_periodicFootprintWitness_iff_coverWall,
    periodicFootprintPattern_latticeShift,hi]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨x,d,hx,hnd,hlen,ht⟩
    refine ⟨x+(v.1,v.2.1),d,(hm x).mp hx,?_,?_,?_⟩
    · rw [hn]
      exact (hm (sortingNeighbor x d)).mp hnd
    · rwa [hl] at hlen
    · exact (periodicWallTube_latticeShift_iff φ v x d R p).mp ht
  · rintro ⟨x,d,hx,hnd,hlen,ht⟩
    let y := x-(v.1,v.2.1)
    have hy : y+(v.1,v.2.1) = x := sub_add_cancel _ _
    refine ⟨y,d,?_,?_,?_,?_⟩
    · apply (hm y).mpr
      rwa [hy]
    · apply (hm (sortingNeighbor y d)).mpr
      rwa [← hn,hy]
    · rwa [hl,hy]
    · apply (periodicWallTube_latticeShift_iff φ v y d R p).mpr
      rwa [hy]

end
end TiltedIsing.Impl.RG
