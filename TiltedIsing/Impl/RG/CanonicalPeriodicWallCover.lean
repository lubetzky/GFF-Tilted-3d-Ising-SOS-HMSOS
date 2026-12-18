-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicTubes

/-! # Reading the periodic witness using any wall representative

See the proof of Proposition 3.10 [`prop:periodic-witness`]; §4.1.1 [`sec:canonical-extension`]. This removes the arbitrary chosen
quotient representative from the witness membership formula. Period
changes preserve the complete wall length and the whole projected tube.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalWallCoverSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalWallCoverTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The witness wall test can use any covering-lattice representative,
with both quotient endpoints in the footprint neighborhood. -/
theorem mem_periodicFootprintWitness_iff_coverWall {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R)
    (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ periodicFootprintWitness φ D L R hR ↔
      t ∈ periodicFootprintPattern φ D ∨
      ∃ (x : Square) (d : Fin 2),
        QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D ∧
        QuotientAddGroup.mk (sortingNeighbor x d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D ∧
        L ≤ ((φ.wallRow x d).length : ℝ) ∧
        t ∈ projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) (φ.wallRow x d) R := by
  rw [mem_periodicFootprintWitness_iff_wallTube]
  constructor
  · rintro (ht | ⟨q,hq,d,ha,hl,ht⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨footprintSquareLift q,d,by simpa only [footprintSquareLift_mk] using hq,
        ha,hl,ht⟩
  · rintro (ht | ⟨x,d,hx,hn,hl,ht⟩)
    · exact Or.inl ht
    · obtain ⟨hlen,htube⟩ := periodicWallRow_lift_data φ x d R
      refine Or.inr ⟨QuotientAddGroup.mk x,hx,d,?_,?_,?_⟩
      · rw [footprintWallActive_quotient]
        simpa only [sortingNeighbor,QuotientAddGroup.mk_add] using hn
      · rwa [hlen]
      · rwa [htube]

end
end TiltedIsing.Impl.RG
