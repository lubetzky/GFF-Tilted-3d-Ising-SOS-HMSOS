-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityChartWeights

/-! # Compatibility of lifted candidate supports

See the proof of Lemma 4.10 [`lem:periodic-locality`]: compatibility is the same in the plane and quotient
inside the common support chart. Periodic compatibility continues to
quantify over all lifts, including those outside the chosen chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance planarCompatibilitySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The full-lift periodic compatibility predicate is exactly separation
of the actual quotient sites. No chart hypothesis is used here. -/
theorem periodicMixedCompatible_image_iff_quotient {n Θ₁ Θ₂ : ℕ+}
    (S T : Finset Square) :
    periodicMixedCompatible
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
      (T.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
    ∀ x ∈ S, ∀ y ∈ T, ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂)
      (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) := by
  constructor
  · intro h x hx y hy hadj
    rcases hadj with he | ⟨a,b,ha,hb,hab⟩
    · apply h x (Finset.mem_image.mpr ⟨x,hx,rfl⟩) x
        (Finset.mem_image.mpr ⟨y,hy,he.symm⟩)
      exact Or.inl rfl
    · apply h a (Finset.mem_image.mpr ⟨x,hx,ha.symm⟩) b
        (Finset.mem_image.mpr ⟨y,hy,hb.symm⟩)
      exact Or.inr hab
  · intro h a ha b hb hab
    obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,hyb⟩ := Finset.mem_image.mp hb
    apply h x hx y hy
    rcases hab with he | hadj
    · exact Or.inl (hxa.trans ((congrArg QuotientAddGroup.mk he).trans hyb.symm))
    · exact Or.inr ⟨a,b,hxa.symm,hyb.symm,hadj⟩

/-- The literal planar incompatibility test and the literal full-lift
periodic compatibility test agree throughout an embedded common chart. -/
theorem periodicMixedCompatible_image_iff {n Θ₁ Θ₂ : ℕ+}
    (U S T : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hS : S ⊆ U) (hT : T ⊆ U) :
    periodicMixedCompatible
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
      (T.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
      ¬ footprintIncompatible S T := by
  rw [periodicMixedCompatible_image_iff_quotient]
  have h := hU.separated_iff S T hS hT
  simpa only [footprintIncompatible, not_exists, not_and] using h

end
end TiltedIsing.Impl.RG

