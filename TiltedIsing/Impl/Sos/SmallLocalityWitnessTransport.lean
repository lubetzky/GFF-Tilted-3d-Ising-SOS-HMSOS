-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesWitnessReindex
public import TiltedIsing.Impl.RG.PeriodicLocalityClosure

/-! # Transporting the deterministic SOS witness

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The retained tube construction is intrinsic to a common
pattern containing it. Only the actual slice cover and the allocated excess
remain to be identified under a history transport; the surrounding tiling
and arbitrary labels of the slice indices do not affect the witness.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance witnessTransportTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The periodic deterministic enlargement is unchanged by replacing the
ambient reference containing the enclosing pattern, including wrapping tubes. -/
theorem sosSmallLocality_periodicEnlargement_ambient {n Θ₁ Θ₂ : ℕ+}
    {ι : Type*} [Fintype ι]
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (p : ι → StackCoverPiece) (L R : ℝ)
    (hcl : periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T p L R ⊆
      (P : Set _)) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T p L R := by
  have htube (j : ↥(retainedRows p L)) :
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) (retainedRow p L j) R =
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) (retainedRow p L j) R := by
    apply TiltedIsing.Impl.RG.projectedTube_eq_of_subset_commonPattern
      φ ψ P hPφ hPψ
    intro e he
    exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨j, he⟩))
  unfold periodicStackEnlargement
  simp only [htube]

/-- A transported actual component has exactly the same selected enlarged pattern once its
base footprint, allocated excess and slice-cover range have been identified. The enclosing
pattern is common to both references; no containment hypothesis on the transported witness
is required (the proof of Lemma 4.13 [`lem:sos-small-locality`]). This is a transport helper, not a locality node. -/
theorem sosSmallLocality_componentPattern_eq_of_transportData
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (D : (historyOverlapGraph k).ConnectedComponent)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hT : sosStackCoverComponentPeriodicTiles h C = sosStackCoverComponentPeriodicTiles k D)
    (hE : sosComponentTotalExcess h C = sosComponentTotalExcess k D)
    (hp : Set.range (sosStackCoverComponentPeriodicPieces h C) =
      Set.range (sosStackCoverComponentPeriodicPieces k D))
    (hQ : (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedComponentPattern S h C = sosEnlargedComponentPattern S k D := by
  by_cases hh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · have hk : ((sosStackCoverComponentPeriodicTiles k D).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess k D := by rwa [← hT, ← hE]
    simpa only [sosEnlargedComponentPattern, dif_pos hh, dif_pos hk] using hT
  · have hk : sosComponentTotalExcess k D <
        ((sosStackCoverComponentPeriodicTiles k D).card : ℝ) / Real.sqrt β := by
      rw [← hT, ← hE]
      exact lt_of_not_ge hh
    have hleft := (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C
      (lt_of_not_ge hh)).construction
    have hright := (sosEnlargedComponentPattern_isWitness_of_lowExcess S k D hk).construction
    apply Finset.coe_injective
    rw [hleft, hright]
    rw [hleft] at hQ
    rw [← hT, ← periodicStackEnlargement_eq_of_pieceRange_eq
      (surfacePlaquetteImage ψ.1) (sosStackCoverComponentPeriodicTiles h C)
      (sosStackCoverComponentPeriodicPieces h C)
      (sosStackCoverComponentPeriodicPieces k D) hp (historyLength β) (historyRadius β)]
    exact (sosSmallLocality_periodicEnlargement_ambient
      (physicalFootprintReference φ hφ) (physicalFootprintReference ψ hψ)
      P _ hPφ hPψ _ _ _ hQ).symm

end
end TiltedIsing.Impl.Sos
end
