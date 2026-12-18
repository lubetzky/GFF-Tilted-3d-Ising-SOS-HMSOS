-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasRowTubeTransport

/-! # Enlargement transport on a common reference pattern -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Matching retained rows by their projected tiles transports the enlargement,
when their tubes stay in a pattern common to the two references. The matching
hypotheses are separate from the choice of cover pieces. -/
theorem interfacePeriodicEnlargement_eq_of_commonPattern_rows
    {n Θ₁ Θ₂ : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (p : ι → StackCoverPiece) (q : κ → StackCoverPiece) (L R : ℝ)
    (hp : ∀ J, Sum.inr J ∈ Set.range p → L ≤ (J.length : ℝ) →
      (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R ⊆ (P : Set _))
    (hq : ∀ K, Sum.inr K ∈ Set.range q → L ≤ (K.length : ℝ) →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.spin ∧
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) K R ⊆ (P : Set _))
    (hf : ∀ J, Sum.inr J ∈ Set.range p → L ≤ (J.length : ℝ) →
      ∃ K, Sum.inr K ∈ Set.range q ∧ L ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ⊆ P)
    (hb : ∀ K, Sum.inr K ∈ Set.range q → L ≤ (K.length : ℝ) →
      ∃ J, Sum.inr J ∈ Set.range p ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ⊆ P) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) T q L R := by
  apply interfacePeriodicEnlargement_eq_of_rowObservables
  · intro J hj hL
    obtain ⟨K, hk, hK, heq, hJP⟩ := hf J hj hL
    have hJψ := interfaceRow_tiles_subset_other_of_commonPattern φ ψ P hPψ J (hp J hj hL).1 hJP
    exact ⟨K, hk, hK, heq,
      interfaceProjectedTube_eq_of_commonPattern_and_rowTiles φ ψ P hPφ hPψ J K R
        hJψ (hq K hk hK).1 heq (hp J hj hL).2⟩
  · intro K hk hL
    obtain ⟨J, hj, hJ, heq, hKP⟩ := hb K hk hL
    have hKφ := interfaceRow_tiles_subset_other_of_commonPattern ψ φ P hPφ K (hq K hk hL).1 hKP
    exact ⟨J, hj, hJ, heq,
      (interfaceProjectedTube_eq_of_commonPattern_and_rowTiles ψ φ P hPψ hPφ K J R
        hKφ (hp J hj hJ).1 heq.symm (hq K hk hL).2).symm⟩

end
end TiltedIsing.Impl.Interface
