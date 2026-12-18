-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorComparisonSum
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceNearCells

/-! # Uniform centered comparison from the two reciprocal-cell regions -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The far-cell comparison uses the
actual difference of the logarithms and the two translated reference symbols.
The compact liquid family and shape bound precede the common cutoff and error
coefficient. Both densities can vary over the chosen compact family. -/
def FreeSectorReferenceFarStencilStatement : Prop :=
  ∀ K : Set OpenDensitySimplex, IsCompact K → ∀ H : ℝ,
    ∃ B R₀ : ℝ, 0 ≤ B ∧ 1 ≤ R₀ ∧
      ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ σ ∈ K,
        ∀ θ : Circle × Circle, ∀ z ∈ freeSectorCharacterGrid T θ,
          R₀ < (T.scale : ℝ) * freeSectorNodeDistance ρ z →
          let f := freeSectorNodalLogDifference ρ (freeSectorNodeHessian σ) ∘
            freeSectorReciprocalCellPoint T z
          IntegrableOn f freeSectorPrincipalSquare (volume.prod volume) ∧
          |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤
            B * ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Once the shape bound, compact
density set, and error tolerance are fixed, choose a Hessian tolerance and
a common size threshold. For every pair of Hessians within tolerance and
every off-node twist, the centered log differences have a small sum. -/
def FreeSectorReferenceCenteredLogStatement : Prop :=
  ∀ K : Set OpenDensitySimplex, IsCompact K → ∀ H ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ T : RGTorusShape,
      N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ σ ∈ K,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ θ : Circle × Circle,
      θ ≠ freeSectorMomentumCharacter T (freeFermiMomentum ρ) →
      θ ≠ freeSectorMomentumCharacter T (-freeFermiMomentum ρ) →
        let g := freeSectorNodalLogDifference ρ (freeSectorNodeHessian σ)
        (∀ z ∈ freeSectorCharacterGrid T θ, IntegrableOn (g ∘ freeSectorReciprocalCellPoint T z)
          freeSectorPrincipalSquare (volume.prod volume)) ∧
        |(∑ z ∈ freeSectorCharacterGrid T θ,
          (g z - freeSectorOffsetMean (g ∘ freeSectorReciprocalCellPoint T z)))| ≤ ε

/-- Choose the far radius first using the inverse-cubic tail. The near comparison
then chooses the Hessian tolerance and size threshold for that fixed radius. -/
theorem freeSectorReferenceCenteredLogStatement_of_farStencil
    (hfar : FreeSectorReferenceFarStencilStatement) : FreeSectorReferenceCenteredLogStatement := by
  intro K hK H ε hε
  obtain ⟨B, R₀, hB, hR₀, hfar⟩ := hfar K hK H
  let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  let R := max R₀ (18 * B * A / ε)
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have htail : B * (9 * A / R) ≤ ε / 2 := by
    have hl := (div_le_iff₀ hε).mp (le_max_right R₀ (18 * B * A / ε))
    rw [show B * (9 * A / R) = (B * (9 * A)) / R by ring]
    apply (div_le_iff₀ hRp).mpr
    linarith only [hl, show B * (9 * A) = (18 * B * A) / 2 by ring,
      show (ε / 2) * R = (R * ε) / 2 by ring]
  let e := ε / (2 * A * R ^ 2)
  have he : 0 < e := by dsimp [e]; positivity
  have hnearScale : A * R ^ 2 * e = ε / 2 := by
    dsimp [e]
    field_simp [hA.ne', hRp.ne']
  obtain ⟨δ, hδ, N₀, hnear⟩ := freeSector_reference_nearCell_stencil_le K hK H R he
  refine ⟨δ, hδ, N₀, ?_⟩
  intro T hN hT ρ hρ σ hσ hM θ hθ₁ hθ₂ g
  have hn (z : Circle × Circle) (hz : z ∈ freeSectorCharacterGrid T θ)
      (hd : (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ R) :
      IntegrableOn (g ∘ freeSectorReciprocalCellPoint T z) freeSectorPrincipalSquare
        (volume.prod volume) ∧
      |freeSectorOffsetStencil (g ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (g ∘ freeSectorReciprocalCellPoint T z)| ≤ e :=
    hnear T hN hT ρ hρ σ hσ hM θ hθ₁ hθ₂ z hz hd
  have hf (z : Circle × Circle) (hz : z ∈ freeSectorCharacterGrid T θ)
      (hd : R < (T.scale : ℝ) * freeSectorNodeDistance ρ z) :
      IntegrableOn (g ∘ freeSectorReciprocalCellPoint T z) freeSectorPrincipalSquare
        (volume.prod volume) ∧
      |freeSectorOffsetStencil (g ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (g ∘ freeSectorReciprocalCellPoint T z)| ≤
        B * ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 :=
    hfar T hT ρ hρ σ hσ θ z hz ((le_max_left R₀ _).trans_lt hd)
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases le_or_gt ((T.scale : ℝ) * freeSectorNodeDistance ρ z) R with hd | hd
    · exact (hn z hz hd).1
    · exact (hf z hz hd).1
  · have h := freeSector_centeredGridSum_le_of_cell_bounds H T hT θ ρ g hR he.le hB
      (fun z hz hd => (hn z hz hd).2) (fun z hz hd => (hf z hz hd).2)
    refine h.trans ?_
    change A * R ^ 2 * e + B * (9 * A / R) ≤ ε
    rw [hnearScale]
    linarith only [htail]

end

end TiltedIsing.Impl.RG

end
