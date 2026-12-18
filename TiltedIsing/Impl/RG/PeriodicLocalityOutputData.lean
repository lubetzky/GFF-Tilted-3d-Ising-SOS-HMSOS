-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputFamilyLift

/-! # Diameter-extracted common output and support charts

See the proof of Lemma 4.10 [`lem:periodic-locality`]. This packages derived geometric data for the coefficient
comparison. The data are supplied by the printed diameter hypothesis,
without a lower bound on n.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance outputDataTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The simultaneous support and output charts derived in the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
structure LocalityOutputChart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)) where
  columns : Finset Square
  center : DiagonalPoint
  radius : ℝ
  chart : AnchoredPatternChart φ P columns center radius
  period : 6*(radius+2) < (n : ℕ)
  diameter : HasFlatDiameter n Θ₁ Θ₂
    (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) radius
  center_mem : flatTorusProjection n Θ₁ Θ₂ center ∈
    torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  occurs : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin

/-- The actual finite planar output carried by a common locality chart. -/
def LocalityOutputChart.pattern {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) : Finset (HexVertex × HexVertex) :=
  sortingOutputLift φ P c.center c.radius

/-- Diameter alone supplies the common charts uniformly in the physical
periods and reference, with the constant chosen before all of them. -/
theorem periodicLocality_outputChart (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      P.Nonempty →
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η*(n : ℕ)) →
      Nonempty (LocalityOutputChart φ P) := by
  classical
  obtain ⟨η,hη,hcap,hdata⟩ := periodicLocality_anchoredSupportChart K hK
  refine ⟨η,hη,?_⟩
  intro n Θ₁ Θ₂ hs φ P hne hP hdiam
  obtain ⟨t,ht⟩ := hne
  obtain ⟨e,⟨q,rfl⟩,he⟩ := hP ht
  have hq : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P := he.symm ▸ ht
  let center := triangleCenter (surfacePlaquetteEdge φ.spin q).1
  have hc : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) :=
    selectedTile_centroid_mem_region P _ (plaquetteEdge_adj q.val.1 q.val.2) hq _ (Or.inl rfl)
  obtain ⟨U,hU,hcols⟩ := hdata n Θ₁ Θ₂ hs φ P ⟨t,ht⟩ hP hdiam center hc
  have hw := physicalPattern_diameter_lower φ P q hq (η*(n : ℕ)) hdiam
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hp : 6*(η*(n : ℕ)+2) < (n : ℕ) := by nlinarith
  exact ⟨⟨U,center,η*(n : ℕ),⟨hU,hcols⟩,hp,hdiam,hc,hP⟩⟩

end
end TiltedIsing.Impl.RG

