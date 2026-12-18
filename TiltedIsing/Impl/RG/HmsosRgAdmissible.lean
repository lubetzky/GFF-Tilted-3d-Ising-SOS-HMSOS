-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
public import TiltedIsing.Impl.RG.HmsosRgAssemblyTorus
public import TiltedIsing.Impl.RG.HmsosRgAssemblyLocality

/-! # The HMSOS family on the generic RG carrier

Definition 4.3 [`def:rg-admissible`]; §6.2.3 [`sec:hmsos-rooting`]. This builds the base `RGAdmissible`
record from the verified coefficient core. The optional marked-witness
bounds are a separate `RGMarkedWitnessBounds` record. Source identities
are supplied separately by the universal source algebra, as documented
in `DefsAdmissible`; neither is a field of the base record.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

/-- No base `RGAdmissible` fields remain after the geometric and coordinate
bridges. In particular this structure adds no proxy for marked or source
data: those are not fields of the base record. -/
structure HmsosRgRemainingFields : Prop where

/-- Assemble the actual HMSOS coefficient family. The only input is its
verified core; the remaining-fields argument is the empty record above. -/
def hmsosRgAssemble {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    (D : HmsosRgVerifiedCore K hK) (_remaining : HmsosRgRemainingFields) :
    RGAdmissible Unit := by
  let A := HmsosRgAssemblyData.planarParts D
  let B := HmsosRgAssemblyData.torusParts D
  refine {
    parameterRange := Set.univ
    parameterRange_compact := isCompact_univ
    betaRange := HmsosRgAssemblyData.betaRange D
    beta_positive := fun β hβ => D.betaThreshold_pos.trans_le hβ
    tori := hmsosRgTori K
    shapeConstant := HmsosRgAssemblyData.shapeConstant D
    shapeConstant_pos := lt_of_lt_of_le D.entropyCorrection_pos (le_max_left _ _)
    bounded_shape := HmsosRgAssemblyData.bounded_shape D
    diagonalTori := hmsosRgDiagonalTori K
    contains_diagonal := hmsosRgTori_contains_diagonal K
    planarCoefficient := HmsosRgAssemblyData.planarCoefficient D
    torusCoefficient := HmsosRgAssemblyData.torusCoefficient D
    planar_translation_invariant := fun β _ ξ _ P Q h =>
      HmsosRgAssemblyData.planar_translation D β ξ P Q h
    torus_translation_invariant := fun β _ ξ _ T hT P Q h =>
      HmsosRgAssemblyData.torus_translation D β ξ T hT P Q h
    torusWeight_positive := fun β _ ξ _ T hT M =>
      HmsosRgAssemblyData.torus_positive D β ξ T hT M
    c₀ := HmsosRgAssemblyData.c₀ D
    C₀ := HmsosRgAssemblyData.C₀ D
    c₀_pos := lt_min D.c₀_pos zero_lt_one
    C₀_pos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 20736) (le_max_right _ _)
    epsilon := D.epsilon
    epsilon_pos := D.epsilon_pos
    epsilon_tendsto_zero := D.epsilon_tendsto_zero
    fatRadius := historyRadius
    fatRadius_pos := fun β hβ => by linarith [D.radius_pos β hβ]
    fatRadius_tendsto_top := D.fatRadius_tendsto_top
    fatSize := historyBudget
    fatSize_lower := ?_
    planarThin := HmsosRgAssemblyData.planarThin D
    planarFat := HmsosRgAssemblyData.planarFat D
    planar_classified := fun _ _ _ _ _ => Or.inl trivial
    torusThin := HmsosRgAssemblyData.torusThin D
    torusFat := HmsosRgAssemblyData.torusFat D
    torus_classified := fun _ _ _ _ _ _ _ => Or.inl trivial
    planarThinEnvelope := HmsosRgAssemblyData.planarThinEnvelope D
    planarFatEnvelope := HmsosRgAssemblyData.planarFatEnvelope D
    torusThinEnvelope := HmsosRgAssemblyData.torusThinEnvelope D
    torusFatEnvelope := HmsosRgAssemblyData.torusFatEnvelope D
    planar_fat_envelope_support := fun _ _ _ _ _ h => h
    torus_fat_envelope_support := fun _ _ _ _ _ _ _ h => h
    planar_envelopes_nonneg := fun β hβ _ _ P =>
      ⟨(HmsosRgAssemblyData.planar_bounds D β hβ P).1,
        (HmsosRgAssemblyData.planar_bounds D β hβ P).2.1⟩
    planar_coefficient_envelope := fun β hβ _ _ P =>
      (HmsosRgAssemblyData.planar_bounds D β hβ P).2.2.1
    planar_thin_envelope := fun β hβ _ _ P =>
      (HmsosRgAssemblyData.planar_bounds D β hβ P).2.2.2.1
    planar_fat_envelope := fun β hβ _ _ P =>
      (HmsosRgAssemblyData.planar_bounds D β hβ P).2.2.2.2
    planar_thin_root_count := ?_
    planar_fat_size := fun β hβ ξ _ P hf =>
      (HmsosRgAssemblyData.planar_fat_geometry D β hβ ξ P hf).1
    planar_fat_shape := fun β hβ ξ _ P hf =>
      (HmsosRgAssemblyData.planar_fat_geometry D β hβ ξ P hf).2
    planar_fat_root_count := fun β hβ ξ _ root m =>
      HmsosRgAssemblyData.planar_fat_count D β hβ ξ root m
    torus_envelopes_nonneg := fun β hβ _ _ T hT P =>
      ⟨(HmsosRgAssemblyData.torus_bounds D β hβ T hT P).1,
        (HmsosRgAssemblyData.torus_bounds D β hβ T hT P).2.1⟩
    torus_coefficient_envelope := fun β hβ _ _ T hT P =>
      (HmsosRgAssemblyData.torus_bounds D β hβ T hT P).2.2.1
    torus_thin_envelope := fun β hβ _ _ T hT P =>
      (HmsosRgAssemblyData.torus_bounds D β hβ T hT P).2.2.2.1
    torus_fat_envelope := fun β hβ _ _ T hT P =>
      (HmsosRgAssemblyData.torus_bounds D β hβ T hT P).2.2.2.2
    torus_thin_root_count := ?_
    torus_fat_size := fun β hβ ξ _ T hT P hf =>
      (HmsosRgAssemblyData.torus_fat_geometry D β hβ ξ T hT P hf).1
    torus_fat_shape := fun β hβ ξ _ T hT P hf =>
      (HmsosRgAssemblyData.torus_fat_geometry D β hβ ξ T hT P hf).2
    torus_fat_root_count := fun β hβ ξ _ T hT root m =>
      HmsosRgAssemblyData.torus_fat_count D β hβ ξ T hT root m
    cstar := D.cstar
    cstar_pos := D.cstar_pos
    planarLift := HmsosRgAssemblyData.planarLift D
    planarLift_projects := HmsosRgAssemblyData.planarLift_projects D
    planarLift_size := HmsosRgAssemblyData.planarLift_size D
    common_bulk_coefficients := fun β _ ξ _ T hT P hs =>
      HmsosRgAssemblyData.common_bulk_coefficients D β ξ T hT P hs }
  · intro β hβ
    have hc : HmsosRgAssemblyData.c₀ D ≤ 1 := min_le_right _ _
    calc
      HmsosRgAssemblyData.c₀ D * Real.sqrt β ≤ Real.sqrt β := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg β)
      _ ≤ historyBudget β := Nat.le_ceil _
  · intro β hβ ξ hξ root m
    exact ((Nat.cast_le (α := ℝ)).mpr
      (hmsosRgPlanar_all_count root m (HmsosRgAssemblyData.planarThin D β ξ))).trans (by
        push_cast
        exact pow_le_pow_left₀ (by norm_num) (le_max_right (D.C₀ : ℝ) 20736) m)
  · intro β hβ ξ hξ T hT root m
    let p := hmsosRgShapePeriods T hT
    have hc := hmsosRgRootedPatternCount T p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) root m (HmsosRgAssemblyData.torusThin D β ξ T hT)
    exact ((Nat.cast_le (α := ℝ)).mpr hc).trans (by
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num : (729 : ℝ) ≤ 20736)
        (le_max_right (D.C₀ : ℝ) 20736)) m)

/-- The HMSOS canonical coefficient family satisfies every base field of
`RGAdmissible`, for each compact positive slope range. -/
def hmsosRgAdmissible (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGAdmissible Unit := hmsosRgAssemble (hmsosRgVerifiedCore K hK) ⟨⟩

/-- The existing HMSOS torus-to-plane lift already uses the black-first
dimer presentation, including in its zero-coefficient geometric branch. -/
theorem hmsosRgAdmissible_planarLift_blackFirst
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) (P : RGTorusPattern T)
    (hs : (rgTorusPatternSize P : ℝ) < (hmsosRgAdmissible K hK).cstar * ((T.scale : ℕ) : ℝ)) :
    ∀ e ∈ ((hmsosRgAdmissible K hK).planarLift T hT P hs).1.1,
      (e : HexVertex × HexVertex).1.2 = true :=
  ((hmsosRgAdmissible K hK).planarLift T hT P hs).blackFirst

end
end TiltedIsing.Impl.RG
