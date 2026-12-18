-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicUniformGeometry

/-! # Uniform periodic fat-pattern entropy, including short tori

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. On systoles at most two the universal rooted
honeycomb animal count is absorbed into the source C/λ term. On
larger systoles the periodic net enumeration supplies the
vanishing rate. Patterns, not defect decompositions, are counted.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section
attribute [local instance] Classical.propDecidable
local instance uniformEntropyTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance uniformEntropyVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The universal animal bound also bounds the actual fat family,
without a lower bound on the systole or assumptions on its weights. -/
theorem periodicMixedFatPatterns_animalCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (β : ℝ) (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
      (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard ≤ C₀ ^ s := by
  obtain ⟨C₀,hC₀,hcount⟩ := TorusPatterns.rootedPatternCount_torus
  refine ⟨C₀,hC₀,?_⟩
  intro β hR n Θ₁ Θ₂ root s
  have hsub : rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s ⊆
      TorusPatterns.rootedLozengePatterns root s := by
    rintro Q ⟨hroot,φ,z,P,hsize,hPQ,hconn,hc⟩
    obtain ⟨F,hF,_⟩ := periodicMixedFatCoefficient_exists_summand hc
    have hmatch := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    rw [← hPQ]
    exact ⟨(periodicTilePattern_card n Θ₁ Θ₂ _ hmatch φ.matching φ.matching_agreement P
        (IsPeriodicMixedSummand.subset_tiling hF)).trans hsize,
      periodicTilePattern_matching n Θ₁ Θ₂ _ hmatch φ.matching φ.matching_agreement P
        (IsPeriodicMixedSummand.subset_tiling hF),
      by rwa [periodicTilePattern_support],by rwa [hPQ]⟩
  have hf : (TorusPatterns.rootedLozengePatterns root s).Finite := Set.toFinite _
  exact ⟨hf.subset hsub,(Set.ncard_le_ncard hsub hf).trans (hcount _ s root)⟩

/-- All periodic geometric and entropy conclusions, uniformly in every
positive period and with no radius-to-systole or temperature/period premise. -/
theorem mixedEnvelopes_torusGeometryEntropy_uniform :
    ∃ (D : ℝ) (ε : ℝ → ℝ), 0 < D ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      ∀ n Θ₁ Θ₂ : ℕ+,
      (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        periodicMixedFatCoefficient φ z (historyBudget β) (historyLength β)
          (historyRadius β) (historyThinThreshold β) hR P ≠ 0 →
        historyBudget β ≤ P.card ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
          ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
      ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
        ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((ε β + D / flatTorusSystole n Θ₁ Θ₂) * s) := by
  obtain ⟨D,ε,hD,hlim,hgeom⟩ := mixedEnvelopes_torusGeometry_allPeriods
  obtain ⟨C₀,hC₀,hcount⟩ := periodicMixedFatPatterns_animalCount
  let K := D + 2 * |Real.log (C₀ : ℝ)| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDK : D ≤ K := by dsimp [K]; linarith [abs_nonneg (Real.log (C₀ : ℝ))]
  refine ⟨K,ε,hK,hlim,?_⟩
  filter_upwards [hgeom] with β hβ
  obtain ⟨hR,hε,hr,hβ⟩ := hβ
  refine ⟨hR,hε,hr,?_⟩
  intro n Θ₁ Θ₂
  refine ⟨(hβ n Θ₁ Θ₂).1,?_⟩
  intro root s
  have hsystPos : 0 < flatTorusSystole n Θ₁ Θ₂ := flatTorusSystole_pos n Θ₁ Θ₂
  by_cases hsys : 2 < flatTorusSystole n Θ₁ Θ₂
  · obtain ⟨hf,hb⟩ := (hβ n Θ₁ Θ₂).2 hsys root s
    refine ⟨hf,hb.trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (add_le_add (le_refl (ε β))
      (div_le_div_of_nonneg_right hDK hsystPos.le)) (by positivity)
  · obtain ⟨hf,hb⟩ := hcount β hR n Θ₁ Θ₂ root s
    refine ⟨hf,?_⟩
    have hlog : Real.log (C₀ : ℝ) ≤ K / flatTorusSystole n Θ₁ Θ₂ := by
      apply (le_div_iff₀ hsystPos).mpr
      have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (Real.log (C₀ : ℝ))) hsystPos.le
      have h₂ := mul_le_mul_of_nonneg_left (le_of_not_gt hsys)
        (abs_nonneg (Real.log (C₀ : ℝ)))
      dsimp [K]
      nlinarith
    have hC₀R : (0 : ℝ) < C₀ := by exact_mod_cast hC₀
    have hpow : ((C₀ ^ (s : ℕ) : ℕ) : ℝ) =
        Real.exp (Real.log (C₀ : ℝ) * (s : ℝ)) := by
      rw [Nat.cast_pow,mul_comm,Real.exp_nat_mul,Real.exp_log hC₀R]
    have hbR : ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
        ((C₀ ^ (s : ℕ) : ℕ) : ℝ) := by exact_mod_cast hb
    rw [hpow] at hbR
    apply hbR.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hlog.trans (by linarith)) (by positivity)

end
end TiltedIsing.Impl.Lozenge
