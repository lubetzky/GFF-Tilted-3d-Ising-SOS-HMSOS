-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardOrdinaryWordMajorant

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A degree reserve pays for the number of ordered words in a fixed source sector.
The resulting prices are independent of the coupling, period and
coefficient measures, so the same prices apply on a complex disc. -/
theorem wardSectorWordMajorant_of_degreeReserve (m : ℕ) (χ : Fin m → Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (cap : ℝ≥0∞) :
    let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
    ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ 2 * cap ∧
      ∀ (T κ R : ℝ) [Fact (0 < R*T)]
        (V : ∀ q : SectorWord m, VectorMeasure ((Fin q.1 ⊕ Fin m) → ℝ × ℝ) ℂ),
        nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ a R R
          (fun q => selectedPlaneDirections ∘ q.2.1) V ≤ cap →
        ∀ q : SelectedScalarInputWord,
          nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2) (V ⟨q.1.val, q.2, χ⟩) ≤ E q := by
  classical
  intro a
  let n := Fintype.card SelectedPlaneLeg
  let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  let k : ℝ := (2 * (n : ℝ))⁻¹
  let E (q : SelectedScalarInputWord) := ENNReal.ofReal (k ^ q.1.val) * cap
  refine ⟨E, ?_, ?_⟩
  · let I := Σ f : ℕ, Fin f → SelectedPlaneLeg
    let ι (q : SelectedScalarInputWord) : I := ⟨q.1.val, q.2⟩
    have hι : Function.Injective ι := by
      rintro ⟨⟨f, hf⟩, u⟩ ⟨⟨g, hg⟩, v⟩ h
      have hfg := congrArg Sigma.fst h
      change f = g at hfg
      subst g
      have huv : u = v := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst v
      rfl
    refine (ENNReal.tsum_comp_le_tsum_of_injective hι
      (fun q : I => ENNReal.ofReal (k ^ q.1) * cap)).trans ?_
    rw [ENNReal.tsum_sigma']
    have hDegree (f : ℕ) :
        (∑' _ : Fin f → SelectedPlaneLeg, ENNReal.ofReal (k ^ f) * cap) =
          (2⁻¹ : ℝ≥0∞)^f * cap := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have hCard : ((Fintype.card SelectedPlaneLeg ^ f : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((n : ℝ)^f) := by simp [n]
      rw [hCard, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      have hHalf : (n : ℝ) * k = 2⁻¹ := by dsimp [k]; field_simp
      rw [hHalf, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat]
    simp only [hDegree, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, le_rfl]
  · intro T κ R _ V hV q
    let p : SectorWord m := ⟨q.1.val, q.2, χ⟩
    let dirs := selectedPlaneDirections ∘ q.2
    have hScale : k * a = ρ := by dsimp [a, k, n]; field_simp
    have hMass : nativeJetMass T κ ρ R R dirs (V p) =
        ENNReal.ofReal (k ^ q.1.val) * nativeJetMass T κ a R R dirs (V p) := by
      unfold nativeJetMass
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← hScale, mul_pow]
      ring
    rw [hMass]
    exact mul_le_mul' le_rfl ((ENNReal.le_tsum (f := fun p : SectorWord m =>
      nativeJetMass T κ a R R (selectedPlaneDirections ∘ p.2.1) (V p)) p).trans hV)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
