-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalColorChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformLiftedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourceLocality
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedScoreChart

/-! # Count the selections with the absolute sourced anchor costs -/

public section

namespace TiltedIsing.Impl.RG

open Classical TiltedIsing.Impl.Transfer

/-- Sum the mixed scores over the selections and colour sectors. -/
theorem sourceRGShellBounds_physicalMixedSelection_sum_norm_le_of_pinnedNorm_uniform
    (H I lo κ c₁ cΓ a : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r : ℕ} (dg : Fin (r + 1) → ℕ) (V : Fin (r + 1) → JetKernel D.shell.p),
      (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i j, e i j ∈ sites) → ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
      let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
      let lineCost := (∏ _ ∈ pins, s ^ 2 * ((Cp / cg) * factor)) *
        ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let w := (wR + wS) * lineCost
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
      (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).mixedScoreChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F root m‖) ≤
        w * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B 1 *
          ∏ i, ∑ a, M i a) := by
  intro cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  obtain ⟨L, c, factor, hL, hc, hFactor, hselected⟩ :=
    sourceRGShellBounds_physicalMixedScoreChart_norm_le_of_pinnedNorm_uniform H I lo κ c₁ cΓ a
      hH hI hlo hκ hc₁ hcΓ ha
  refine ⟨L, c, factor, hL, hc, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hsites⟩ := sourcedChildShift_separation_on_large_tori sites H hH₀
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ r dg V hV m e F hF he root hroot m₀ eOut hOut
    E pins lineCost wR wS w A B M
  have hCost : 0 ≤ lineCost := mul_nonneg
    (Finset.prod_nonneg (fun _ _ => mul_nonneg (sq_nonneg s)
      (mul_nonneg (div_nonneg hCp hcg.le) hFactor.le)))
    (Finset.prod_nonneg (fun _ _ => div_nonneg hc₁.le hcg.le))
  refine sourcedMixedSelection_sum_norm_le_of_selected_bounds dg m e V F (κ + c) ρ s
    A B 1 w (by dsimp [A]; positivity) (by dsimp [B]; positivity) zero_le_one ?_ _ ?_
  · exact mul_nonneg (add_nonneg
      (mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hCost
  · intro b S a
    let dat := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
    let pivot (i : Fin (r + 1)) : Fin (dat.family.words i).length :=
      Fin.cast (dat.length i).symm ⟨0, by omega⟩
    have hsep (i : Fin (r + 1)) (j : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ) (hγ : γ ≠ 0) :
        (T.scale : ℝ) / (8 * H) ≤ ‖rgIntegerDisplacement (e i j + γ.val - e root j₀)‖ :=
      hsites T hN hT _ (he i j) _ (he root j₀) γ hγ
    have hb := hselected D hD T hT k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ
      dat ρ hρ V hV m e F hF dat.even root hroot pivot eOut hOut ((T.scale : ℝ) / (8 * H)) hsep ζ hζ
    refine hb.trans_eq ?_
    have hfactor := dat.mixedScoreFactor_eq A B 1 (wR * lineCost) (wS * lineCost)
      (fun i => M i (a.val i)) _ (fun i => dat.mixedPlanarColorMass_mul_factorial i (e i) V (F i) (κ + c) ρ s)
    dsimp only at hfactor
    simp only [one_pow, mul_one, ← add_mul] at hfactor
    change _ = ((wR + wS) * lineCost) * ((4 * 1 ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => dat.degree i + 2 - dat.retained i)) : ℝ) *
      (∏ i, A ^ dat.retained i * B ^ (dat.degree i + 2 - dat.retained i)) * ∏ i, M i (a.val i))
    simp only [one_pow, mul_one]
    convert hfactor using 1
    ring

end TiltedIsing.Impl.RG
