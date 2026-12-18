-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarPinnedDatum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedSelectionCount
import Mathlib.Tactic

/-! # Selection and colour count for the full planar contraction -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The absolute signed planar datum norms summed over all retained
selections and colours. The unboosted factors charge retained and
contracted fields separately. -/
theorem sourcedPlanarSelection_sum_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ} (dg : Fin (r + 1) → ℕ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : Fin (r + 1) → JetKernel D.shell.p) (m : Fin (r + 1) → ℕ)
    (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (root : Fin (r + 1)) (hroot : 0 < m root)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i)) :
    let s := infraredScale D.shell k
    (∀ i, (V i).FiniteAt (κ + c) ρ s) →
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    let lineCost := (∏ _ ∈ pins, s ^ 2 * P) *
      ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg
    let A := 1 / Real.sqrt (2 * ‖ζ‖)
    let B := Real.sqrt cg / ρ
    let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
    (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
      ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).periodizedMixedChart Γ eOut D k g θ
        κ ρ cg hρ ζ V F m‖) ≤
      lineCost * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B 1 *
        ∏ i, ∑ a, M i a) := by
  intro s hV hF τ G hPoint E pins lineCost A B M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCost : 0 ≤ lineCost := mul_nonneg
    (Finset.prod_nonneg (fun _ _ => mul_nonneg (sq_nonneg s) hP))
    (Finset.prod_nonneg (fun _ _ => div_nonneg hc₁ hcg.le))
  refine sourcedMixedSelection_sum_norm_le_of_selected_bounds dg m e V F (κ + c) ρ s
    A B 1 lineCost hA hB zero_le_one hCost _ ?_
  intro b S a
  let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
  let pivot (i : Fin (r + 1)) : Fin (d.family.words i).length :=
    Fin.cast (d.length i).symm ⟨0, by omega⟩
  refine (d.periodizedMixedChart_norm_le_of_point Γ D k g θ hθ κ c ρ cg c₁ cΓ P
    hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V m e F d.even root hroot pivot eOut hOut
    hV hF hPoint).trans_eq ?_
  have hfactor := d.mixedScoreFactor_eq A B 1 lineCost 0 (fun i => M i (a.val i)) _
    (fun i => d.mixedPlanarColorMass_mul_factorial i (e i) V (F i) (κ + c) ρ s)
  dsimp only at hfactor
  simp only [one_pow, mul_one, zero_mul, add_zero] at hfactor
  simp only [one_pow, mul_one]
  change _ = lineCost * ((4 / ((r + 1).factorial : ℝ)) *
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
    (∏ i, A ^ d.retained i * B ^ (d.degree i + 2 - d.retained i)) * ∏ i, M i (a.val i))
  refine Eq.trans ?_ hfactor
  ring

end TiltedIsing.Impl.RG
