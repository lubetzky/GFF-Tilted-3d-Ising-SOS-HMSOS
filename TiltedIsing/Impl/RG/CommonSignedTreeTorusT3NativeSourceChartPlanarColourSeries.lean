-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarColourMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDegreeTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
import Mathlib.Tactic

/-! # Joint planar absolute colour mass over connected orders -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The planar reserved bound sums the individual selected chart norms
jointly over arity and complete degrees, after the finite source allocation
and colour sums. -/
theorem periodizedSourcedBBF_absColourSeries_summable_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → ℤ × ℤ)
    (hm : 0 < m) (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows) :
    let s := infraredScale D.shell k
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal ≤ 1 →
    Summable (fun z : Σ r : ℕ, (Fin (r + 1) → ℕ) =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (z.1 + 1) => false),
        ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (z.2 i + 2 + 1))}, ∑ S, ∑ col,
          ‖(jetKernelOneStepDatumOfFiber (by omega) z.2 b.val S col).periodizedMixedChart
            Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖) := by
  intro s hV hF G hPoint hReserve hSmall
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let u (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ) V F (κ + c) ρ s n b
  let v (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s n b
  let M (r : ℕ) (d : Fin (r + 1) → ℕ) (a : Fin (r + 1) → Bool) : ℝ :=
    ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))}, ∑ S, ∑ col,
      ‖(jetKernelOneStepDatumOfFiber (by omega) d b.val S col).periodizedMixedChart
        Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖
  have hM (r d a) : 0 ≤ M r d a := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hDegree, hArity, _⟩ := sourcedPlanarConnected_tail_le_of_allocations
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) (c₁ / cg) (s ^ 2 * P)
    (V.normAt (κ + c) ρ s).toReal (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
    (by positivity) (by positivity) (div_nonneg hc₁ hcg.le) (by positivity)
    ENNReal.toReal_nonneg hReserve u v
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV)
    (sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF) hSmall
    M (fun r d a root hr => by
      rw [Real.norm_of_nonneg (hM r d a)]
      exact periodizedSourcedBBFColorChartSum_abs_le_of_point Γ e hm D k g θ hθ
        κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F d a root hr hV hF hPoint)
  let mass (r : ℕ) (d : Fin (r + 1) → ℕ) :=
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), M r d a
  have hMass (r d) : 0 ≤ mass r d := Finset.sum_nonneg fun _ _ => hM ..
  apply (summable_sigma_of_nonneg (fun z : Σ r : ℕ, (Fin (r + 1) → ℕ) => hMass z.1 z.2)).mpr
  change (∀ r, Summable (fun d => ‖mass r d‖)) at hDegree
  change Summable (fun r => ‖∑' d, mass r d‖) at hArity
  have hDeg (r : ℕ) : Summable (mass r) := by
    simpa only [Real.norm_of_nonneg (hMass r _)] using hDegree r
  have hOrd : Summable (fun r => ∑' d, mass r d) := by
    have hn (r : ℕ) : 0 ≤ ∑' d, mass r d := tsum_nonneg (hMass r)
    simpa only [Real.norm_of_nonneg (hn _)] using hArity
  exact ⟨hDeg, hOrd⟩

end TiltedIsing.Impl.RG
