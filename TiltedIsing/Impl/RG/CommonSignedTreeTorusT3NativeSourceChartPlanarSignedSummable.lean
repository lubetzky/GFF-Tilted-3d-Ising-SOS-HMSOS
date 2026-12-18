-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDegreeTail

/-! # Convergence of the signed planar chart over all connected orders -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The signed planar response is norm summable jointly over input degrees
and connected orders under the same bound used for each source allocation. -/
theorem periodizedSourcedBBF_signedOrder_summable_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ} (e : Fin m → ℤ × ℤ)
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
    let U (r : ℕ) := ∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m dg a
    Summable (fun r => ‖U r‖) := by
  intro s hV hF G hPoint hReserve hSmall U
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let u n := ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ) V F (κ + c) ρ s n b
  let v n := ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s n b
  obtain ⟨_, hSum, _⟩ := sourcedPlanarConnected_tail_le_of_allocations
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) (c₁ / cg) (s ^ 2 * P)
    (V.normAt (κ + c) ρ s).toReal (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
    (by positivity) (by positivity) (div_nonneg hc₁ hcg.le) (by positivity)
    ENNReal.toReal_nonneg hReserve u v
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..)
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..)
    (sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV)
    (sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF) hSmall
    (fun _ dg a => periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m dg a)
    (fun _ dg a root hr => periodizedSourcedBBFColorChartSum_norm_le_of_point Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F dg a root hr hV hF hPoint)
  exact hSum

end TiltedIsing.Impl.RG
