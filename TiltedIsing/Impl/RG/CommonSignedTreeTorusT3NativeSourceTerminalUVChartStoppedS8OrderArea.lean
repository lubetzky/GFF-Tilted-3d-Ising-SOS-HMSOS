-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartActualVacuumArea
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularScalar

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalStoppedMass

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach InnerProductSpace

/-- The projected stopped-prefix charts give the area bound on the
actual centered vacuum orders. Both the planar mass and the chart
error retain their original scale and weights. The ordinary absolute
series then supplies absolute convergence at the sourced input. -/
theorem s8Stopped_centeredOrderArea_of_balancedCharts
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (j : ℕ) (UV₀ UV₁ : Algebra G.modes) (κ ρ cg Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1)
    (E : Finset CoefficientRgEdge) (g : Fin 2 → ℝ × ℝ → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell j
    let H := physicalT3HybridSampledShells G A u
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    (∀ i, H.eigenvalue j i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i))) →
    ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) → B),
    (∀ a b, J a b = ⟪l a, r b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖r b‖ ≤ 1) →
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    ∀ (Q : FiniteVolumeJetChart Γ) (V P : SourcedJetChart Γ) {M error rate : ℝ},
    let e := stoppedSourceSites T E
    let prep U := physicalT3NativeRegularPrepared G A u U j
    let project := ExteriorAlgebra.map (G.projection D j)
    let wave a x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    infraredScale D.shell 0 ≤ 1 → 0 ≤ M → 0 ≤ error → 0 ≤ rate →
    ‖P‖ ≤ (7 / 3 : ℝ) ^ j * M →
    ‖V - P‖ ≤ (7 / 3 : ℝ) ^ j * (error * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s))) →
    WitnessGridChartBalanced Q → stoppedS8ChartSupport Γ e κ ρ s V →
    project (prep UV₀) = project (G.read D κ ρ j Q) →
    project (prep UV₁ - prep UV₀) =
      project (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    Λ * (‖Q‖ + s ^ 2 * ‖V‖) ≤ 1 →
    (∀ k, ‖grassmannScalarPart G.modes (H.logOrder j (prep UV₁) (k+1) -
      H.logOrder j (prep UV₀) (k+1))‖ ≤ (M + error) * (1 / 2 : ℝ) ^ k) ∧
    (Summable (fun k => ‖physicalT3NativeRegularVacuumOrder G A u UV₀ j k‖) →
      Summable (fun k => ‖physicalT3NativeRegularVacuumOrder G A u UV₁ j k‖)) := by
  intro Γ D τ s H J hg B _ _ l r hGram hl hr hPoint hLine
    Q V P M error rate e prep project wave hs₀ hM hError hRate hPlanar hWind hBalance hSupport hOrd hRead hMass
  have hproj : project (prep UV₁) =
      project (G.read D κ ρ j Q + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) := by
    rw [map_sub] at hRead
    rw [map_add, ← hOrd, ← hRead, add_comm, sub_add_cancel]
  have hOrder := physicalT3PreparedStep_centeredVacuumOrder_norm_le_area_of_chartMass
    G A u j (prep UV₀) (prep UV₁) κ ρ cg Λ hκ hρ hcg hΛ hReserve
    (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm g hg
    l r hGram hl hr hPoint hLine e Q V hBalance hSupport.1 hOrd hproj hMass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hd : D.shell.dStar.val ≤ 1 := by
    simpa only [infraredScale, pow_zero, div_one] using hs₀
  have hs₁ : s ≤ 1 := (infraredScale_le_dStar D.shell j).trans hd
  have hV := sourcedTerminal_norm_le_of_stoppedChart D.shell j hs₀ V P hM hError hRate hPlanar hWind
  have hArea : s ^ 2 * ‖V‖ ≤ M + error := by
    refine (mul_le_mul_of_nonneg_left hV (sq_nonneg s)).trans ?_
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hs]
    have hPow : s ^ ((2 : ℕ) + (-(3 / 2 : ℝ))) ≤ 1 :=
      Real.rpow_le_one hs.le hs₁ (by norm_num)
    exact mul_le_of_le_one_right (add_nonneg hM hError) hPow
  have hBound k := (hOrder k).trans (mul_le_mul_of_nonneg_right hArea (by positivity))
  refine ⟨hBound, ?_⟩
  intro hOrdinary
  let ord₀ := physicalT3NativeRegularVacuumOrder G A u UV₀ j
  let ord₁ := physicalT3NativeRegularVacuumOrder G A u UV₁ j
  let delta k := ‖ord₁ k - ord₀ k‖
  have hTail (k : ℕ) : delta (k+1) ≤ (M + error) * (1 / 2 : ℝ) ^ k := by
    simpa only [delta, ord₁, ord₀, physicalT3_nativeRegularVacuumOrder_eq_sampledLogScalar,
      map_sub] using hBound k
  have hGeo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hSumTail : Summable (fun k : ℕ => delta (k+1)) :=
    (hGeo.mul_left (M + error)).of_nonneg_of_le (fun _ => norm_nonneg _) hTail
  have hSum : Summable delta := (summable_nat_add_iff (f := delta) 1).mp hSumTail
  refine (hSum.add hOrdinary).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  simpa only [delta, sub_add_cancel] using norm_add_le (ord₁ k - ord₀ k) (ord₀ k)

end TiltedIsing.Impl.RG.Packet3

end
