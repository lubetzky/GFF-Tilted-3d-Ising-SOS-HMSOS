-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCarrySeries

/-! # Centered scalar comparison with both incoming charts changing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

noncomputable section

/-- Compare the two based vacuum series on the same physical shell.
A change of the ordinary chart is paired with at least one source child.
The source chart and its difference each supply their spatial area factor. -/
theorem physicalT3PreparedStep_centeredVacuumSeries_sub_le_of_carriedCharts
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (k : ℕ) (P : Bool → Bool → Algebra G.modes) (κ ρ cg point integral : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg)
    (hp : 0 < point) (hi : 0 < integral) (hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1)
    {m n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (g : Fin 2 → ℝ × ℝ → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let H := physicalT3HybridSampledShells G A u
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    (∀ i, H.eigenvalue k i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i))) →
    ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) → B),
    (∀ a b, J a b = ⟪l a, r b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖r b‖ ≤ 1) →
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ point) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ integral) →
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : Bool → FiniteVolumeJetChart Γ) (V : Bool → SourcedJetChart Γ),
    (∀ b, WitnessGridChartBalanced (U b)) →
    (∀ b n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s (V b) n a x = 0) →
    let wave (a : JetLeg) x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let bulk b := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s (U b)
    let project := ExteriorAlgebra.map (G.projection D k)
    (∀ b x, project (P b x) = project (bulk b + sourcedJetChartPolynomial Γ e κ ρ s
      (2 * G.modes) wave (if x then V b else 0))) →
    point * (s ^ 2 * (‖V true‖ + ‖V false‖)) + integral * (‖U true‖ + ‖U false‖) ≤ 1 →
    let centered b r := grassmannScalarPart G.modes
      (H.logOrder k (P b true) (r + 1) - H.logOrder k (P b false) (r + 1))
    Summable (fun r => ‖centered true r - centered false r‖) ∧
      ‖∑' r, (centered true r - centered false r)‖ ≤
        4 * (s ^ 2 * ‖V true - V false‖ +
          integral * ‖U true - U false‖ * (s ^ 2 * (‖V true‖ + ‖V false‖))) := by
  intro Γ D τ s H J hg B _ _ l r hGram hL hR hPoint hLine e U V hU hEven wave bulk project
    hP hSmall centered
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let row b := hmsosSampledShell_gridVacuumRow Γ τ G.grid site H k κ ρ s (U b)
  let K (v : SourcedJetChart Γ) :=
    ((SourcedBBFChild.sourced m e v).siteWordCoefficient (d := G.modes) τ κ ρ s) ∘
      finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes
  have hParity (b x : Bool) (n : ℕ) (a : Fin (n + 2) → JetLeg) y (hn : ¬Even (n + 2)) :
      sourcedJetChartDecode Γ e 2 κ ρ s (if x then V b else 0) n a y = 0 := by
    cases x
    · simp [sourcedJetChartDecode]
    · exact hEven b n a y hn
  have hRead (b x : Bool) (j : ℕ) :
      grassmannScalarPart G.modes (H.logOrder k (P b x) (j + 1)) =
        row b (K (if x then V b else 0)) j :=
    physicalT3PreparedStep_logOrder_scalar_eq_sourcedChartVacuum G A u k j (P b x) κ ρ hρ
      site e (U b) _ (hU b) (hParity b x)
      (hP b x)
  have hZero : K 0 = 0 := by
    funext a
    simp only [K, SourcedBBFChild.siteWordCoefficient, Function.comp_apply, sourcedJetChartDecode,
      lp.coeFn_zero, Pi.zero_apply, zero_div, mul_zero]
  have hDiff : K (V true - V false) = K (V true) - K (V false) := by
    funext a
    simp only [K, Function.comp_apply, SourcedBBFChild.siteWordCoefficient, sourcedJetChartDecode,
      lp.coeFn_sub, Pi.sub_apply, sub_div, mul_sub]
  have hCentered b j : centered b j = row b (K (V b)) j - row b 0 j := by
    simp only [centered, map_sub, hRead, if_true, Bool.false_eq_true, if_false, hZero]
  let Y (Q : HmsosSampledShellAbsoluteWord Γ G.modes → ℂ) :=
    ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖Q q‖
  have hArea (v : SourcedJetChart Γ) : Y (K v) ≤ s ^ 2 * ‖v‖ :=
    sourcedJetChart_absoluteWordMass_le Γ (d := G.modes) τ e κ ρ s hκ hρ hs v
  have hSum : Y (K (V true)) + Y (K (V false)) ≤ s ^ 2 * (‖V true‖ + ‖V false‖) := by
    rw [mul_add]
    exact add_le_add (hArea _) (hArea _)
  have hMass : point * (Y (K (V true)) + Y (K (V false))) +
      integral * (‖U true‖ + ‖U false‖) ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left hSum hp.le) le_rfl).trans hSmall
  have hPartial := hmsosSampledShell_vacuumCarriedPrefix_le_of_separateLineBudgets Γ τ hτ
    G.grid site H k g hg hκ le_rfl hρ hs hcg hp hi hReserve (U true) (U false)
    (hU true) (hU false) (K (V true)) (K (V false)) l r hGram hL hR hPoint hLine hMass
  let cost := 4 * (s ^ 2 * ‖V true - V false‖ +
    integral * ‖U true - U false‖ * (s ^ 2 * (‖V true‖ + ‖V false‖)))
  have hBound (R : ℕ) : (∑ j ∈ Finset.range R, ‖centered true j - centered false j‖) ≤ cost := by
    simp_rw [hCentered]
    refine (hPartial R).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (by rw [← hDiff]; exact hArea _)
      (mul_le_mul_of_nonneg_left hSum (mul_nonneg hi.le (norm_nonneg _)))
  have hn (j : ℕ) : 0 ≤ ‖centered true j - centered false j‖ := norm_nonneg _
  have hAbs := summable_of_sum_range_le hn hBound
  exact ⟨hAbs, (norm_tsum_le_tsum_norm hAbs).trans (Real.tsum_le_of_sum_range_le hn hBound)⟩

end

end TiltedIsing.Impl.RG.Packet3
