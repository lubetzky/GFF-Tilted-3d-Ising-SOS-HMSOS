-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScalarCost
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumMass

/-! # Area bound for the actual centered prepared logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

noncomputable section

/-- The absolute sourced chart contributes its area factor to the
actual centered scalar at each connected order. -/
theorem physicalT3PreparedStep_centeredVacuumOrder_norm_le_area_of_chartMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (k : ℕ) (P₀ P₁ : Algebra G.modes) (κ ρ cg Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1)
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
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let wave a x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    let project := ExteriorAlgebra.map (G.projection D k)
    project P₀ = project bulk →
    project P₁ = project (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    ∀ r, ‖grassmannScalarPart G.modes (H.logOrder k P₁ (r + 1) - H.logOrder k P₀ (r + 1))‖ ≤
      s ^ 2 * ‖V‖ * (1 / 2 : ℝ) ^ r := by
  intro Γ D τ s H J hg B _ _ l r hGram hL hR hPoint hLine e U V hU hEven wave bulk project
    hP₀ hP₁ hMass order
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let row := hmsosSampledShell_gridVacuumRow Γ τ G.grid site H k κ ρ s U
  let K := ((SourcedBBFChild.sourced m e V).siteWordCoefficient (d := G.modes) τ κ ρ s) ∘
    finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes
  have hRead₁ (r : ℕ) : grassmannScalarPart G.modes (H.logOrder k P₁ (r + 1)) = row K r :=
    physicalT3PreparedStep_logOrder_scalar_eq_sourcedChartVacuum G A u k r P₁ κ ρ hρ site
      e U V hU hEven hP₁
  let K₀ := ((SourcedBBFChild.sourced m e (0 : SourcedJetChart Γ)).siteWordCoefficient
    (d := G.modes) τ κ ρ s) ∘ finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes
  have hK₀ : K₀ = 0 := by
    funext a
    simp only [K₀, SourcedBBFChild.siteWordCoefficient, Function.comp_apply, sourcedJetChartDecode,
      lp.coeFn_zero, Pi.zero_apply, zero_div, mul_zero]
  have hRead₀ (r : ℕ) : grassmannScalarPart G.modes (H.logOrder k P₀ (r + 1)) = row 0 r := by
    have h := physicalT3PreparedStep_logOrder_scalar_eq_sourcedChartVacuum G A u k r P₀ κ ρ hρ site
      e U 0 hU (by intro; simp [sourcedJetChartDecode])
      (by simpa only [map_zero, add_zero] using hP₀)
    change grassmannScalarPart G.modes (H.logOrder k P₀ (r + 1)) = row K₀ r at h
    rwa [hK₀] at h
  let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Y := ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖
  have hArea : Y ≤ s ^ 2 * ‖V‖ :=
    sourcedJetChart_absoluteWordMass_le Γ (d := G.modes) τ e κ ρ s hκ hρ hs V
  have hSmall : Λ * (‖U‖ + Y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hArea) hΛ).trans hMass
  have h := hmsosSampledShell_gridVacuumRow_sub_norm_le_markedInputMass Γ τ hτ G.grid site H k
    g hg hκ hρ hs hcg hΛ hReserve U hU K l r hGram hL hR hPoint hLine hSmall order
  rw [map_sub, hRead₁, hRead₀]
  exact h.trans (mul_le_mul_of_nonneg_right hArea (by positivity))

end

end TiltedIsing.Impl.RG.Packet3
