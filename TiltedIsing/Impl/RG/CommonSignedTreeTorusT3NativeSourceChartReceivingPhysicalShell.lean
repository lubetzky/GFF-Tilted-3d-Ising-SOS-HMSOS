-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalPoint
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedSeries
import Mathlib.Tactic

/-! # The receiving vacuum reserve from the physical shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The line sum and the point bound are both available at one physical
Gram cost through the stop. The larger of the two line constants
serves the ordinary and centered scalar receiving estimates. -/
theorem physicalT3RegularMoment_receivingChart_of_physicalShellReserve
    {B : JetKernel A.shell.p} (matched : PhysicalT3ReferenceHistory A B u)
    (UV₀ UV₁ : Algebra G.modes) (hUV₀ : GrassmannEven UV₀) (hUV₁ : GrassmannEven UV₁) (k : ℕ)
    (κ ρ H I lo c₁ cΓ a K Cp : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hShape : rgTorusShapeNorm T ≤ H) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let g₀ := PhysicalT2BulkHistory.shells A B k
    let Λ := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    ‖jetAdaptedMomentumInverse D‖ ≤ I → lo ≤ (T.scale : ℝ) * s →
    SourceRGShellBounds D k K c₁ cΓ g₀ →
    (∀ (l r : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g₀).value (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight K s x ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) →
    ((5 / 4 : ℝ) * (1 / Real.sqrt 2) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) →
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV k
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let P UV := physicalT3HybridPreparedOf G A u k (Y UV)
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    let project j := ExteriorAlgebra.map (G.projection D j)
    project k (P UV₁) = project k (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    project k (P UV₀) = project k bulk →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    let h : ConditionalRenormalizedTreesHistoryCoordinates k :=
      match k with
      | 0 => fun _ => (((u 0).1 0).1, 0)
      | j + 1 => (u (j + 1)).1
    let g := criticalComplexShells D (physicalShellRatio h) false k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let order (z : ℂ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs z J
          (fun i => if a i then .sourced m e V else .bulk U)
    let z := 1 + KernelChart.z (u (k + 1)).1
    z ≠ 0 → 1 / Real.sqrt (2 * ‖z‖) + 4 * (Real.sqrt cg / ρ) ≤ 1 →
    ∀ (plane : SourcedJetChart Γ) (error : ℝ), ‖(∑' r, order z r) - plane‖ ≤ error →
    let receive := sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
    let chart := receive (∑' r, order z r)
    ‖chart - receive plane‖ ≤ error ∧
    (∀ n α x, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ (s / 2) chart n α x = 0) ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ (k + 1)) ≠ 0 ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ (k + 1)) ≠ 0 ∧
    project (k + 1) (physicalT3NativeRegularPrepared G A u UV₁ (k + 1) -
        physicalT3NativeRegularPrepared G A u UV₀ (k + 1)) =
      project (k + 1) (sourcedJetChartPolynomial Γ e κ ρ (infraredScale D.shell (k + 1))
        (2 * G.modes) wave chart) := by
  intro Γ D τ s cg g₀ Λ hInv hStop hShell hPoint hReserve
    hs Y hScalar₀ hScalar₁ P e U V hU hEven wave bulk project hP₁ hP₀
    hMass h g J order z hz hzReserve plane error hError
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨_, _, hcg, _, _, rfl, rfl, hBudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  have hSpare : 0 ≤ K - κ :=
    sub_nonneg.mpr (le_trans (le_add_of_nonneg_right (by positivity)) hK)
  have hShell' : SourceRGShellBounds D k (κ + (K - κ)) c₁ cΓ g₀ := by
    rwa [show κ + (K - κ) = K by ring]
  obtain ⟨hLine, L, R, hGram, hL, hR⟩ := (hBudget T hShape D hInv k κ (K - κ) hSpare g₀
    (jetWickAdaptedRadius_lt_pi D k) hShell' τ hτ hStop).2
  let J₀ := finiteVolumeJetBBFUnitPairing Γ τ g₀ s (cg * s)
  have hPoint' := (Classical.choose_spec (sourcedChart_quotientPoint_uniform hH hlo ha)).2
    T hShape D k hCp g₀ hShell hPoint hStop τ hτ cg κ hcg hκ hK
  have hΛ : 0 ≤ Λ := (div_pos hc₁ hcg).le.trans (le_max_left _ _)
  have hPointΛ (l r : JetLeg) (t : (ℤ × ℤ) ⧸ Γ) :
      ‖J₀ (l, t) (r, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ := by
    have h := (hPoint' (l, t) (r, 0)).trans (le_max_right (c₁ / cg) _)
    simpa only [sub_zero] using h
  have hLineΛ (l r : JetLeg) :
      s ^ 2 * (∑ t, ‖J₀ (l, t) (r, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ := by
    have h := (le_div_iff₀ (pow_pos hs 2)).mp (hLine l r)
    rw [tsum_fintype, mul_comm] at h
    exact h.trans (le_max_left _ _)
  have hg : g = g₀ := by
    cases k <;> simp only [g, g₀, h, PhysicalT2BulkHistory.shells, matched.eq_state] <;> rfl
  have hJ : J = J₀ := congrArg (fun a => finiteVolumeJetBBFUnitPairing Γ τ a s (cg * s)) hg
  have hLine' (l r : JetLeg) :
      (∑' t, ‖J₀ (l, t) (r, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ / s ^ 2 :=
    (hLine l r).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hPoint'' (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
      ‖J₀ l r‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - r.2) ≤ Λ :=
    (hPoint' l r).trans (le_max_right (c₁ / cg) _)
  have hTranslate (t : (ℤ × ℤ) ⧸ Γ) (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
      J₀ (l.1, l.2 + t) (r.1, r.2 + t) = J₀ l r := by
    simp only [J₀, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hSmall : Λ * ‖U‖ + s ^ 2 * Λ * ‖V‖ ≤ 1 := by
    convert hMass using 1 <;> ring
  have hOrders (ζ : ℂ) (hζ : ζ ≠ 0)
      (hζReserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
      Summable (fun r => ‖order ζ r‖) := by
    dsimp only [order]
    rw [hJ]
    exact (sourcedBBFGridOrderChart_centered_summable_norm_of_reserve_of_point Γ (cap := 2 * G.modes)
      τ hτ e κ ρ s cg Λ Λ hκ hρ hs hcg hΛ hΛ ζ hζ J₀ hTranslate L R hGram hL hR
      hLine' hPoint'' U V hSmall hζReserve).1
  have hOne : 1 / Real.sqrt 2 + 4 * (Real.sqrt cg / ρ) ≤ 1 := by
    have hΓ : 0 ≤ Real.sqrt cg / ρ := by positivity
    have hA : 0 ≤ 1 / Real.sqrt (2 : ℝ) := by positivity
    linarith only [hReserve, hΓ, hA]
  have hOrder : Summable (fun r => ‖order 1 r‖) :=
    hOrders 1 one_ne_zero (by simpa only [norm_one, mul_one] using hOne)
  have hOut : Summable (order z) := (hOrders z hz hzReserve).of_norm
  exact physicalT3RegularMoment_receivingChart_of_sharedVacuumReserve G A u matched
    UV₀ UV₁ hUV₀ hUV₁ k κ ρ cg Λ hκ hρ hcg hΛ hReserve site hScalar₀ hScalar₁
    e U V hU hEven hP₁ hP₀ L R hGram hL hR hPointΛ hLineΛ hMass
    hOrder hOut plane error hError

end TiltedIsing.Impl.RG.Packet3
