-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedShell
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreationPrefix
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryRepresentative
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedScalar
import Mathlib.Tactic

/-! # An incoming-spatial bound for the full sampled outgoing insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Every balanced insertion has a balanced
representative after one signed sampled shell, with no Taylor subtraction
at the input. The bound uses the preceding spatial weight and the
outgoing source-jet units. The chart, cutoff, and rescaling are those
of the fixed sampled member. -/
theorem witnessEndpoint_sampledOutgoingMass_le_of_shellBudget
    {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
        (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D g
      (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ)) H lo P)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (k J : ℕ) (hk : k ≤ J) (hStop : lo ≤ (T.scale : ℝ) * infraredScale D.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let κ := P.κ / 2
    let ρ := P.ρ
    let Λ := P.c₁ / P.cΓ
    let s := infraredScale D.shell
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let t : ℂ := Real.sqrt (Zref k / Zref (k + 1))
    ∀ {m d : ℕ} (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (anchor : Q[Γ]) (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
    let x := Λ * ‖U‖ / 2
    let cost := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / ρ) ^ 2 + 2 * x / (1 - x)
    x < 1 → cost ≤ 1 / 4 →
    let I := FiniteVolumeBBFSiteWordIndex Γ d
    ∀ mark : I → ℂ, (∀ i, mark i ≠ 0 → InfraredBalancedLabels i.2.1) →
    let c₀ := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s k) U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ (g k) (site i) (site j)
    let out r (i : I) := witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c₀ mark t i
    let active := coefficientRgRetainedCutoffModes D (k + 1) (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
    let ψ (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
      finiteVolumeActiveModeProjection active (finiteVolumeBBFGridField Γ grid α χ)
    let node (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l =>
      ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2))).prod
    let W (i : I) := witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s k) anchor
      (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let Wpre (i : I) := witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor
      (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    ∃ next : I → ℂ,
      (∑ i, (∑' r : ℕ, out r i) • node i) = ∑ i, next i • node i ∧
      (∀ i, next i ≠ 0 → InfraredBalancedLabels i.2.1) ∧
      s (k + 1) * (∑ i, Wpre i * ‖next i‖) ≤ (7 / 6 : ℝ) * (s k * ∑ i, W i * ‖mark i‖) := by
  intro Γ κ ρ Λ s τ t m d site grid anchor U hU x cost hx hcost I mark hm
    c₀ idx C out active ψ node W Wpre
  have hκ : 0 < κ := half_pos P.κ_pos
  have hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hτ (w z) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hreserve := sampledWitness_scalarReserve Zref hZref P
    (fun j => (hbudget.2.1 j).1) k
  change ‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt P.cΓ / ρ ≤ 3 / 4 at hreserve
  have hret : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt P.cΓ / ρ) ≤ 1 := by
    have hg := P.gram_reserve
    change 4 * (Real.sqrt P.cΓ / ρ) ≤ 0.09 at hg
    linarith [div_nonneg (Real.sqrt_nonneg P.cΓ) hρ.le]
  obtain ⟨_, _, _, hline, A, B, hGram, hA, hB⟩ := hbudget.2.2 T hT θ hθ J hStop k hk
  obtain ⟨hsplit, hcreated⟩ := witnessEndpoint_sampledCreatedCoefficient_mass_le Γ τ hτ
    (g k) site U mark κ ρ (s k) P.cΓ Λ hκ.le hρ (hs k)
    P.cΓ_pos (div_nonneg P.c₁_pos.le P.cΓ_pos.le) t hret (hreserve.trans (by norm_num))
    anchor A B (n := d) hline hGram hA hB hx
  rw [witnessEndpoint_sampledRootClusterColourMass_sum] at hcreated
  have hc₀ (i : I) (hi : c₀ i ≠ 0) : witnessEndpointSiteWordColourCharge Γ i = 0 := by
    rw [witnessEndpoint_siteWordColourCharge_eq_zero_iff]
    by_contra hbal
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ (s k) hρ (hs k) U).mp
      hU i.1.val (fun l => (i.2.1 l, i.2.2.1 l)) hbal i.2.2.2.1
    apply hi
    simp only [c₀, witnessEndpointSampledOrdinaryCoefficient, finiteVolumeBBFSiteWordCoefficient,
      hz, zero_mul, mul_zero]
  let v (l : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
  let created (i : I) :=
    witnessEndpointSampledSingletonContraction Γ C idx idx c₀ mark t i + ∑' r : ℕ, out (r + 1) i
  let carry (i : I) := t ^ (i.1.val + 2) * mark i
  let next (i : I) := carry i + created i
  obtain ⟨heval, _, hnext⟩ :=
    witnessEndpoint_sampledRetainedSeries_eq_carryRepresentative Γ C idx v c₀ mark t hc₀
      (fun i hi => (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mpr (hm i hi)) hsplit
  refine ⟨next, heval, fun i hi => (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp
    (hnext i hi), ?_⟩
  have hW (i : I) : 0 ≤ W i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hWpre (i : I) : 0 ≤ Wpre i := by
    unfold Wpre witnessEndpointSampledRetainedPreSpatialWeight finiteVolumeJetBBFPositionWeight
    positivity
  have ht₁ : ‖t / (Real.sqrt 2 : ℝ)‖ ≤ 1 :=
    (le_add_of_nonneg_right (by positivity)).trans hret
  have ht₂ : ‖t / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ 48 / 95 := by
    rw [norm_div, div_pow, show ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 from
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h := witnessEndpoint_sampledFieldRescale_norm_sq_le_of_normalization g Zref hZref H lo P hbudget k
    change ‖t‖ ^ 2 ≤ 96 / 95 at h
    linarith
  have hcarry : (∑ i : I, Wpre i * ‖carry i‖) ≤ (25 / 12) * ∑ i, W i * ‖mark i‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show Wpre i * ‖carry i‖ = _ from witnessEndpoint_sampledPreSpatialCarryWeight_eq
      Γ κ ρ (s k) hρ (hs k) anchor (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) t (mark i)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hW i) (norm_nonneg _))
    have hp := (pow_le_pow_of_le_one (norm_nonneg _) ht₁ (show 2 ≤ i.1.val + 2 by omega)).trans ht₂
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (by positivity) (by norm_num)).trans
      (by norm_num)
  have hsum : 0 ≤ ∑ i, W i * ‖mark i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (norm_nonneg _)
  have hmass : (∑ i : I, Wpre i * ‖next i‖) ≤ (7 / 3) * ∑ i, W i * ‖mark i‖ := by
    calc
      _ ≤ (∑ i : I, Wpre i * ‖carry i‖) + ∑ i : I, Wpre i * ‖created i‖ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by
          simpa only [next, mul_add] using
            mul_le_mul_of_nonneg_left (norm_add_le (carry i) (created i)) (hWpre i)
      _ ≤ (25 / 12) * (∑ i, W i * ‖mark i‖) + (1 / 4) * ∑ i, W i * ‖mark i‖ :=
        add_le_add hcarry (hcreated.trans (mul_le_mul_of_nonneg_right hcost hsum))
      _ = _ := by ring
  calc
    _ ≤ s (k + 1) * ((7 / 3) * ∑ i, W i * ‖mark i‖) :=
      mul_le_mul_of_nonneg_left hmass (hs (k + 1)).le
    _ = _ := by rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k]; ring

end TiltedIsing.Impl.Transfer
