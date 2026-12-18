-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorRemainder
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledIrrelevantCarry
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingletonSplit
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryRepresentative
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedScalar
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreatedMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreationPrefix
import Mathlib.Tactic

/-! # The localized marked shell on the sampled member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The exact nonzero cutoff projection restricts the Fourier field
table to the low region needed by the Taylor identity. -/
theorem witnessEndpoint_sampledActiveGridField_mem_lowRegion
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    let q := finiteVolumeBBFGridMomentum Γ τ
    let active := coefficientRgRetainedCutoffModes D j (q ∘ grid)
    let P := finiteVolumeActiveModeProjection active
    ∀ a χ, P (finiteVolumeBBFGridField Γ grid a χ) ≠ 0 →
      (⟨(q (infraredLabelFlavor a, χ)).1, (q (infraredLabelFlavor a, χ)).2⟩ : ℂ) ∈
        jetAdaptedLowRegion D j := by
  classical
  intro q active P a χ hn
  let i := grid.symm (infraredLabelFlavor a, χ)
  have hi : i ∈ active := by
    by_contra h
    apply hn
    unfold finiteVolumeBBFGridField
    change P (if a.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ • blackVector i else whiteVector i) = 0
    split_ifs <;> simp [P, h]
  have hm := coefficientRgRetainedCutoffModes_subset_adaptedActiveModes D j (q ∘ grid) hi
  have hr := (Finset.mem_filter.mp hm).2
  change momentumNorm (D.A (q (grid i))) ≤ 2 * infraredScale D.shell j at hr
  rw [show grid i = (infraredLabelFlavor a, χ) from grid.apply_symm_apply _] at hr
  exact hr

/-- Evaluating a site-word series using the projected Fourier field
table is exactly the active projection of the original series. -/
theorem witnessEndpoint_sampledGridField_project_wordSeries
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (b : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
    let node (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ
        (finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2))).prod
    ExteriorAlgebra.map P (∑ i, b i • node (finiteVolumeBBFGridField Γ grid) i) =
      ∑ i, b i • node (fun a χ => P (finiteVolumeBBFGridField Γ grid a χ)) i := by
  intro node
  have hsite (l : JetLeg × Q[Γ]) :
      P (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2) =
        finiteVolumeBBFSiteField Γ τ (fun a χ => P (finiteVolumeBBFGridField Γ grid a χ))
          l.1.1 l.1.2 l.2 := by
    simp only [finiteVolumeBBFSiteField, map_sum, map_smul]
  simp only [node, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
    ExteriorAlgebra.map_apply_ι, hsite]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. For one irrelevant marked input, propagate the
same-word carry and localize only the newly created coefficients of
the signed sampled shell. The new local jet uses the common shortest
lifts, and the remaining coefficients have degree or derivative gain.
In source-jet units the remainder costs the sum of the geometric
carry bound and the quantitative creation cost. The Taylor constants
precede the matched member, chart, torus, twist and insertion. -/
theorem witnessEndpoint_sampledLocalizedIrrelevantShell_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
        (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
      (H lo : ℝ) (P : JetFlowConstants), P.κ / 2 ≤ c →
      LastModeSampledF54ShellBudget D g
        (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ))
        H lo P →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (J : ℕ), lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ k < J,
      let Γ := torusFirstStepModePeriodLattice T
      let κ := P.κ / 2
      let ρ := P.ρ
      let Λ := P.c₁ / P.cΓ
      let s := infraredScale D.shell
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let t (j : ℕ) : ℂ := Real.sqrt (Zref j / Zref (j + 1))
      ∃ lift : Q[Γ] → ℤ × ℤ,
        (∀ p, (lift p : Q[Γ]) = p) ∧
        (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
        ∀ {m d : ℕ} (_hd : 0 < d)
          (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ),
          let active := coefficientRgRetainedCutoffModes D (k + 1)
            (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
          let ψ (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeActiveModeProjection active (finiteVolumeBBFGridField Γ grid a χ)
          ∀ (anchor : Q[Γ]) (U : FiniteVolumeJetChart Γ),
          WitnessGridChartBalanced U → Λ * ‖U‖ / 2 < 1 →
          ∀ (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ),
          (∀ j, mark j ≠ 0 → InfraredBalancedLabels j.2.1 ∧
            ¬ witnessEndpointSampledIsQuadraticJet j) →
          let I := FiniteVolumeBBFSiteWordIndex Γ d
          let c₀ := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s k) U (d := d)
          let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
          let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ (g k) (site i) (site j)
          let out r (i : I) :=
            witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c₀ mark (t k) i
          let created (i : I) := witnessEndpointSampledSingletonContraction Γ C idx idx c₀ mark (t k) i +
            ∑' r : ℕ, out (r + 1) i
          let lifts (i : I) (l : Fin (i.1.val + 2)) :=
            lift ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
          let L := witnessEndpointSampledLocalJet Γ τ anchor lifts created
          let v (l : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
          let node (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
          let mass j (a : I → ℂ) := ∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
            (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖a i‖
          let x := Λ * ‖U‖ / 2
          let cost := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / ρ) ^ 2 +
            2 * x / (1 - x)
          ∃ R : I → ℂ,
            (∑ i, (∑' r : ℕ, out r i) • node i) = (∑ i, L i • node i) + ∑ i, R i • node i ∧
            (∀ i, R i ≠ 0 → InfraredBalancedLabels i.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet i) ∧
            s (k + 1) * mass (k + 1) R ≤
              ((25 / 48 : ℝ) + (1 + 64 * B * (128 / κ ^ 2)) * cost / 2) * (s k * mass k mark) ∧
            s (k + 1) * mass (k + 1) L ≤ (cost / 2) * (s k * mass k mark) := by
  obtain ⟨B, c, hB, hc, hTaylor⟩ := witnessEndpoint_sampledTaylorRemainder_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro D g Zref hZref H lo P hκc hbudget T hT θ hθ J hStop k hk Γ κ ρ Λ s τ t
  have hκ : 0 < κ := half_pos P.κ_pos
  have hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
  have hΛ : 0 ≤ Λ := div_nonneg P.c₁_pos.le P.cΓ_pos.le
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hτ (w z) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨lift, hlift, hdist, hTaylor⟩ := hTaylor κ hκ hκc D k Γ τ hτ
  refine ⟨lift, hlift, hdist, ?_⟩
  intro m d hd site grid active ψ anchor U hU hx mark hm I c₀ idx C out created lifts L v node mass x cost
  have hψ := witnessEndpoint_sampledActiveGridField_mem_lowRegion D (k + 1) Γ τ grid
  have hreserve := sampledWitness_scalarReserve Zref hZref P
    (fun j => (hbudget.2.1 j).1) k
  change ‖t k / (Real.sqrt 2 : ℝ)‖ + Real.sqrt P.cΓ / ρ ≤ 3 / 4 at hreserve
  have hret : ‖t k / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt P.cΓ / ρ) ≤ 1 := by
    have hg := P.gram_reserve
    change 4 * (Real.sqrt P.cΓ / ρ) ≤ 0.09 at hg
    linarith [div_nonneg (Real.sqrt_nonneg P.cΓ) hρ.le]
  obtain ⟨_, _, _, hline, A, B', hGram, hA, hB'⟩ := hbudget.2.2 T hT θ hθ J hStop k hk.le
  obtain ⟨hsplit, hcost⟩ := witnessEndpoint_sampledCreatedCoefficient_mass_le Γ τ hτ
    (g k) site U mark κ ρ (s k) P.cΓ Λ hκ.le hρ (hs k)
    P.cΓ_pos hΛ (t k) hret (hreserve.trans (by norm_num)) anchor A B'
    (n := d) hline hGram hA hB' hx
  rw [witnessEndpoint_sampledRootClusterColourMass_sum] at hcost
  have hc₀ (i : I) (hi : c₀ i ≠ 0) : witnessEndpointSiteWordColourCharge Γ i = 0 := by
    rw [witnessEndpoint_siteWordColourCharge_eq_zero_iff]
    by_contra hbal
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ (s k) hρ (hs k) U).mp
      hU i.1.val (fun l => (i.2.1 l, i.2.2.1 l)) hbal i.2.2.2.1
    apply hi
    simp only [c₀, witnessEndpointSampledOrdinaryCoefficient, finiteVolumeBBFSiteWordCoefficient,
      hz, zero_mul, mul_zero]
  obtain ⟨heval, hborn, _⟩ :=
    witnessEndpoint_sampledRetainedSeries_eq_carryRepresentative Γ C idx v c₀ mark (t k) hc₀
      (fun i hi => (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mpr (hm i hi).1) hsplit
  have hb (i : I) (hi : created i ≠ 0) : InfraredBalancedLabels i.2.1 :=
    (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (hborn i hi)
  obtain ⟨R₁, hdecomp, hR₁, hR₁mass⟩ := hTaylor anchor hd ψ hψ created ρ hρ.le hb
  let carry (i : I) := (t k) ^ (i.1.val + 2) * mark i
  let R (i : I) := carry i + R₁ i
  change (∑ i : I, (∑' r : ℕ, out r i) • node i) =
    ∑ i : I, (carry i + created i) • node i at heval
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (∑ i : I, carry i • node i) + ∑ i : I, created i • node i := by
        exact heval.trans (by simp only [add_smul, Finset.sum_add_distrib])
      _ = _ := by
        rw [show (∑ i : I, created i • node i) = (∑ i : I, L i • node i) + ∑ i : I, R₁ i • node i
          from hdecomp]
        simp only [R, add_smul, Finset.sum_add_distrib]
        abel
  · intro i hi
    by_contra h
    have hz : mark i = 0 := Classical.byContradiction fun hh => h (hm i hh)
    have hz' : R₁ i = 0 := Classical.byContradiction fun hh => h (hR₁ i hh)
    exact hi (by simp only [R, carry, hz, hz', mul_zero, add_zero])
  · have hweight (i : I) : 0 ≤ witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s (k + 1))
        anchor (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) := by
      unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
      positivity
    have hsplitMass : mass (k + 1) R ≤ mass (k + 1) carry + mass (k + 1) R₁ := by
      unfold mass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simpa only [R, mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (carry i) (R₁ i)) (hweight i)
    have hsource : s (k + 1) * mass (k + 1) carry ≤ (25 / 48 : ℝ) * (s k * mass k mark) := by
      have hsupp (i : I) (hi : mark i ≠ 0) : Even (i.1.val + 2) ∧ ¬ witnessEndpointSampledIsQuadraticJet i := by
        obtain ⟨b, hb⟩ := infraredBalancedLabels_even i.2.1 (hm i hi).1
        exact ⟨⟨b, by omega⟩, (hm i hi).2⟩
      have h := witnessEndpoint_sampledIrrelevantCarry_le_of_normalization g Zref hZref H lo P hbudget Γ anchor κ ρ hκ.le hρ
        mark hsupp k (k + 1) (Nat.le_succ _)
      simpa only [Nat.Ico_succ_singleton, Finset.prod_singleton, Nat.add_sub_cancel_left,
        pow_one, carry] using h
    let K := 1 + 64 * B * (128 / κ ^ 2)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hR₁mass' : mass (k + 1) R₁ ≤ K * (cost * mass k mark) :=
      hR₁mass.trans (mul_le_mul_of_nonneg_left hcost hK)
    rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k] at hsource ⊢
    calc
      _ ≤ (s k / 2) * (mass (k + 1) carry + mass (k + 1) R₁) :=
        mul_le_mul_of_nonneg_left hsplitMass (half_pos (hs k)).le
      _ ≤ (25 / 48 : ℝ) * (s k * mass k mark) + (s k / 2) * (K * (cost * mass k mark)) := by
        rw [mul_add]
        exact add_le_add hsource (mul_le_mul_of_nonneg_left hR₁mass' (half_pos (hs k)).le)
      _ = _ := by dsimp only [K]; ring
  · let preMass (i : I) := witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor
      (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    have hL : mass (k + 1) L ≤ mass (k + 1) created :=
      witnessEndpoint_sampledLocalJet_mass_le Γ τ hτ anchor κ ρ (s (k + 1)) hκ.le lifts created
    have hmode : mass (k + 1) created ≤ ∑ i : I, preMass i * ‖created i‖ := by
      unfold mass
      rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (witnessEndpoint_sampledAnchorWeight_half_le_preSpatial Γ κ ρ (s k) hκ.le (hs k)
          anchor (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)) (norm_nonneg _)
    calc
      _ ≤ s (k + 1) * (cost * mass k mark) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmode.trans hcost)) (hs (k + 1)).le
      _ = _ := by rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k]; ring

end TiltedIsing.Impl.Transfer
