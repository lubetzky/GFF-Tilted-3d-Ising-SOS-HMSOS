-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import all TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedComparison
import Mathlib.Tactic

/-! # Sampled scalar bound with ordinary mass supplied by the actual chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Bound the scalar of the actual sampled shell with ordinary mass
supplied by the same incoming chart that represents its unmarked
history. The remaining marked bound is the absolute, anchored mass
of the chosen incoming representative (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledScalar_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (u : FiniteVolumeJetChart Γ) (hu : WitnessGridChartBalanced u)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hodd : ∀ i : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (i.1.val + 2) → m i = 0)
    (j : ℕ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ]) (hsmall : Λ / 2 * ‖u‖ < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (grid i)) = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let marked := witnessEndpointSampledRootClusterColourMass Γ m κ ρ s anchor
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let v x := if black x then blackVector (idx x) else whiteVector (idx x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    let U := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let Q := ExteriorAlgebra.map F (∑ i, m i • node i)
    E j Q = E j (R j) →
    Commute (E j U) (E j (R j)) →
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀
    let X := Z j * IsNilpotent.exp (correction j)
    let moment := finiteVolumeShellMoment (C j) LinearMap.id f
    IsUnit (moment X) →
    ∀ μ : ℂ, μ ≠ 0 → E j X = μ • NormedSpace.exp (E j U) →
    Summable (fun r => ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j) P (E j U) r)‖) →
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f)
    let increment := grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift X) (R j))
    ‖increment‖ ≤ s ^ 2 * (∑ x, marked x) * (1 - Λ / 2 * ‖u‖)⁻¹ ∧
      Summable (fun r : ℕ => ‖grassmannScalarPart d
        (deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
          (E j U + z • E j (R j)) (r + 1)) 0)‖) := by
  intro τ marked C E P R word black idx F v node U Q hR hcomm f Z X moment hunit μ hμ hchart hlog
    J hline hJ hA hB lift increment
  let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u (d := d)
  have hτ (w x) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hU : U = ExteriorAlgebra.map F (∑ i, c i • node i) := by
    have h := chartPolynomial_eq_mixedSiteWords Γ p θ hθ grid κ ρ s hρ hs u hu
    change U = _ at h
    rw [h, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hv (x : JetLeg × Q[Γ]) :
        F (v x) = finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2 := by
      simpa only [F, v, idx, black, decide_eq_true_eq] using
        finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site x
    simp only [node, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hv]
    rfl
  have hz (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : ¬ Even (i.1.val + 2)) :
      c i = 0 ∧ m i = 0 := by
    refine ⟨?_, hodd i hi⟩
    have hbal : ¬ InfraredBalancedLabels i.2.1 := by
      intro hb
      obtain ⟨k, hk⟩ := infraredBalancedLabels_even i.2.1 hb
      exact hi ⟨k, by omega⟩
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs u).mp hu
      i.1.val (fun l => (i.2.1 l, i.2.2.1 l)) hbal i.2.2.2.1
    simp only [c, witnessEndpointSampledOrdinaryCoefficient, finiteVolumeBBFSiteWordCoefficient,
      hz, zero_mul, mul_zero]
  let ordinary (z : WitnessEndpointSampledWordColour d) :=
    finiteVolumeJetChartColorMass Γ u z.1.val z.2
  have hord (z : WitnessEndpointSampledWordColour d) : 0 ≤ ordinary z := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ite_nonneg (norm_nonneg _) le_rfl
  have hmark (z : WitnessEndpointSampledWordColour d) : 0 ≤ marked z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (by positivity) (Real.exp_pos _).le) (norm_nonneg _)
  have hmass : Λ / 2 * (∑ z, ordinary z) ≤ Λ / 2 * ‖u‖ :=
    mul_le_mul_of_nonneg_left (witnessEndpoint_sampledOrdinaryColourMass_total_le Γ u d)
      (by positivity)
  have hbound := witnessEndpoint_sampledScalar_le_of_anchoredSiteRows Γ τ hτ g grid site
    active t correction Z₀ Q₀ c m hz j U Q κ ρ s cGram Λ hκ hρ hs hc hΛ hreserve anchor
    ordinary marked hord hmark (hmass.trans_lt hsmall) A B hactive hsupport
    hU rfl hR hcomm hunit μ hμ hchart hlog hline hJ hA hB
    (fun r root z he => witnessEndpoint_sampledAnchoredRows_of_chart Γ τ hτ κ ρ s hρ hs anchor
      u m root z he)
  refine ⟨hbound.1.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun z _ => hmark z))), hbound.2⟩
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hsmall) (sub_le_sub_left hmass 1)

end TiltedIsing.Impl.Transfer
