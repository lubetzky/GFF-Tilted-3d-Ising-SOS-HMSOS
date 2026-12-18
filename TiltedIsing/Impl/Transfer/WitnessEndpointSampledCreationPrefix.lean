-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterActual
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingletonSplit
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSpatialReserve
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryRepresentative
import Mathlib.Tactic

/-! # Creation shells of the sampled marked prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Outgoing anchored weight is bounded by the retained weight with
the preceding spatial scale and the same outgoing engineering units. -/
theorem witnessEndpoint_sampledAnchorWeight_half_le_preSpatial
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (anchor : Q[Γ]) {n : ℕ} (row : Fin n → JetLeg × Q[Γ]) :
    witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor n row ≤
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor n row := by
  let x : Fin (n + 1) → Q[Γ] := Fin.cons anchor (fun i => (row i).2)
  have hd : 0 ≤ finiteVolumeJetDiameter Γ x := NNReal.coe_nonneg _
  have hsp : finiteVolumeJetBBFPositionWeight Γ κ (s / 2) x ≤
      finiteVolumeJetBBFPositionWeight Γ κ s x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hd)) hκ)
  unfold witnessEndpointSampledRetainedAnchorWeight witnessEndpointSampledRetainedPreSpatialWeight
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr (sq_nonneg _))) (norm_nonneg _)
/-- The no-contraction carry preserves the preceding spatial weight.
Only the engineering units and field rescaling change. -/
theorem witnessEndpoint_sampledPreSpatialCarryWeight_eq
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (anchor : Q[Γ]) {l : ℕ} (out : Fin l → JetLeg × Q[Γ]) (t z : ℂ) :
    witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor l out * ‖t ^ l * z‖ =
      (4 * ‖t / (Real.sqrt 2 : ℝ)‖ ^ l * (1 / 2 : ℝ) ^ (∑ i, (out i).1.2.order)) *
        (witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor l out * ‖z‖) := by
  let a := ∑ i, (out i).1.2.order
  have he (u : ℝ) (hu : 0 < u) :
      ‖((ρ * Real.sqrt u : ℝ) : ℂ) ^ l * ∏ i, (u : ℂ) ^ (out i).1.2.order‖ =
        (ρ * Real.sqrt u) ^ l * u ^ a := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity), norm_prod]
    simp only [norm_pow, Complex.norm_of_nonneg hu.le, a]
    rw [Finset.prod_pow_eq_pow_sum]
  have hscale : ((s / 2) ^ 2)⁻¹ = 4 * (s ^ 2)⁻¹ := by
    field_simp [hs.ne']
    norm_num
  unfold witnessEndpointSampledRetainedAnchorWeight witnessEndpointSampledRetainedPreSpatialWeight
  rw [he (s / 2) (half_pos hs), he s hs, hscale, norm_mul, norm_pow, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hs.le]
  rw [show ρ * (Real.sqrt s / Real.sqrt 2) = (ρ * Real.sqrt s) * (Real.sqrt 2)⁻¹ by
    rw [div_eq_mul_inv]; ring]
  simp only [mul_pow, div_eq_mul_inv]
  ring

/-- The marked creation bound fits the self-contraction reserve
and the ordinary sampled chart radius. This comparison is uniform in
the chart as soon as its activity lies in the common ball. -/
theorem witnessEndpoint_sampledCreationCost_le_of_f54
    (P : JetFlowConstants) (hcR : 1 ≤ P.cR) {x : ℝ} (hx : x ≤ 1 / 32) :
    4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2 + 2 * x / (1 - x) ≤ 1 / 4 := by
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hself : 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2 ≤
      4 * P.cR * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2 := by
    calc
      _ = 4 * 1 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2 := by rw [mul_one]
      _ ≤ _ := by gcongr
  have h₁ : (2 : ℝ) ^ (-(7 / 8 : ℝ)) ≤ 3 / 4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (8 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h₂ : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hbranch : 2 * x / (1 - x) ≤ 2 / 31 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [hself.trans P.self_reserve]

private theorem sampledCreationRate_le (j : ℕ) :
    (7 / 12 : ℝ) ^ j ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  let r := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : r ^ (4 : ℕ) = (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [r, show -(3 / 4 : ℝ) * 4 = -3 by norm_num]
  have h : (7 / 12 : ℝ) ≤ r :=
    (pow_le_pow_iff_left₀ (by norm_num) hr.le (by decide : (4 : ℕ) ≠ 0)).mp
      (by rw [h4]; norm_num)
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) h j

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The actual sampled prefix admits balanced
representatives whose carry stays in the original ordered words.
The new coefficients are bounded with the preceding shell's stronger
spatial weight. The bounds depend on the common shell and chart
budgets and hold uniformly for every initially balanced insertion. -/
theorem witnessEndpoint_sampledCreationPrefix_of_activeCharts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (u : ℕ → FiniteVolumeJetChart Γ) (J : ℕ)
    (κ ρ s₀ cGram Λ q : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hgram : Real.sqrt cGram / ρ ≤ 1 / 16)
    (anchor : Q[Γ])
    (hreserve : ∀ j < J, ‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ ≤ 3 / 4)
    (hfield : ∀ j < J, ‖t j‖ ^ 2 ≤ 96 / 95)
    (hsmall : ∀ j < J, Λ * ‖u j‖ / 2 < 1)
    (hcreation : ∀ j < J, let x := Λ * ‖u j‖ / 2
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cGram / ρ) ^ 2 + 2 * x / (1 - x) ≤ 1 / 4)
    (hu : ∀ j < J, WitnessGridChartBalanced (u j))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : ℕ → JetLeg × Q[Γ] → H)
    (hactive : ∀ j < J, active (j + 1) ⊆ active j) :
    let s (j : ℕ) := s₀ / (2 : ℝ) ^ j
    let τ := finiteVolumeBBFFlavorTwist p θ
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    let X j := Z j * IsNilpotent.exp (correction j)
    let U j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (u j)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let v (x : JetLeg × Q[Γ]) := if decide (x.1.1.val % 2 = 0) then blackVector (idx x) else whiteVector (idx x)
    let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    let W j (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let mass j (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) := ∑ i, W j i * ‖m i‖
    (∀ j < J, ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) →
    (∀ j < J, Commute (E j (U j)) (E j (R j))) →
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (X j))) →
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (X j) = μ • NormedSpace.exp (E j (U j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1))) (E j (U j)) r‖)) →
    let P j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
    (∀ j < J, ∀ l m, (∑' x, ‖P j (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ (s j) x) ≤ Λ / (s j) ^ 2) →
    (∀ j < J, ∀ l m, P j l m = ⟪A j l, B j m⟫_ℂ) →
    (∀ j < J, ∀ l, ‖A j l‖ ≤ 1) → (∀ j < J, ∀ m, ‖B j m‖ ≤ 1) →
    ∀ m₀ : FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
    (∀ i, m₀ i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) →
    E 0 (∑ i, m₀ i • node i) = E 0 (R 0) → mass 0 m₀ ≤ q →
    let c j := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s j) (u j) (d := d)
    let Cq j := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    let created j (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledSingletonContraction Γ (Cq j) idx idx (c j) m (t j) i +
        ∑' r : ℕ, witnessEndpointSampledRetainedCoefficients Γ (Cq j) idx idx
          (r := r + 1) (c j) m (t j) i
    let preMass j (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :=
      ∑ i, witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖m i‖
    let cost j := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cGram / ρ) ^ 2 +
      2 * (Λ * ‖u j‖ / 2) / (1 - Λ * ‖u j‖ / 2)
    ∃ m : ℕ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ, m 0 = m₀ ∧
      (∀ j i, m (j + 1) i = (t j) ^ (i.1.val + 2) * m j i + created j (m j) i) ∧
      (∀ j ≤ J, (∀ i, m j i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
        E j (∑ i, m j i • node i) = E j (R j) ∧ mass j (m j) ≤ q * (7 / 3 : ℝ) ^ j) ∧
      ∀ j < J, (∀ i, created j (m j) i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
        preMass j (m (j + 1)) ≤ (7 / 3) * mass j (m j) ∧
        preMass j (created j (m j)) ≤ cost j * mass j (m j) ∧
        (s (j + 1)) ^ 2 * preMass j (created j (m j)) ≤
          (s₀ ^ 2 * q / 16) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  classical
  intro s τ C E f R Z X U word idx F v node W mass hsupport hcomm hunit hchart hlog
    P hline hP hA hB m₀ hcharge₀ hread₀ hmass₀ c Cq created preMass cost
  let m : ℕ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ :=
    Nat.rec m₀ fun j mark i => (t j) ^ (i.1.val + 2) * mark i + created j mark i
  refine ⟨m, rfl, fun _ _ => rfl, ?_⟩
  have hτ (w x) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hs j : 0 < s j := div_pos hs₀ (by positivity)
  have hhalf j : s (j + 1) = s j / 2 := by simp only [s, pow_succ, div_mul_eq_div_div]
  have hW j i : 0 ≤ W j i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hgramVac : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 := by
    rw [mul_div_assoc]
    linarith only [hgram]
  have hread (a : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
      ExteriorAlgebra.map F (∑ i, a i • ((word i).map
        (fun x => ExteriorAlgebra.ι ℂ (v x))).prod) = ∑ i, a i • node i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [node, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι]
  have hstep (j : ℕ) (hj : j < J)
      (hcharge : ∀ i, m j i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
      (hm : E j (∑ i, m j i • node i) = E j (R j)) :
      (∀ i, m (j + 1) i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
        E (j + 1) (∑ i, m (j + 1) i • node i) = E (j + 1) (R (j + 1)) ∧
        mass (j + 1) (m (j + 1)) ≤ (7 / 3) * mass j (m j) ∧
        (∀ i, created j (m j) i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
        preMass j (m (j + 1)) ≤ (7 / 3) * mass j (m j) ∧
        preMass j (created j (m j)) ≤ cost j * mass j (m j) := by
    have hcCharge (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : c j i ≠ 0) :
        witnessEndpointSiteWordColourCharge Γ i = 0 := by
      rw [witnessEndpoint_siteWordColourCharge_eq_zero_iff]
      by_contra hbal
      have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) (u j)).mp
        (hu j hj) i.1.val (fun l => (i.2.1 l, i.2.2.1 l)) hbal i.2.2.2.1
      apply hi
      simp only [c, witnessEndpointSampledOrdinaryCoefficient, finiteVolumeBBFSiteWordCoefficient,
        hz, zero_mul, mul_zero]
    have hodd (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : ¬ Even (i.1.val + 2)) : m j i = 0 := by
      apply Classical.byContradiction
      intro hn
      have hbal := (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (hcharge i hn)
      obtain ⟨k, hk⟩ := infraredBalancedLabels_even i.2.1 hbal
      exact hi ⟨k, by omega⟩
    have hres := hreserve j hj
    have hret : ‖t j / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1 := by linarith
    have hself : ‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ ≤ 4 / 5 :=
      hres.trans (by norm_num)
    have hsmall' : Λ / 2 * ‖u j‖ < 1 := by
      rw [show Λ / 2 * ‖u j‖ = Λ * ‖u j‖ / 2 by ring]
      exact hsmall j hj
    obtain ⟨μ, hμ, hμX⟩ := hchart j hj
    have hactual := witnessEndpoint_sampledActiveStep_of_actualChart Γ p θ hθ g grid site active
      t correction Z₀ Q₀ (u j) (hu j hj) (m j) hodd j κ ρ (s j) cGram Λ hκ hρ (hs j) hc hΛ
      hgramVac hret anchor hsmall' (A j) (B j)
      (hactive j hj) (hsupport j hj) (by rw [hread]; exact hm) (hcomm j hj) (hunit j hj)
      μ hμ hμX (hlog j hj) (hline j hj) (hP j hj) (hA j hj) (hB j hj)
    obtain ⟨hsplit, hbornMass⟩ := witnessEndpoint_sampledCreatedCoefficient_mass_le Γ τ hτ
      (g j) site (u j) (m j) κ ρ (s j) cGram Λ hκ hρ (hs j) hc hΛ (t j) hret
      hself anchor (A j) (B j) (n := d) (hline j hj) (hP j hj) (hA j hj) (hB j hj) (hsmall j hj)
    rw [witnessEndpoint_sampledRootClusterColourMass_sum] at hbornMass
    have hnewMass : preMass j (created j (m j)) ≤ cost j * mass j (m j) := hbornMass
    obtain ⟨heval, hbornCharge, hnextCharge⟩ :=
      witnessEndpoint_sampledRetainedSeries_eq_carryRepresentative Γ (Cq j) idx
        (F ∘ v) (c j) (m j) (t j) hcCharge hcharge hsplit
    have hnext := (congrArg (E (j + 1)) heval).symm.trans hactual.1.1.symm
    let Wpre (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    have hcarryMass : (∑ i, Wpre i * ‖(t j) ^ (i.1.val + 2) * m j i‖) ≤
        (25 / 12) * mass j (m j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [show Wpre i * ‖(t j) ^ (i.1.val + 2) * m j i‖ = _ from
        witnessEndpoint_sampledPreSpatialCarryWeight_eq Γ κ ρ (s j) hρ (hs j) anchor
          (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) (t j) (m j i)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hW j i) (norm_nonneg _))
      have ht₁ : ‖t j / (Real.sqrt 2 : ℝ)‖ ≤ 1 := hret.trans'
        (le_add_of_nonneg_right (by positivity))
      have htSq : ‖t j / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ 48 / 95 := by
        rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [hfield j hj]
      rw [pow_add]
      have hpow : ‖t j / (Real.sqrt 2 : ℝ)‖ ^ (i.1.val) *
          ‖t j / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ 48 / 95 := by
        calc
          _ ≤ 1 * ‖t j / (Real.sqrt 2 : ℝ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht₁) (sq_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact htSq
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        (by positivity) (by norm_num)).trans (by norm_num)
    have hpreNonneg (i) : 0 ≤ Wpre i := by
      unfold Wpre witnessEndpointSampledRetainedPreSpatialWeight finiteVolumeJetBBFPositionWeight
      positivity
    have hpreMass : preMass j (m (j + 1)) ≤ (7 / 3) * mass j (m j) := by
      calc
        _ ≤ (∑ i, Wpre i * ‖(t j) ^ (i.1.val + 2) * m j i‖) + preMass j (created j (m j)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          have h := mul_le_mul_of_nonneg_left
            (norm_add_le ((t j) ^ (i.1.val + 2) * m j i) (created j (m j) i)) (hpreNonneg i)
          rw [mul_add] at h
          exact h
        _ ≤ (25 / 12) * mass j (m j) + (1 / 4) * mass j (m j) :=
          add_le_add hcarryMass (hnewMass.trans (mul_le_mul_of_nonneg_right (hcreation j hj)
            (Finset.sum_nonneg fun i _ => mul_nonneg (hW j i) (norm_nonneg _))))
        _ = _ := by ring
    refine ⟨hnextCharge, hnext, ?_, hbornCharge, hpreMass, hnewMass⟩
    refine le_trans ?_ hpreMass
    apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [W, hhalf, Wpre] using witnessEndpoint_sampledAnchorWeight_half_le_preSpatial
      Γ κ ρ (s j) hκ (hs j) anchor (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
  have hp : ∀ j ≤ J, (∀ i, m j i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      E j (∑ i, m j i • node i) = E j (R j) ∧ mass j (m j) ≤ q * (7 / 3 : ℝ) ^ j := by
    intro j hj
    induction j with
    | zero => exact ⟨hcharge₀, hread₀, by simpa only [m, Nat.rec_zero, pow_zero, mul_one] using hmass₀⟩
    | succ j ih =>
      have hj' : j < J := Nat.lt_of_succ_le hj
      obtain ⟨hcharge, hread', hmass⟩ := ih hj'.le
      obtain ⟨hnext, hnextRead, hnextMass, _, _, _⟩ := hstep j hj' hcharge hread'
      refine ⟨hnext, hnextRead, hnextMass.trans ?_⟩
      rw [pow_succ, ← mul_assoc, mul_comm (q * (7 / 3 : ℝ) ^ j)]
      exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  refine ⟨hp, ?_⟩
  intro j hj
  obtain ⟨hcharge, hm, hmass⟩ := hp j hj.le
  obtain ⟨hnew, hpreMass, hbound⟩ := (hstep j hj hcharge hm).2.2.2
  refine ⟨hnew, hpreMass, hbound, ?_⟩
  have hmass₀' : 0 ≤ q := (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hW 0 i) (norm_nonneg (m₀ i)))).trans hmass₀
  have hnonneg : 0 ≤ mass j (m j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hW j i) (norm_nonneg _)
  have hscale : (s j) ^ 2 = s₀ ^ 2 / (4 : ℝ) ^ j := by
    change (s₀ / (2 : ℝ) ^ j) ^ 2 = _
    rw [div_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  calc
    _ ≤ (s (j + 1)) ^ 2 * ((1 / 4) * (q * (7 / 3 : ℝ) ^ j)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact hbound.trans ((mul_le_mul_of_nonneg_right (hcreation j hj) hnonneg).trans
        (mul_le_mul_of_nonneg_left hmass (by norm_num)))
    _ = (s₀ ^ 2 * q / 16) * (7 / 12 : ℝ) ^ j := by
      have hratio : (7 / 12 : ℝ) ^ j = (7 / 3 : ℝ) ^ j / (4 : ℝ) ^ j := by
        rw [← div_pow]
        norm_num
      rw [hhalf, div_pow, hscale, hratio]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sampledCreationRate_le j) (by positivity)

end TiltedIsing.Impl.Transfer
