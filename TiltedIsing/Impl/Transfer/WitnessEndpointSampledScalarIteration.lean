-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterActual
import TiltedIsing.Impl.Transfer.WitnessEndpointStoppedScalarGeometric
import Mathlib.Tactic

/-! # Scalar summability on the actual active marked prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledScalar_rate_le (j : ℕ) :
    (7 / 12 : ℝ) ^ j ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  let a := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : a ^ (4 : ℕ) = (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [a, show -(3 / 4 : ℝ) * 4 = -3 by norm_num]
  have h : (7 / 12 : ℝ) ≤ a :=
    (pow_le_pow_iff_left₀ (by norm_num) ha.le (by decide : (4 : ℕ) ≠ 0)).mp
      (by rw [h4]; norm_num)
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) h j

set_option backward.isDefEq.respectTransparency false in
/-- On a common sampled prefix the explicit marked site coefficients can
be iterated without separate hypotheses on their outgoing masses. The
engineering factor for the vacuum improves the resulting mass growth
`(7/3)^j` to the scalar decay `(7/12)^j`. This is the scalar-shell
component of the proof of Lemma 5.47 [`lem:one-insertion-rg`]. -/
theorem witnessEndpoint_sampledScalarDecay_of_activePrefix
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (u : ℕ → FiniteVolumeJetChart Γ) (J : ℕ)
    (κ ρ s₀ cGram Λ q : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (hq : 0 ≤ q)
    (hgram : Real.sqrt cGram / ρ ≤ 1 / 16)
    (anchor : Q[Γ])
    (hreserve : ∀ j < J, ‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ ≤ 3 / 4)
    (hsmall : ∀ j < J, Λ * ‖u j‖ / 2 ≤ 1 / 32)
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
    let inc j :=
      let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
      grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift (X j)) (R j))
    (∀ j ≤ J, ∃ m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
      (∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      E j (∑ i, m i • node i) = E j (R j) ∧ mass j m ≤ q * (7 / 3 : ℝ) ^ j) ∧
    (∀ j < J, ‖inc j‖ ≤ 2 * s₀ ^ 2 * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
    ‖grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J) -
      grassmannScalarPart d Q₀‖ ≤ (24 / 5) * s₀ ^ 2 * q := by
  intro s τ C E f R Z X U word idx F v node W mass hsupport hcomm hunit hchart hlog
    P hline hP hA hB m₀ hcharge₀ hread₀ hmass₀ inc
  have hgramVac : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 := by
    rw [mul_div_assoc]
    linarith only [hgram]
  have hs j : 0 < s j := div_pos hs₀ (by positivity)
  have hhalf j : s (j + 1) = s j / 2 := by simp only [s, pow_succ, div_mul_eq_div_div]
  have hsmall' j (hj : j < J) : Λ / 2 * ‖u j‖ < 1 := by
    have h := hsmall j hj
    linarith
  have hread (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
      ExteriorAlgebra.map F (∑ i, m i • ((word i).map
        (fun x => ExteriorAlgebra.ι ℂ (v x))).prod) = ∑ i, m i • node i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [node, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι]
  have evenOfCharge (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
      (hcharge : ∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
      (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : ¬ Even (i.1.val + 2)) : m i = 0 := by
    by_contra hn
    have hbal := (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (hcharge i hn)
    obtain ⟨k, hk⟩ := infraredBalancedLabels_even i.2.1 hbal
    exact hi ⟨k, by omega⟩
  have hrows (j : ℕ) (hj : j ≤ J) : ∃ m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
      (∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      E j (∑ i, m i • node i) = E j (R j) ∧ mass j m ≤ q * (7 / 3 : ℝ) ^ j := by
    induction j with
    | zero => exact ⟨m₀, hcharge₀, hread₀, by simpa using hmass₀⟩
    | succ j ih =>
      have hj' : j < J := Nat.lt_of_succ_le hj
      obtain ⟨m, hcharge, hm, hmass⟩ := ih hj'.le
      have hres := hreserve j hj'
      have hret : ‖t j / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1 := by linarith
      obtain ⟨μ, hμ, hμX⟩ := hchart j hj'
      have hstep := witnessEndpoint_sampledActiveStep_of_actualChart Γ p θ hθ g grid site active
        t correction Z₀ Q₀ (u j) (hu j hj') m (evenOfCharge m hcharge) j κ ρ (s j) cGram Λ hκ hρ (hs j) hc hΛ
        hgramVac hret anchor (hsmall' j hj') (A j) (B j)
        (hactive j hj') (hsupport j hj') ?_ (hcomm j hj') (hunit j hj')
        μ hμ hμX (hlog j hj') (hline j hj') (hP j hj') (hA j hj') (hB j hj')
      · let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s j) (u j) (d := d)
        let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
        let out (i : FiniteVolumeBBFSiteWordIndex Γ d) := ∑' r : ℕ,
          witnessEndpointSampledRetainedCoefficients Γ Cq idx idx (r := r) c m (t j) i
        refine ⟨out, hstep.2.2 hcharge, hstep.1.1.symm, ?_⟩
        let x := Λ * ‖u j‖ / 2
        let a := ‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ
        have hstepMass : mass (j + 1) out ≤ 4 * a ^ 2 * mass j m +
            2 * mass j m * x / (1 - x) := by
          simpa only [mass, W, hhalf] using hstep.1.2
        have hx : x ≤ 1 / 32 := hsmall j hj'
        have hx₀ : 0 ≤ x := by dsimp [x]; positivity
        have hpos : 0 < 1 - x := by linarith
        have ha : 0 ≤ a := by dsimp [a]; positivity
        have hcoef : 4 * a ^ 2 + 2 * x / (1 - x) ≤ 7 / 3 := by
          have ha₂ : a ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ ha hres 2
          have hx' : 2 * x / (1 - x) ≤ 1 / 12 := (div_le_iff₀ hpos).mpr (by linarith)
          linarith
        have hM : 0 ≤ mass j m := by
          unfold mass W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
          positivity
        calc
          _ ≤ (4 * a ^ 2 + 2 * x / (1 - x)) * mass j m := hstepMass.trans_eq (by ring)
          _ ≤ (7 / 3) * mass j m := mul_le_mul_of_nonneg_right hcoef hM
          _ ≤ _ := by rw [pow_succ]; nlinarith only [hmass]
      · rw [hread]
        exact hm
  have hinc (j : ℕ) (hj : j < J) :
      ‖inc j‖ ≤ 2 * s₀ ^ 2 * q * (7 / 12 : ℝ) ^ j := by
    obtain ⟨m, hcharge, hm, hmass⟩ := hrows j hj.le
    obtain ⟨μ, hμ, hμX⟩ := hchart j hj
    have hvac := witnessEndpoint_sampledScalar_le_of_chart Γ p θ hθ g grid site active t
      correction Z₀ Q₀ (u j) (hu j hj) m (evenOfCharge m hcharge) j κ ρ (s j) cGram Λ hκ hρ (hs j) hc hΛ
      hgramVac anchor (hsmall' j hj) (A j) (B j) (hactive j hj) (hsupport j hj) ?_
      (hcomm j hj) (hunit j hj) μ hμ hμX ?_ (hline j hj) (hP j hj) (hA j hj) (hB j hj)
    · have hx : 1 - Λ / 2 * ‖u j‖ ≥ 1 / 2 := by linarith [hsmall j hj]
      have he : (1 - Λ / 2 * ‖u j‖)⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ (by linarith)]
        linarith
      have hM : 0 ≤ mass j m := by
        unfold mass W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
        positivity
      have hb := hvac.1
      rw [witnessEndpoint_sampledRootClusterColourMass_sum] at hb
      calc
        ‖inc j‖ ≤ (s j) ^ 2 * mass j m * (1 - Λ / 2 * ‖u j‖)⁻¹ := hb
        _ ≤ (s j) ^ 2 * (q * (7 / 3 : ℝ) ^ j) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)) he
            (by positivity) (by positivity)
        _ = _ := by
          have hpow : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
            rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
            norm_num
          simp only [s, div_pow, hpow, show (7 / 12 : ℝ) = (7 / 3) / 4 by norm_num]
          ring
    · rw [hread]
      exact hm
    · let L := (grassmannScalarPart d).toContinuousLinearMap
      exact ((hlog j hj).mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => L.le_opNorm _)
  refine ⟨hrows, fun j hj => (hinc j hj).trans
    (mul_le_mul_of_nonneg_left (sampledScalar_rate_le j) (by positivity)), ?_⟩
  have h := witnessEndpoint_stoppedScalar_bound_of_geometricShells C (fun _ => LinearMap.id)
    f correction Z₀ Q₀ J (2 * s₀ ^ 2 * q) (7 / 12) (by positivity) (by norm_num)
    (by norm_num) hunit hinc
  exact h.trans_eq (by ring)

end TiltedIsing.Impl.Transfer
