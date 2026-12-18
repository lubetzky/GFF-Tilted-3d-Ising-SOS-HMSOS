-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingleton
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
import Mathlib.Tactic

/-! # Degree scaling of the marked carry on a sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The pairless carry keeps the ordered site word. At half scale its
anchored weight has the engineering factor (4(|t|/\sqrt 2)^l), with
an additional factor of (1/2) for each derivative (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledCarryWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (anchor : Q[Γ]) {l : ℕ} (out : Fin l → JetLeg × Q[Γ])
    (t z : ℂ) :
    witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor l out * ‖t ^ l * z‖ ≤
      (4 * ‖t / (Real.sqrt 2 : ℝ)‖ ^ l * (1 / 2 : ℝ) ^ (∑ i, (out i).1.2.order)) *
        (witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor l out * ‖z‖) := by
  let a := ∑ i, (out i).1.2.order
  have hsp := witnessEndpoint_sampledRetainedAnchorWeight_half_le Γ κ s hκ hs
    anchor (fun i => (out i).2)
  have he (u : ℝ) (hu : 0 < u) :
      ‖((ρ * Real.sqrt u : ℝ) : ℂ) ^ l * ∏ i, (u : ℂ) ^ (out i).1.2.order‖ =
        (ρ * Real.sqrt u) ^ l * u ^ a := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_prod]
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, a]
    rw [Finset.prod_pow_eq_pow_sum]
  unfold witnessEndpointSampledRetainedAnchorWeight
  rw [he (s / 2) (half_pos hs), he s hs, norm_mul, norm_pow, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hs.le,
    show (s / 2) ^ a = s ^ a * (1 / 2 : ℝ) ^ a by rw [← mul_pow]; ring_nf]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsp (by positivity))
    (by positivity)).trans_eq ?_
  rw [show ρ * (Real.sqrt s / Real.sqrt 2) =
    (ρ * Real.sqrt s) * (Real.sqrt 2)⁻¹ by rw [div_eq_mul_inv]; ring]
  simp only [mul_pow, div_eq_mul_inv]
  ring

/-- With field rescaling at most one, the pairless contribution has
bounds (2), (1), and (1/2) times the incoming anchored mass in
degrees two, four, and at least six, respectively. Any derivative
lowers each of these bounds by an additional factor of two. -/
theorem witnessEndpoint_sampledCarryWeight_le_of_norm_le_one
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (anchor : Q[Γ]) {k : ℕ} (out : Fin (2 * k) → JetLeg × Q[Γ])
    (t z : ℂ) (ht : ‖t‖ ≤ 1) :
    witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor (2 * k) out *
        ‖t ^ (2 * k) * z‖ ≤
      (4 * (1 / 2 : ℝ) ^ (k + ∑ i, (out i).1.2.order)) *
        (witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (2 * k) out * ‖z‖) := by
  refine (witnessEndpoint_sampledCarryWeight_le Γ κ ρ s hκ hρ hs anchor out t z).trans ?_
  have hweight : 0 ≤ witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (2 * k) out := by
    unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have h : ‖t / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ (1 / 2 : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg t]) (by norm_num)
  rw [pow_mul, pow_add]
  rw [← mul_assoc (4 : ℝ) ((1 / 2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h k) (by norm_num))
      (by positivity)) (mul_nonneg hweight (norm_nonneg z))

/-- The carry of the actual marked singleton is represented on the same
ordered site words after the outgoing active projection. Its coefficient
of an incoming word of degree (l) is exactly (t_j^l) times the
incoming coefficient. The fast-contraction term is centered separately
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedSingleton_centered_eq_siteCarry
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (j : ℕ) (U : Algebra d)
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    [Fintype Q[Γ]] (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (heven : ∀ i, ¬ Even (i.1.val + 2) → m i = 0)
    (hactive : active (j + 1) ⊆ active j) :
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let W := E j (R j)
    let word (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((finiteVolumeBBFSiteWord i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    E j (∑ i, m i • word i) = W →
    let mark := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • W) 1) 0
    let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    let contraction := (externalCovarianceFunctional (d := d) (C j) -
      externalCovarianceFunctional (d := d) (0 : Matrix (Fin d) (Fin d) ℂ)) (lift W)
    let carry (i : FiniteVolumeBBFSiteWordIndex Γ d) := t j ^ (i.1.val + 2) * m i
    mark - grassmannScalarPart d mark • 1 =
      E (j + 1) (∑ i, carry i • word i) +
        (contraction - grassmannScalarPart d contraction • 1) := by
  intro E P R W word hW mark lift contraction carry
  have hsplit : mark - grassmannScalarPart d mark • 1 =
      ExteriorAlgebra.map P W + (contraction - grassmannScalarPart d contraction • 1) :=
    (witnessEndpoint_sampledMarkedSingleton_eq_carry_add_contractions C active t
      correction Z₀ Q₀ j U).2.2
  rw [hsplit, ← hW]
  congr 1
  have hcomp : (ExteriorAlgebra.map P).comp (E j) = ExteriorAlgebra.map P := by
    rw [show E j = ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j)) by rfl,
      ExteriorAlgebra.map_comp_map]
    congr 1
    unfold P
    rw [LinearMap.smul_comp, finiteVolumeActiveModeProjection_comp _ _ hactive]
  change (ExteriorAlgebra.map P).comp (E j) (∑ i, m i • word i) = _
  rw [hcomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Even (i.1.val + 2)
  · let l := i.1.val + 2
    let nodes := fun a : Fin l => v
      ((i.2.1 a, i.2.2.1 a), (Fin.cons 0 i.2.2.2.1 : Fin l → Q[Γ]) a + i.2.2.2.2)
    have heq : word i = ExteriorAlgebra.ιMulti ℂ l nodes := by
      simp only [word, finiteVolumeBBFSiteWord, ite_eq_left hi, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn]
      rfl
    have hs : ExteriorAlgebra.ιMulti ℂ l (P ∘ nodes) =
        t j ^ l • ExteriorAlgebra.ιMulti ℂ l
          (finiteVolumeActiveModeProjection (active (j + 1)) ∘ nodes) := by
      let F := (ExteriorAlgebra.ιMulti ℂ l (M := GeneratorSpace d)).toMultilinearMap
      change F (fun a => t j • (finiteVolumeActiveModeProjection (active (j + 1)) (nodes a))) =
        t j ^ l • F (finiteVolumeActiveModeProjection (active (j + 1)) ∘ nodes)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Function.comp_apply] using
        F.map_smul_univ (fun _ => t j) (finiteVolumeActiveModeProjection (active (j + 1)) ∘ nodes)
    simp only [heq, map_smul, ExteriorAlgebra.map_apply_ιMulti, E, hs, smul_smul, carry, l,
      mul_comm (m i)]
  · simp [heven i hi, carry]

end TiltedIsing.Impl.Transfer
