-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffRemoveMultipleSurfaces
public import TiltedIsing.Impl.Ising.MultipleSurfacesCutoffTV
import Mathlib.Tactic

/-! # `prop:ising-joint-cutoff#remove-multiple-surfaces`

See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]: `P(K ≠ 1) ≤ C e^{-c n²}` by
`prop:ising-multiple-surfaces`; erasure, rooting and restriction to `A` cannot increase total
variation, so removing the conditioning on `K = 1` proves the joint assertion. This module
identifies the probability of `K ≠ 1` under the finite-cylinder Gibbs law with the total
variation of `prop:ising-multiple-surfaces`, and removes the conditioning from the joint
comparison with any comparison law.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris
open scoped BigOperators

/-- Conditioning a finite weighted space on an event moves its total variation by exactly the
complementary mass. -/
theorem tv_conditioned_eq {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (P : α → Prop) [DecidablePred P] (hKW : 0 < ∑ a, if P a then w a else 0) :
    (1 / 2 : ℝ) * ∑ a, |w a / (∑ b, w b) -
        (if P a then w a / (∑ b, if P b then w b else 0) else 0)| =
      (∑ a, if P a then 0 else w a) / ∑ b, w b := by
  set Z := ∑ b, w b with hZ
  set KW := ∑ b, if P b then w b else 0 with hKWdef
  set R := ∑ a, if P a then 0 else w a with hRdef
  have hsplit : Z = KW + R := by
    simp only [hZ, hKWdef, hRdef]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : P a <;> simp [h]
  have hnn : 0 ≤ R := Finset.sum_nonneg (fun a _ => by split_ifs <;> simp [hw a])
  have hZpos : 0 < Z := by linarith
  have hKWle : KW ≤ Z := by linarith
  have hinv : 1 / Z ≤ 1 / KW := one_div_le_one_div_of_le hKW hKWle
  have hpt : ∀ a, |w a / Z - (if P a then w a / KW else 0)| =
      (if P a then w a else 0) * (1 / KW - 1 / Z) + (if P a then 0 else w a) / Z := by
    intro a
    by_cases h : P a
    · simp only [h, if_true, if_false, zero_div, add_zero]
      rw [abs_sub_comm, abs_of_nonneg]
      · ring
      · have : w a / Z ≤ w a / KW := by
          rw [div_eq_mul_one_div, div_eq_mul_one_div (w a) KW]
          exact mul_le_mul_of_nonneg_left hinv (hw a)
        linarith
    · simp only [h, if_false, sub_zero, zero_mul, zero_add]
      exact abs_of_nonneg (div_nonneg (hw a) hZpos.le)
  have hsum : ∑ a, |w a / Z - (if P a then w a / KW else 0)| =
      KW * (1 / KW - 1 / Z) + R / Z := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  rw [hsum]
  have : KW * (1 / KW - 1 / Z) = 1 - KW / Z := by field_simp
  rw [this]
  have hRZ : R / Z = 1 - KW / Z := by
    rw [hsplit]; field_simp; ring
  rw [hRZ]
  ring

/-- The Gibbs probability of `K ≠ 1` in the finite cylinder is the total variation distance of
`prop:ising-multiple-surfaces` between the Gibbs law and its conditioning on `K = 1`. -/
theorem isingFiniteCylinder_notOneSheet_real_eq_multipleSurfacesTV
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (hK : 0 < multipleSurfacesKOneWeight n Θ₁ Θ₂ M β) :
    (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).real
        {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1} =
      multipleSurfacesTV n Θ₁ Θ₂ M β hK := by
  classical
  let α := TiltedIsing.Impl.Ising.PairRemovalConfig n Θ₁ Θ₂ M
  letI : Fintype α := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let P (σ : α) := TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1
  let w (σ : α) := Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  have hw : ∀ σ : α, 0 ≤ w σ := fun _ => (Real.exp_pos _).le
  have hZ : pairRemovalPartitionFunction n Θ₁ Θ₂ M β = ∑ σ : α, w σ := rfl
  have hKW : multipleSurfacesKOneWeight n Θ₁ Θ₂ M β = ∑ σ : α, if P σ then w σ else 0 := by
    unfold multipleSurfacesKOneWeight
    rw [Finset.sum_filter]
  have hμ : isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M = isingLawOfWeights w id := by
    unfold isingFiniteCylinderConfigGibbsLaw
    exact isingLawOfWeights_exp_energy (fun σ : α => (TiltedIsing.isingEnergy n σ.1 : ℝ)) id β
  have hE : MeasurableSet {σ : α | ¬ P σ} := (Set.toFinite _).measurableSet
  have hws : Summable w := Summable.of_finite
  have hset : {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1} =
      {σ : α | ¬ P σ} := rfl
  rw [hset, hμ, isingLawOfWeights_real_apply w id {σ : α | ¬ P σ} hE hw hws]
  unfold multipleSurfacesTV multipleSurfacesGibbsMass multipleSurfacesConditionalMass
  have hdenom : (∑' σ : α, w σ) = ∑ σ : α, w σ := tsum_fintype _
  have hnum : (∑' σ : α, (id ⁻¹' {σ : α | ¬ P σ}).indicator w σ) =
      ∑ σ : α, if P σ then 0 else w σ := by
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : P σ <;> simp [Set.indicator, h]
  rw [hdenom, hnum]
  have key := tv_conditioned_eq w hw P (by rw [← hKW]; exact hK)
  rw [← hKW] at key
  rw [← hZ] at key ⊢
  convert key.symm using 2

/-- The finite-cylinder Gibbs law on configurations is a probability measure. -/
theorem isingFiniteCylinderConfigGibbsLaw_isProbabilityMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsProbabilityMeasure (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M) := by
  classical
  let α := TiltedIsing.Impl.Ising.PairRemovalConfig n Θ₁ Θ₂ M
  letI : Fintype α := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let w (σ : α) := Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  have hw : ∀ σ : α, 0 ≤ w σ := fun _ => (Real.exp_pos _).le
  have hμ : isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M = isingLawOfWeights w id := by
    unfold isingFiniteCylinderConfigGibbsLaw
    exact isingLawOfWeights_exp_energy (fun σ : α => (TiltedIsing.isingEnergy n σ.1 : ℝ)) id β
  have hZpos : 0 < ∑' σ : α, w σ := by
    rw [tsum_fintype]
    obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    exact Finset.sum_pos (fun τ _ => Real.exp_pos _) ⟨⟨σ, hσ⟩, Finset.mem_univ _⟩
  rw [hμ]
  exact isingLawOfWeights_probability w id hw Summable.of_finite hZpos

/-- **`prop:ising-joint-cutoff#remove-multiple-surfaces`** (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). If the `K = 1` conditional joint law of the rooted interface and the rooted spin
window is within `ε` (in `ℓ¹`) of a comparison law `ν`, then the full finite-cylinder joint law is
within `2 P(K ≠ 1) + ε` of `ν`, where `P(K ≠ 1) = multipleSurfacesTV` is the total variation of
`prop:ising-multiple-surfaces`. -/
theorem isingJointCutoff_removeMultipleSurfaces
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube)
    (ν : Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A)) [IsProbabilityMeasure ν]
    (ε : ℝ)
    (hjoint : jointLimitTV (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ν ≤ ε) :
    jointLimitTV (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ν ≤
      2 * multipleSurfacesTV n Θ₁ Θ₂ M β (multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ M β) + ε := by
  haveI := isingFiniteCylinderConfigGibbsLaw_isProbabilityMeasure β n Θ₁ Θ₂ M
  haveI : IsProbabilityMeasure (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A) := by
    unfold isingFiniteCylinderJointWindowLaw
    infer_instance
  have hcond := isingJointCutoff_finiteCylinder_removeMultipleSurfaces β n Θ₁ Θ₂ M A
  rw [isingFiniteCylinder_notOneSheet_real_eq_multipleSurfacesTV β n Θ₁ Θ₂ M
    (multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ M β)] at hcond
  have htri := matchingSectorJointLimitTV_triangle
    (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A)
    (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ν
  linarith

/-- **Removal of the one-sheet conditioning at the source cutoff.**
For slopes in a compact positive set `S`, `β ≥ β₀` and `M_n = ⌈e^{n²}⌉`: if the `K = 1` joint
comparison holds with error `ε n` for a comparison law `ν n`, the full joint law is within
`2 C e^{-c n²} + ε n` of `ν n` (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]; the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingJointCutoff_removeMultipleSurfaces_cutoff (S : Set (ℝ × ℝ))
    (hS : IsCompactPositiveSlopeSet S) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ (Θ₁ Θ₂ : ℕ+ → ℕ+) (β : ℝ), β₀ ≤ β →
        (∀ n : ℕ+, multipleSurfacesSlope n (Θ₁ n) (Θ₂ n) ∈ S) →
        ∀ (A : Finset Cube)
          (ν : ∀ n : ℕ+, Measure (IsingRootedSpinWindow n (Θ₁ n) (Θ₂ n) A))
          (_ : ∀ n, IsProbabilityMeasure (ν n)) (ε : ℕ+ → ℝ),
          (∀ n : ℕ+, jointLimitTV
            (isingOneSheetCylinderJointWindowLaw β n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n) A) (ν n) ≤ ε n) →
          ∀ n : ℕ+, jointLimitTV
            (isingFiniteCylinderJointWindowLaw β n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n) A) (ν n) ≤
            2 * (C * Real.exp (-c * ((n : ℕ) : ℝ) ^ 2)) + ε n := by
  obtain ⟨c, C, β₀, hc, hC, hβ₀, h⟩ := isingMultipleSurfaces_cutoffTV S hS
  refine ⟨c, C, β₀, hc, hC, hβ₀, ?_⟩
  intro Θ₁ Θ₂ β hβ hslope A ν hν ε hjoint n
  obtain ⟨hP, hTV, -, -⟩ := h Θ₁ Θ₂ β hβ hslope
  haveI := hν n
  have h1 := isingJointCutoff_removeMultipleSurfaces β n (Θ₁ n) (Θ₂ n)
    (multipleSurfacesCutoff n) A (ν n) (ε n) (hjoint n)
  rw [hTV n] at h1
  have := hP n
  linarith

/- Statement — `isingJointCutoff_removeMultipleSurfaces`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`], node `prop:ising-joint-cutoff#remove-multiple-surfaces`).

Lean statement: for every `β`, periods, cutoff `M`, window `A` and every probability law `ν` on
the rooted-interface/spin-window carrier `IsingRootedSpinWindow`, if the conditional `K = 1` joint
window law `isingOneSheetCylinderJointWindowLaw` is within `ε` of `ν` (`jointLimitTV`, the `ℓ¹`
norm) then the full finite-cylinder joint window law `isingFiniteCylinderJointWindowLaw` is within
`2 · multipleSurfacesTV + ε` of `ν`.

* `multipleSurfacesTV n Θ₁ Θ₂ M β _` is the total variation between the Gibbs law and its
  conditioning on `K = 1`; it equals `P(K ≠ 1)`
  (`isingFiniteCylinder_notOneSheet_real_eq_multipleSurfacesTV`) and tends to zero exponentially
  fast at `M = multipleSurfacesCutoff n` (`isingMultipleSurfaces_cutoffTV`:
  `≤ C e^{-c n²}` for slopes in a compact positive set and `β` large).
* Erasure, rooting and restriction to `A` cannot increase total variation:
  `matchingSectorJointLimitTV_map_le`, used in
  `isingJointCutoff_finiteCylinder_removeMultipleSurfaces`.
* The factor two is the `ℓ¹` convention of `jointLimitTV`.
Unconditional: the K = 1 joint comparison `hjoint` is the hypothesis of the removal step of the
source (it is the conclusion of `#joint-window` and is not assumed anywhere else). -/

end TiltedIsing.Impl.Ising

end
