-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # The projected chart represents the same finite Gaussian history -/

public section
open Classical
namespace TiltedIsing.Impl.Transfer
open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At each step store the exterior projection at the output scale.
The correction is still added on the incoming scale, before integration. -/
@[expose] noncomputable def witnessGridChartProjectedHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (ζ : ℕ → ℂ) (A : ℕ → FiniteVolumeJetChart Γ)
    (U₀ : FiniteVolumeJetChart Γ) : ℕ → FiniteVolumeJetChart Γ
  | 0 => U₀
  | j + 1 =>
    witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
      (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
        (ζ j) (witnessGridChartProjectedHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A U₀ j + A j) r)

/-- Every balanced chart reads as an even positive-degree exterior
polynomial, so its exponential is finite. -/
theorem witnessGridChartPolynomial_even_nilpotent
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) :
    GrassmannEven (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) ∧
      IsNilpotent (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) := by
  have hbal := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  refine ⟨?_, finiteVolumeJetRowPolynomial_isNilpotent_of_balanced Γ p _ _ _ _ _
    (fun n α hα m x => hbal n (fun j => (α j, m j)) hα x)⟩
  unfold finiteVolumeBBFGridChartPolynomial finiteVolumeJetRowPolynomial
  apply grassmannEven_sum
  intro n _
  apply grassmannEven_sum
  intro a _
  split_ifs
  · by_cases ha : InfraredBalancedLabels (fun j => (a j).1)
    · obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ ha
      exact (grassmannEven_of_mem_exteriorPower ⟨m, by omega⟩
        (ExteriorAlgebra.ιMulti_range ℂ (M := GeneratorSpace d) (n + 2) ⟨_, rfl⟩)).smul _
    · have hz (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
          finiteVolumeJetChartDecode Γ κ ρ s U n (fun j => ((a j).1, m j)) x = 0 :=
        hbal n _ ha x
      simp [finiteVolumeJetRowSymbol, Function.comp_def, hz, GrassmannEven]
  · simp [GrassmannEven]

set_option backward.isDefEq.respectTransparency false in
/-- The exterior projection leaves the actual normalized partition and
its vacuum factor on the shifted grid. Balance propagates from the initial
chart and the prescribed local corrections. -/
theorem witnessGridChartProjectedHistory_eq_partition_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (last : ℕ)
    (hU₀ : WitnessGridChartBalanced U₀)
    (hA : ∀ j < last, WitnessGridChartBalanced (A j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let read := fun j => finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let C := fun j => finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := witnessGridChartProjectedHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A U₀
    let T := fun j => finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum := fun j r => grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (P j) (read j (U j + A j)) r)
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) P
      (fun j => read j (A j)) (IsNilpotent.exp (read 0 U₀))
    (∀ j ≤ last, WitnessGridChartBalanced (U j) ∧ Z j = IsNilpotent.exp (read j (U j))) ∧
      ∀ j < last, grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
        (Z j * IsNilpotent.exp (read j (A j)))) = Complex.exp (∑' r, vacuum j r) := by
  intro τ hτ read C P U T vacuum hsum hv Z
  have hstep (j : ℕ) (hj : j < last) (hUj : WitnessGridChartBalanced (U j)) :
      WitnessGridChartBalanced (U (j + 1)) ∧
      grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
        (IsNilpotent.exp (read j (U j)) * IsNilpotent.exp (read j (A j)))) =
          Complex.exp (∑' r, vacuum j r) ∧
      finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) (read j (A j))
        (IsNilpotent.exp (read j (U j))) = IsNilpotent.exp (read (j + 1) (U (j + 1))) := by
    let S : FiniteVolumeJetChart Γ := ∑' r, T j r
    have hB := hUj.add (hA j hj)
    have hS : WitnessGridChartBalanced S :=
      witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
        (ζ j) (U j + A j) hB (hsum j hj).of_norm
    have hSnil := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j / 2) hρ
      (half_pos (hs j)) S hS).2
    have hread : read (j + 1) (U (j + 1)) =
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2) S := by
      change finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s (j + 1))
        (witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) S) = _
      rw [hhalf]
      exact witnessGridChartAlternating_polynomial_eq Γ p θ hθ grid κ ρ (s j / 2) hρ
        (half_pos (hs j)) S
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j / 2) hρ (half_pos (hs j)) S).mp hS) hτ
    have h := finiteVolumeNormalizedPartitionStep_eq_gridChart_of_summable Γ p θ hθ
      (g j) grid site κ ρ (s j) (cΓ j) hρ (hs j) (hcΓ j) (ζ j) (t j) (ht j)
      (U j + A j) ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) _).mp hB)
      (hsum j hj) (hv j hj) hSnil
    change grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
      (IsNilpotent.exp (read j (U j + A j)))) = Complex.exp (∑' r, vacuum j r) ∧
      finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) 0
        (IsNilpotent.exp (read j (U j + A j))) =
          IsNilpotent.exp (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2) S) at h
    have hUread := witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) (U j) hUj
    have hAread := witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) (A j) (hA j hj)
    have hexp : IsNilpotent.exp (read j (U j + A j)) =
        IsNilpotent.exp (read j (U j)) * IsNilpotent.exp (read j (A j)) := by
      rw [show read j (U j + A j) = read j (U j) + read j (A j) from
        finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _]
      exact IsNilpotent.exp_add_of_commute (GrassmannEven.commute hUread.1 _) hUread.2 hAread.2
    refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ
      (half_pos (hs j)) S hS, ?_, ?_⟩
    · simpa only [hexp] using h.1
    · rw [hread]
      simpa only [finiteVolumeNormalizedPartitionStep, hexp, IsNilpotent.exp_zero, mul_one] using h.2
  have hprefix (j : ℕ) : j ≤ last →
      WitnessGridChartBalanced (U j) ∧ Z j = IsNilpotent.exp (read j (U j)) := by
    induction j with
    | zero => exact fun _ => ⟨hU₀, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨hUj, hZj⟩ := ih (Nat.le_of_succ_le hj)
      have h := hstep j (Nat.lt_of_succ_le hj) hUj
      refine ⟨h.1, ?_⟩
      change finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) (read j (A j))
        (Z j) = _
      rw [hZj]
      exact h.2.2
  refine ⟨hprefix, fun j hj => ?_⟩
  obtain ⟨hUj, hZj⟩ := hprefix j hj.le
  rw [hZj]
  exact (hstep j hj hUj).2.1

end TiltedIsing.Impl.Transfer
