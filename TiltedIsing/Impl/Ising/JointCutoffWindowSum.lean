-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffWindowKernel
public import TiltedIsing.Impl.Ising.JointCutoffTranslateSum
import Mathlib.Tactic

/-! # The conditional window error summed over the translates

See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]: at an inner shift with index `j_k` the cylinder
contains `D_r(A)` for the buffer radius `r = ⌊c j_k - C_A⌋ ≥ 1`, and the error relative to
`𝒦_Γ(I)|_A` is summable over such shifts. In Lean the margin case is `j_k ≥ x₀` with
`x₀ = 1 + Ks (ρ + 2)`, where `Ks ≥ 1` bounds the slope constant and `ρ` the coordinates of `A`;
there the buffer radius is `r = ⌊(j_k - x₀)/Ks⌋` and the error is exponentially small in `r`,
hence in `j_k`. The translates with `j_k < x₀` use the `ℓ¹` total-variation bound two
(`jointLimitTV_le_two`). The resulting series is summed over `k`, at
most two translates sharing each `j_k`, giving a total conditional error at most `C_A`.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

theorem jointLimitTV_le_two {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointLimitTV μ ν ≤ 2 := by
  unfold jointLimitTV
  rw [tsum_fintype]
  have h1 : ∑ x : X, μ.real {x} = 1 := by
    have := sum_measureReal_singleton (μ := μ) (Finset.univ : Finset X)
    simpa using this
  have h2 : ∑ x : X, ν.real {x} = 1 := by
    have := sum_measureReal_singleton (μ := ν) (Finset.univ : Finset X)
    simpa using this
  calc
    ∑ x : X, |μ.real {x} - ν.real {x}| ≤ ∑ x : X, (μ.real {x} + ν.real {x}) := by
      apply Finset.sum_le_sum
      intro x _
      have h0 : 0 ≤ μ.real {x} := measureReal_nonneg
      have h0' : 0 ≤ ν.real {x} := measureReal_nonneg
      rw [abs_le]
      constructor <;> linarith
    _ = 2 := by rw [Finset.sum_add_distrib, h1, h2]; norm_num

/-- **Total conditional error over the translates** (`prop:ising-joint-cutoff#joint-window`,
the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). Fix `β` large, the slope bound `Ks`, and the window
`A`. There is a constant `C_A`, independent of the periods, the matching and the rooted interface
`J`, such that the sum over the admissible translates `k` of the total-variation distance between
the finite-cylinder conditional window law at the translate and the kernel `𝒦_Γ(J)|_A` is at most
`C_A`. -/
theorem isingJointWindow_translateSum_le
    (hcov : ContourKernelPeriodicTranslationCovarianceStatement) :
    ∃ β₀ : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀, 0 < β₀ ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β) (Ks : ℝ) (_hKs : 1 ≤ Ks) (A : Finset Cube) (ρ : ℕ)
        (_hA : ∀ a ∈ A, |a.1| ≤ ρ ∧ |a.2.1| ≤ ρ ∧ |a.2.2| ≤ ρ),
        ∃ CA : ℝ, 0 ≤ CA ∧
          ∀ (n Θ₁ Θ₂ : ℕ+) (_hK : jointWindowSlopeConstant n Θ₁ Θ₂ ≤ Ks)
            (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
            (_hM : M ∈ gammaCompatible n Θ₁ Θ₂)
            (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ),
            ∑ k : PhysicalInterfaceBandShifts J N,
              jointLimitTV
                (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
                  (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
                (matchingSectorLocalLimitPlanarPullbackWindowMeasure β (le_trans hβ₀ hβ)
                  n Θ₁ Θ₂ M (isingRootedInterfaceReference J M) A) ≤ CA := by
  obtain ⟨β₁, C, c, hβ₁L, hβ₁, hC, hc, hPT⟩ := isingJointWindow_translate_tv_le hcov
  refine ⟨β₁, hβ₁L, hβ₁, ?_⟩
  intro β hβ Ks hKs A ρ hA
  have hβpos : 0 < β := lt_of_lt_of_le hβ₁ hβ
  have hKspos : 0 < Ks := lt_of_lt_of_le zero_lt_one hKs
  let γ : ℝ := c * β / Ks
  have hγ : 0 < γ := by positivity
  let x₀ : ℝ := 1 + Ks * ((ρ : ℝ) + 2)
  have hx₀ : 0 ≤ x₀ := by positivity
  let B : ℝ := 2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ) * Real.exp (c * β))) *
      Real.exp (γ * x₀) + 2 * Real.exp (γ * x₀)
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B / (1 - Real.exp (-γ)), ?_, ?_⟩
  · have : 0 < 1 - Real.exp (-γ) := by
      have : Real.exp (-γ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    positivity
  intro n Θ₁ Θ₂ hK M hM J N
  obtain ⟨lo, hi, hint⟩ := physicalInterfaceBandShifts_isInterval J N
  apply sum_exp_neg_translateIndex_le (fun k : PhysicalInterfaceBandShifts J N => k.1)
    Subtype.val_injective lo hi (fun k => (hint k.1).mp k.2) γ B hγ hB
  · intro k
    have hkint := (hint k.1).mp k.2
    have hloHi : lo ≤ hi := le_trans hkint.1 hkint.2
    have hfitLo : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N lo := (hint lo).mpr ⟨le_rfl, hloHi⟩
    have hfitHi : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N hi := (hint hi).mpr ⟨hloHi, le_rfl⟩
    set j : ℝ := ((min (k.1 - lo) (hi - k.1) : ℤ) : ℝ) with hj
    have hj0 : 0 ≤ j := by
      rw [hj]
      have : (0 : ℤ) ≤ min (k.1 - lo) (hi - k.1) := le_min (by omega) (by omega)
      exact_mod_cast this
    have hjLo : j ≤ ((k.1 - lo : ℤ) : ℝ) := by
      rw [hj]; exact_mod_cast min_le_left _ _
    have hjHi : j ≤ ((hi - k.1 : ℤ) : ℝ) := by
      rw [hj]; exact_mod_cast min_le_right _ _
    let TV := jointLimitTV
      (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
        (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
      (matchingSectorLocalLimitPlanarPullbackWindowMeasure β (le_trans hβ₁L hβ)
        n Θ₁ Θ₂ M (isingRootedInterfaceReference J M) A)
    change TV ≤ B * Real.exp (-γ * j)
    have hexpγ : 1 ≤ Real.exp (γ * (x₀ - j)) ∨ x₀ - j ≤ 0 := by
      rcases le_total 0 (x₀ - j) with h | h
      · left; exact Real.one_le_exp (by positivity)
      · right; exact h
    by_cases hbig : x₀ ≤ j
    · -- the margin case
      let r : ℕ := ⌊(j - x₀) / Ks⌋₊
      have hnn : 0 ≤ (j - x₀) / Ks := div_nonneg (by linarith) hKspos.le
      have hr1 : (r : ℝ) ≤ (j - x₀) / Ks := Nat.floor_le hnn
      have hr2 : (j - x₀) / Ks < r + 1 := Nat.lt_floor_add_one _
      have hKr : Ks * (r : ℝ) ≤ j - x₀ := by
        have := mul_le_mul_of_nonneg_left hr1 hKspos.le
        rwa [mul_div_cancel₀ _ hKspos.ne'] at this
      have hK0 : 0 ≤ jointWindowSlopeConstant n Θ₁ Θ₂ :=
        le_trans zero_le_one (jointWindowSlopeConstant_pos n Θ₁ Θ₂)
      have hKle : jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤
          Ks * ((ρ : ℝ) + r + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      have hmargin : 1 + jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤ j := by
        have : 1 + Ks * ((ρ : ℝ) + r + 2) ≤ j := by
          have : 1 + Ks * ((ρ : ℝ) + r + 2) = x₀ + Ks * r := by
            simp only [x₀]; ring
          rw [this]; linarith
        linarith
      have hT := hPT β hβ n Θ₁ Θ₂ M hM J N lo hi hfitLo hfitHi k A ρ r hA
        (hmargin.trans hjLo) (hmargin.trans hjHi)
      refine hT.trans ?_
      -- exponential comparison
      have hcβ : 0 ≤ c * β := by positivity
      have hexp : Real.exp (-c * β * r) ≤ Real.exp (c * β) * Real.exp (γ * x₀) *
          Real.exp (-γ * j) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h3 : c * β * (((j - x₀) / Ks) - 1) ≤ c * β * r := by
          have : (j - x₀) / Ks - 1 ≤ r := by linarith
          exact mul_le_mul_of_nonneg_left this hcβ
        have h4 : c * β * ((j - x₀) / Ks) = γ * (j - x₀) := by
          simp only [γ]; field_simp
        nlinarith [h3, h4]
      have hpos : 0 ≤ (2 : ℝ) ^ A.card * (C * (A.card : ℝ)) := by positivity
      calc
        2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ) * Real.exp (-c * β * r)))
            = 2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ))) * Real.exp (-c * β * r) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ))) *
              (Real.exp (c * β) * Real.exp (γ * x₀) * Real.exp (-γ * j)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ B * Real.exp (-γ * j) := by
          simp only [B]
          have : 0 ≤ 2 * Real.exp (γ * x₀) * Real.exp (-γ * j) := by positivity
          nlinarith [this]
    · -- the exceptional case `j < x₀`: use the `ℓ¹` total-variation bound two
      push_neg at hbig
      haveI : IsProbabilityMeasure
          (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
            (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1) := by
        rw [isingErasureInterfaceWindowLaw_eq_gas β _ M hM A k.1]
        infer_instance
      have h2 : TV ≤ 2 := jointLimitTV_le_two _ _
      have hexp1 : 1 ≤ Real.exp (γ * (x₀ - j)) := Real.one_le_exp (by
        have : 0 < x₀ - j := by linarith
        positivity)
      have : 2 ≤ 2 * Real.exp (γ * x₀) * Real.exp (-γ * j) := by
        have : Real.exp (γ * x₀) * Real.exp (-γ * j) = Real.exp (γ * (x₀ - j)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, this]
        nlinarith
      have hBj : 2 * Real.exp (γ * x₀) * Real.exp (-γ * j) ≤ B * Real.exp (-γ * j) := by
        simp only [B]
        have h0 : 0 ≤ 2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ) * Real.exp (c * β))) *
            Real.exp (γ * x₀) * Real.exp (-γ * j) := by positivity
        nlinarith [h0]
      linarith
  · intro k
    haveI : IsProbabilityMeasure
        (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
          (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1) := by
      rw [isingErasureInterfaceWindowLaw_eq_gas β _ M hM A k.1]
      infer_instance
    exact tsum_nonneg fun _ => abs_nonneg _

/-- The periodic translation-covariance clause of the locality statement. -/
theorem contourKernelPeriodicTranslationCovariance_of_localityVersions
    (hLocal : IsingContourKernelLocalityVersionsStatement) :
    ContourKernelPeriodicTranslationCovarianceStatement := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrest⟩ := hLocal
  exact hrest.2.2

/- Statement — `isingJointWindow_translateSum_le`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]: "The estimate also compares the weights jointly with spins in a fixed rooted window `A`, with `C` replaced by `C_A` in total mass of the absolute difference").

Premise: `hcov : ContourKernelPeriodicTranslationCovarianceStatement` (see the statement of `isingJointWindow_translate_tv_le`).

Quantifier order: `β₀`; then `β ≥ β₀`, the slope bound `Ks ≥ 1`, the window `A` with coordinate
bound `ρ`; then a constant `C_A ≥ 0` (depending on `β, Ks, A, ρ` only); then every period triple
with slope constant at most `Ks`, every compatible matching, every rooted interface `J` and every
cutoff `N`: the sum over the admissible translates `k` (the subtype `PhysicalInterfaceBandShifts`)
of the total-variation distance between the finite-cylinder conditional window law at the
translate and the kernel window is at most `C_A`. The translates with index `j < x₀`, where
`x₀ = 1 + Ks (ρ + 2)`, are bounded by two (`jointLimitTV_le_two`, the total-variation bound in the
`ℓ¹` convention); the others, with buffer radius `⌊(j - x₀)/Ks⌋`, by
`isingJointWindow_translate_tv_le`; at most two translates share each index
(`sum_exp_neg_translateIndex_le`). -/

end TiltedIsing.Impl.Ising

end
