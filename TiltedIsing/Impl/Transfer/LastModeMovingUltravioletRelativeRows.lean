-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout

/-! # Anchoring the moving ultraviolet site coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Quotient site coefficients before anchoring. The slot order is the
order of the Grassmann word, and the coefficient includes its sign. -/
abbrev LastModeUltravioletSiteRows (Γ : AddSubgroup (ℤ × ℤ)) :=
  (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ

/-- Put the first slot at the origin. Undo the relative-leg gauge during
encoding and convert the site-word normalization to the chart factorial. -/
@[expose] noncomputable def lastModeUltravioletRelativeRows
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (K : LastModeUltravioletSiteRows Γ) : FiniteVolumeJetRows Γ :=
  fun n a x => ((n + 2).factorial : ℂ) * K n a (Fin.cons 0 x) /
    ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)

/-- Anchoring introduces no size loss. The factorial cancels the
corresponding factor in the weighted chart. -/
theorem lastModeUltravioletRelativeRows_norm
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1)
    (K : LastModeUltravioletSiteRows Γ) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    ‖lastModeUltravioletRelativeRows Γ τ K n a x‖ =
      ((n + 2).factorial : ℝ) * ‖K n a (Fin.cons 0 x)‖ := by
  rw [lastModeUltravioletRelativeRows, norm_div, norm_mul, Complex.norm_natCast, norm_prod]
  simp only [finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one, div_one]

/-- The weighted chart norm is the anchored site mass with its usual
engineering and distance weights. The factor from ordered words
cancels exactly, including for high retained degree. -/
theorem lastModeUltravioletRelativeRows_weightedNorm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (K : LastModeUltravioletSiteRows Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ (lastModeUltravioletRelativeRows Γ τ K) κ ρ s =
      ∑' i : FiniteVolumeJetIndex Γ,
        ENNReal.ofReal ((ρ ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
          (s ^ jetWordOrder i.2.1 *
            Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))) *
          ‖K i.1 i.2.1 (Fin.cons 0 i.2.2)‖) := by
  rw [finiteVolumeJetRowNorm_eq_chart_sum Γ _ κ ρ s hρ hs]
  apply tsum_congr
  intro i
  rw [lastModeUltravioletRelativeRows_norm Γ τ hτ]
  congr 1
  unfold finiteVolumeJetChartWeight
  have hf : ((i.1 + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- A full quotient word is determined by its relative displacements and
its first site. -/
private def ultravioletSiteAnchorEquiv (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) :
    ((Fin (n + 1) → Q[Γ]) × Q[Γ]) ≃ (Fin (n + 2) → Q[Γ]) where
  toFun xt := fun i => (Fin.cons 0 xt.1 : Fin (n + 2) → Q[Γ]) i + xt.2
  invFun z := (fun j => z j.succ - z 0, z 0)
  left_inv xt := by
    apply Prod.ext
    · funext j
      simp
    · simp
  right_inv z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

set_option backward.isDefEq.respectTransparency false in
/-- The relative rows evaluate to the complete finite site-word sum.
The covariance expansion may be grouped by the first surviving site
without changing any Grassmann sign or Fourier gauge. -/
theorem lastModeUltravioletRelativeRows_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (K : LastModeUltravioletSiteRows Γ)
    (hbalance : ∀ n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ z, K n a z = 0)
    (htranslate : ∀ n a z (t : Q[Γ]), K n a (fun i => z i + t) = K n a z)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let rows := lastModeUltravioletRelativeRows Γ τ K
    ∀ hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤,
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
      (finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin) =
    ∑ n ∈ Finset.range (2 * d), ∑ α : Fin (n + 2) → Fin 4,
      ∑ m : Fin (n + 2) → JetMultiIndex, ∑ z : Fin (n + 2) → Q[Γ],
        K n (fun i => (α i, m i)) z • ExteriorAlgebra.ιMulti ℂ (n + 2)
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (α i) (m i) (z i)) := by
  intro τ rows hfin
  have hτ (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hbal (n : ℕ) (α : Fin (n + 2) → Fin 4) (h : ¬ InfraredBalancedLabels α)
      (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
      rows n (fun i => (α i, m i)) x = 0 := by
    rw [show rows n (fun i => (α i, m i)) x =
      lastModeUltravioletRelativeRows Γ τ K n (fun i => (α i, m i)) x from rfl,
      lastModeUltravioletRelativeRows, hbalance n (fun i => (α i, m i)) h]
    simp
  unfold finiteVolumeBBFGridChartPolynomial
  rw [finiteVolumeJetChartDecode_encode,
    finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ _ _ rows hbal]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro α _
  have hcard : (Fintype.card Q[Γ] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactorial : ((n + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hweight : ((Fintype.card Q[Γ] : ℂ) / (n + 2).factorial) /
      (Fintype.card Q[Γ] : ℂ) = ((n + 2).factorial : ℂ)⁻¹ := by
    field_simp
  rw [hweight]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  let a := fun i => (α i, m i)
  let word (z : Fin (n + 2) → Q[Γ]) := ExteriorAlgebra.ιMulti ℂ (n + 2)
    (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
      (α i) (m i) (z i))
  let e := ultravioletSiteAnchorEquiv Γ n
  conv_rhs => rw [← e.sum_comp (fun z => K n a z • word z), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let u := ∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    exact norm_ne_zero_iff.mp (by rw [finiteVolumeBBFLegGauge_norm Γ τ hτ]; exact one_ne_zero)
  have hcoeff :
      ((n + 2).factorial : ℂ)⁻¹ * (rows n a x * u) = K n a (Fin.cons 0 x) := by
    change ((n + 2).factorial : ℂ)⁻¹ *
      ((((n + 2).factorial : ℂ) * K n a (Fin.cons 0 x) / u) * u) = _
    rw [div_mul_cancel₀ _ hu, ← mul_assoc, inv_mul_cancel₀ hfactorial, one_mul]
  change (∑ t : Q[Γ], ((n + 2).factorial : ℂ)⁻¹ • ((rows n a x * u) • word (e (x, t)))) =
    ∑ t : Q[Γ], K n a (e (x, t)) • word (e (x, t))
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_smul, hcoeff, show K n a (e (x, t)) = K n a (Fin.cons 0 x) from htranslate n a _ t]

end TiltedIsing.Impl.Transfer
