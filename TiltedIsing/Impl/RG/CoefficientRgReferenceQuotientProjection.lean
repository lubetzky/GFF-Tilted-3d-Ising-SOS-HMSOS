-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
import Mathlib.Tactic

/-! # Exterior projection in the weighted quotient reference chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Alternating the twisted ordered rows is contractive in the
full anchored row norm. -/
theorem referenceQuotientAlternating_rowNorm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hs : 0 < s)
    (K : FiniteVolumeJetRows Γ) :
    finiteVolumeJetRowNorm Γ (fun n => finiteVolumeBBFAlternatingRow Γ τ (K n)) κ ρ s ≤
      finiteVolumeJetRowNorm Γ K κ ρ s := by
  classical
  unfold finiteVolumeJetRowNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply mul_le_mul_right
  simp_rw [tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg, ← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    exact finiteVolumeBBFAlternatingRow_weighted_le Γ τ hτ κ s hs.le (K n)
  all_goals
    intro a _
    positivity

/-- Exterior projection on the full weighted quotient chart is a
complex-linear contraction. In particular it passes through the
signed winding series without changing the error bound. The
permutation acts in the twisted gauge and uses the same anchored
spatial diameter as the original chart (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def coefficientRgReferenceQuotientProjection
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    FiniteVolumeJetChart Γ →L[ℂ] FiniteVolumeJetChart Γ := by
  let F (u : FiniteVolumeJetChart Γ) : FiniteVolumeJetRows Γ :=
    fun n => finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n)
  have hnorm (u : FiniteVolumeJetChart Γ) :
      finiteVolumeJetRowNorm Γ (F u) κ ρ s ≤ ENNReal.ofReal ‖u‖ :=
    (referenceQuotientAlternating_rowNorm_le Γ τ hτ κ ρ s hs _).trans_eq
      (finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u)
  let T (u : FiniteVolumeJetChart Γ) :=
    finiteVolumeJetChartEncode Γ κ ρ s hρ hs (F u) ((hnorm u).trans_lt ENNReal.ofReal_lt_top)
  have hT (u : FiniteVolumeJetChart Γ) : finiteVolumeJetChartDecode Γ κ ρ s (T u) = F u :=
    finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs _ _
  let L : FiniteVolumeJetChart Γ →ₗ[ℂ] FiniteVolumeJetChart Γ :=
    { toFun := T
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        obtain ⟨n, a, x⟩ := i
        let w : ℂ := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩
        change w * F (u + v) n a x = w * F u n a x + w * F v n a x
        simp only [F, finiteVolumeBBFAlternatingRow, finiteVolumeJetChartDecode, lp.coeFn_add,
          Pi.add_apply, add_div, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        apply lp.ext
        funext i
        obtain ⟨n, a, x⟩ := i
        let w : ℂ := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩
        let G (b : Fin (n + 2) → JetLeg) (y : Fin (n + 1) → Q[Γ]) :=
          ∏ j, finiteVolumeBBFLegGauge Γ τ (b j.succ).1 (y j)
        let E := Equiv.Perm (Fin (n + 2))
        let A (σ : E) := (Equiv.Perm.sign σ : ℂ) * (G a x)⁻¹ *
          G (a ∘ σ) (finiteVolumeBBFReanchorPermutation σ x)
        let f (v : FiniteVolumeJetChart Γ) (σ : E) :=
          finiteVolumeJetChartDecode Γ κ ρ s v n (a ∘ σ)
            (finiteVolumeBBFReanchorPermutation σ x)
        have hf (σ : E) : f (c • u) σ = c * f u σ := by
          simp only [f, finiteVolumeJetChartDecode, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, mul_div_assoc]
        have hF (v : FiniteVolumeJetChart Γ) :
            F v n a x = ((n + 2).factorial : ℂ)⁻¹ * ∑ σ : E, A σ * f v σ := by
          unfold F finiteVolumeBBFAlternatingRow
          simp only [A, G, f, mul_assoc]
          rfl
        change w * F (c • u) n a x = c * (w * F u n a x)
        rw [hF, hF]
        simp_rw [hf, mul_left_comm (A _) c, ← Finset.mul_sum]
        ring }
  refine L.mkContinuous 1 (fun u => ?_)
  change ‖T u‖ ≤ 1 * ‖u‖
  rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    ← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs, hT]
  exact hnorm u

/-- Decoding the projected chart gives the exterior projection of
the actual signed quotient coefficients in every degree. -/
theorem coefficientRgReferenceQuotientProjection_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) :
    finiteVolumeJetChartDecode Γ κ ρ s
      (coefficientRgReferenceQuotientProjection Γ τ hτ κ ρ s hρ hs u) =
    fun n => finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n) := by
  let K : FiniteVolumeJetRows Γ :=
    fun n => finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n)
  have hK : finiteVolumeJetRowNorm Γ K κ ρ s < ⊤ :=
    (referenceQuotientAlternating_rowNorm_le Γ τ hτ κ ρ s hs _).trans_lt
      ((finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u).trans_lt ENNReal.ofReal_lt_top)
  change finiteVolumeJetChartDecode Γ κ ρ s
    (finiteVolumeJetChartEncode Γ κ ρ s hρ hs K hK) = K
  exact finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs K hK

/-- Every projected chart difference inherits the original norm
bound, with constant one in the same scale and degree weights. -/
theorem coefficientRgReferenceQuotientProjection_sub_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u v : FiniteVolumeJetChart Γ) :
    let T := coefficientRgReferenceQuotientProjection Γ τ hτ κ ρ s hρ hs
    ‖T u - T v‖ ≤ ‖u - v‖ := by
  intro T
  rw [← map_sub, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    ← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs (T (u - v)),
    coefficientRgReferenceQuotientProjection_decode]
  exact (referenceQuotientAlternating_rowNorm_le Γ τ hτ κ ρ s hs _).trans_eq
    (finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs (u - v))

end TiltedIsing.Impl.RG
