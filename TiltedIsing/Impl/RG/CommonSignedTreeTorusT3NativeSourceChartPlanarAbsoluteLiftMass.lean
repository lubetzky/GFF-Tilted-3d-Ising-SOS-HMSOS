-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarHistoryBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellScoreChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedOutput
import Mathlib.Tactic

/-! # Absolute mass before the retained image sum -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem planarHistoryCoeff_norm {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    ‖sourcedHistoryCoeff a h‖ = 1 := by
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [sourcedHistoryCoeff, hε, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, norm_mul,
    firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one]

/-- The planar history bound also controls the weighted sum of norms
inside each complete-word fibre. It can therefore justify joint sums
over retained lifts and selected datums. -/
theorem sourcedPlanarWord_weighted_absolute_fibre_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n m₀ : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s) :
    let W (w : Fin (q + q + n) → JetLeg × Q[Γ]) := (s ^ 2)⁻¹ *
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (w (Fin.natAdd (q + q) i)).2))))
    let F := finiteVolumeBBFLiftedWordBulk a K G
    let M (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedLiftedHistoryMass a h G K e (κ + c) s v
    (∀ (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) h, ‖sourcedResidualIntegral a h
      (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i)))‖ ≤ 1) →
    Summable M →
    (∀ w, Summable (fun v : SourcedWordFiber Γ w => ‖F v.val‖)) ∧
    (∑ w, W w * ∑' v : SourcedWordFiber Γ w, ‖F v.val‖) ≤ ∑' v, M v := by
  intro W F M hGram hM
  let π (v : JetLeg × (ℤ × ℤ)) := (v.1, (v.2 : Q[Γ]))
  have hW (w) : 0 < W w := by dsimp only [W]; positivity
  have hdom (v) : W (π ∘ v) * ‖F v‖ ≤ M v := by
    dsimp only [F]
    rw [finiteVolumeBBFLiftedWordBulk, sourced_cumulant_eq_histories a heven, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW _).le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    rw [show jetKernelOneStepInputProduct a K v *
        (sourcedHistoryCoeff a h * (contractionCovarianceProduct _ h.2.val * _)) =
        sourcedHistoryCoeff a h * (jetKernelOneStepInputProduct a K v *
          sourcedTreeLines a G h v * sourcedResidualIntegral a h
            (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i)))) by
      unfold sourcedTreeLines
      ring, norm_mul, planarHistoryCoeff_norm, one_mul]
    exact sourcedPlanarHistory_weighted_norm_le Γ a h G K e eOut hOut κ c s hκ hc hs v
      (hGram v h)
  let Q := Fin (q + q + n) → JetLeg × Q[Γ]
  let E := Equiv.sigmaFiberEquiv (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) => π ∘ v)
  have hm (w : Q) (v : SourcedWordFiber Γ w) : W w * ‖F v.val‖ ≤ M v.val :=
    (le_of_eq (congrArg (fun t => W t * ‖F v.val‖) v.property.symm)).trans (hdom v.val)
  have hMW (w : Q) : Summable (fun v : SourcedWordFiber Γ w => M v.val) :=
    hM.comp_injective Subtype.val_injective
  have hFW (w : Q) : Summable (fun v : SourcedWordFiber Γ w => ‖F v.val‖) :=
    ((hMW w).div_const (W w)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun v => (le_div_iff₀ (hW w)).mpr ((mul_comm _ _).trans_le (hm w v)))
  refine ⟨hFW, ?_⟩
  calc
    _ ≤ ∑ w : Q, ∑' v : SourcedWordFiber Γ w, M v.val := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← tsum_mul_left]
      exact ((hFW w).mul_left (W w)).tsum_le_tsum (hm w) (hMW w)
    _ = ∑' v, M v := by
      have hE := E.summable_iff.mpr hM
      calc
        _ = ∑' v, (M ∘ E) v := by rw [hE.tsum_sigma, tsum_fintype]; rfl
        _ = _ := E.tsum_eq M

end TiltedIsing.Impl.RG
