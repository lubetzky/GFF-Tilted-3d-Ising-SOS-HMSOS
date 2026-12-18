-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedScoreBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellChildShift

/-! # Summing the residual and shifted child bounds on the mixed word fibres -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the mixed scores with the receiving spatial weight and the same
complete-word degree reserve used in the residual defect estimate. -/
theorem sourcedMixedWordScore_weighted_sum_le_of_masses
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ) (κ s : ℝ) (hs : 0 < s) :
    let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
    let D (w : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance J (fun j => w (Fin.castAdd n j))
    let C (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepCovariance G (fun j => v (Fin.castAdd n j))
    let W (w : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (w (Fin.natAdd (q + q) i)).2))))
    let t := (4 / 5 : ℝ) ^ (q + q + n)
    let R (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        t * W (π ∘ v) * ‖jetKernelOneStepInputProduct a K v *
          (sourcedTreeLines a G h v *
            (sourcedResidualIntegral a h (D (π ∘ v)) - sourcedResidualIntegral a h (C v)))‖
    let S (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ a h G root m K eOut κ s v
    (∀ v : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      Summable (fun ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
        ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)‖)) →
    (∀ w h, ‖sourcedResidualIntegral a h (D w)‖ ≤ 1) →
    Summable R → Summable S →
    (∑ w : Fin (q + q + n) → JetLeg × Q[Γ],
      t * W w * ‖∑' v : SourcedWordFiber Γ w,
        sourcedMixedWordScore Γ a K G root m (D (π ∘ v.val)) v.val‖) ≤
      (∑' v, R v) + t * ∑' v, S v := by
  intro π D C W t R S hshift hJ hR hS
  have ht : 0 < t := by dsimp only [t]; positivity
  have hW (w) : 0 < W w := by dsimp only [W]; positivity
  have hb := sourcedWordFiber_weighted_sum_norm_le_of_mass Γ
    (fun v => sourcedMixedWordScore Γ a K G root m (D (π ∘ v)) v)
    (fun v => R v + t * S v) (hR.add (hS.mul_left t))
    (fun w => t * W w) (fun w => mul_pos ht (hW w))
  rw [← tsum_mul_left, ← hR.tsum_add (hS.mul_left t)]
  apply hb
  intro v
  refine (mul_le_mul_of_nonneg_left
    (sourcedMixedWordScore_norm_le_of_summable_of_residual Γ a K G root m
      (D (π ∘ v)) v (hJ _) (hshift v)) (mul_pos ht (hW _)).le).trans_eq ?_
  unfold R S
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [sourcedChildShiftScore, sourcedTreeLines, W, C, π, Function.comp_apply, norm_mul]
  ring

end TiltedIsing.Impl.RG
