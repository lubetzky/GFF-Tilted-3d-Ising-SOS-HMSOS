-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedOutput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedIdentity

/-! # Mixed score bounds in receiving chart units -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The receiving chart of the mixed score uses the ordinary selected
chart prefactor and the sum of the residual and child-shift masses.
The complete-word reserve is charged once. -/
theorem sourcedBBFChart_mixedScore_norm_le_of_masses
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (σ κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ) (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) :
    let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
    let D (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance J (fun j => w (Fin.castAdd (n + 2) j))
    let C (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepCovariance G (fun j => v (Fin.castAdd (n + 2) j))
    let t := (4 / 5 : ℝ) ^ (q + q + (n + 2))
    let R (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :=
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        t * ((s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
          (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => (π (v (Fin.natAdd (q + q) i))).2))))) *
        ‖jetKernelOneStepInputProduct a K v *
          (sourcedTreeLines a G h v *
            (sourcedResidualIntegral a h (D (π ∘ v)) - sourcedResidualIntegral a h (C v)))‖
    let S (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ a h G root m K eOut κ s v
    let M (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) :=
      ∑' v : SourcedWordFiber Γ w, sourcedMixedWordScore Γ a K G root m (D (π ∘ v.val)) v.val
    let U (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) :=
      jetKernelOneStepDatumNormalization a * ∑ z : Fin (q + q) → JetLeg × Q[Γ],
        M (Fin.append z (fun j => (α j, y j)))
    let P (α : Fin (n + 2) → JetLeg) :=
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹
    (∀ v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ),
      Summable (fun ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
        ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)‖)) →
    (∀ w h, ‖sourcedResidualIntegral a h (D w)‖ ≤ 1) → Summable R → Summable S →
    t * ‖sourcedJetChartOfDegree Γ (fun i => (eOut i : Q[Γ])) σ κ ρ (s / 2)
      hρ (by positivity) n (fun α y => P α * U α y)‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
        (Real.sqrt cΓ / ρ) ^ (2 * q) * (s / 2) ^ (2 - σ)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * ((∑' v, R v) + t * ∑' v, S v) := by
  intro π D C t R S M U P hshift hJ hR hS
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  exact sourcedBBFChart_norm_le_of_weighted_word_mass Γ (fun i => (eOut i : Q[Γ]))
    σ κ ρ s cΓ hκ hρ hs hcΓ ζ hζ heven a M t _ ht
    (sourcedMixedWordScore_weighted_sum_le_of_masses Γ a K G J root m eOut κ s hs hshift hJ hR hS)

end TiltedIsing.Impl.RG
