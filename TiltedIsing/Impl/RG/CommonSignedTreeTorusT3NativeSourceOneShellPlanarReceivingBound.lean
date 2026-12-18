-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDatumBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedOutput
import Mathlib.Tactic

/-! # Engineering factors of the unsubtracted planar chart -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed planar contraction at positive output degree, folded into
the same quotient chart as the physical torus datum. The input factorials
remain after cancellation of the receiving degree factorial. -/
theorem sourcedBBFRescaledRowChart_planar_norm_le_of_historyMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n m₀ : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (hn : 2 ≤ n) (hn_even : Even n)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c ρ s cg : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ) (hs : 0 < s)
    (hcg : 0 < cg) (ζ : ℂ) (hζ : ζ ≠ 0) :
    let M (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedLiftedHistoryMass a h G K e (κ + c) s v
    (∀ (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) h, ‖sourcedResidualIntegral a h
      (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i)))‖ ≤ 1) →
    Summable M →
    ‖sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
        (r := r) (q := q) hn (fun α x =>
          ∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
            jetKernelOneStepNormalizedContraction a G K α y.val)‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
        (Real.sqrt cg / ρ) ^ (2 * q)) / ∏ i, ((a.words i).length.factorial : ℝ)) * ∑' v, M v := by
  intro M hGram hM
  have ⟨hF, hMass⟩ := sourcedPlanarWord_weighted_mass_le Γ a heven G K e eOut hOut
    κ c s hκ hc hs hGram hM
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      simp_rw [← sourcedLiftedWordBulk_sum_eq_periodizedContraction Γ a K G _
        _ (fun z => hF (Fin.append z _))]
      dsimp only [sourcedBBFRescaledRowChart]
      simpa only [one_mul, sub_self, Real.rpow_zero, mul_one] using
        sourcedBBFChart_norm_le_of_weighted_word_mass Γ (fun i => (eOut i : Q[Γ]))
          2 κ ρ s cg hκ hρ hs hcg ζ hζ hn_even a
          (fun w => ∑' v : SourcedWordFiber Γ w, finiteVolumeBBFLiftedWordBulk a K G v.val)
          1 (∑' v, M v) zero_le_one (by simpa only [one_mul] using hMass)

end TiltedIsing.Impl.RG
