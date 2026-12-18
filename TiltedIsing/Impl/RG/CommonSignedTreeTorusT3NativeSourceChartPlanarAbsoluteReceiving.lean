-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteLiftMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedOutput
import Mathlib.Tactic

/-! # The absolute selected planar contraction in the receiving norm -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the absolute complete-word mass over lifts and internal quotient
positions before encoding it in the receiving norm. The connected and
incoming factorials are those of the signed chart. -/
theorem sourcedBBFRescaledRowChart_absoluteLift_norm_le_of_historyMass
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
          jetKernelOneStepDatumNormalization a *
            (((∑ z : Fin (q + q) → JetLeg × Q[Γ],
              ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
                ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖) : ℝ) : ℂ))‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
        (Real.sqrt cg / ρ) ^ (2 * q)) / ∏ i, ((a.words i).length.factorial : ℝ)) * ∑' v, M v := by
  intro M hGram hM
  obtain ⟨_, hMass⟩ := sourcedPlanarWord_weighted_absolute_fibre_mass_le Γ a heven G K e eOut hOut
    κ c s hκ hc hs hGram hM
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      let F (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) : ℂ :=
        (∑' v : SourcedWordFiber Γ w, ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖ : ℝ)
      have hF (w) : ‖F w‖ = ∑' v : SourcedWordFiber Γ w,
          ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖ := by
        dsimp only [F]
        rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      have h :=
        sourcedBBFChart_norm_le_of_weighted_word_mass Γ (fun i => (eOut i : Q[Γ]))
          2 κ ρ s cg hκ hρ hs hcg ζ hζ hn_even a F
          1 (∑' v, M v) zero_le_one (by simpa only [one_mul, hF] using hMass)
      change ‖sourcedJetChartOfDegree Γ (fun i => (eOut i : Q[Γ])) 2 κ ρ (s / 2)
        hρ (by positivity) n _‖ ≤ _
      simpa only [one_mul, sub_self, Real.rpow_zero, mul_one, ← Complex.ofReal_sum, mul_assoc, F]
        using h

end TiltedIsing.Impl.RG
