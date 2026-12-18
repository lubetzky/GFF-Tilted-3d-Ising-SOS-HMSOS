-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightNonterminalCurvature
import Mathlib.Tactic

/-! # The full curvature comparison on the equal-weight HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- All curvature marks on the physical equal-weight chart are bounded
by the same coefficient and decay profile, with the terminal field
ratio included at every scale. This discharges the marked-shell input
of `sourceCriticalComplexNonreferenceBeta_le_of_shellMarks` on that
chart (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_curvatureMarks_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j k, k ≤ j → ∀ (t : ℝ), t ∈ Set.Icc 0 1 → ∃ v : JetFlowLocalVector,
              HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
                (criticalComplexScalarHistory D l) j k (u : ℂ)) v (Set.Icc 0 1) t ∧
              ‖v‖ ≤ C * e * (jetFlowDecay ^ (j - k) * (A.s.val * (2 / 3 : ℝ) ^ k)) := by
  obtain ⟨S₀, r₀, C₀, hS₀, hr₀, hC₀, hterminal⟩ := hmsosEqualWeight_terminalCurvatureMark_of_witness W
  obtain ⟨S₁, r₁, C₁, hS₁, hr₁, hC₁, hnonterminal⟩ := hmsosEqualWeight_nonterminalCurvatureMark_of_witness W
  have hq : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  let C := max C₀ (C₁ / jetFlowDecay)
  refine ⟨min S₀ S₁, min r₀ r₁, C, lt_min hS₀ hS₁, lt_min hr₀ hr₁,
    hC₀.trans_le (le_max_left _ _), ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi l e he her hl j k hj t ht
  obtain rfl | hlt := hj.eq_or_lt
  · obtain ⟨v, hv, hvb⟩ := hterminal A hW hb (hs.trans (min_le_left _ _)) y D hscale
      hsymbol hmap hchi l e he (her.trans (min_le_left _ _)) hl k t ht
    refine ⟨v, hv, hvb.trans ?_⟩
    rw [Nat.sub_self, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
      (by positivity [A.s.property])
  · let n := j - (k + 1)
    have heq : k + 1 + n = j := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
    have hjk : j - k = n + 1 := by omega
    obtain ⟨v, hv, hvb⟩ := hnonterminal A hW hb (hs.trans (min_le_right _ _)) y D hscale
      hsymbol hmap hchi l e he (her.trans (min_le_right _ _)) hl k n t ht
    rw [heq] at hv
    refine ⟨v, hv, hvb.trans ?_⟩
    calc
      _ = (C₁ / jetFlowDecay) * e * (jetFlowDecay ^ (n + 1) * (A.s.val * (2 / 3 : ℝ) ^ k)) := by
        rw [pow_succ]
        field_simp [hq.ne']
      _ ≤ _ := by
        rw [hjk]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
          (by positivity [A.s.property])

end TiltedIsing.Impl.RG
