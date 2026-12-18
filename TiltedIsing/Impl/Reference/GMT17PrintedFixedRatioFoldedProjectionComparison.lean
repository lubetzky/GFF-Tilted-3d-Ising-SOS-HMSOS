-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionReadout
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionScale
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutComparison
import Mathlib.Tactic

/-! # Summation of projection cuts on the mixed trees -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem foldedProjection_fastReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (carry : Bool) (fresh line j d : ℕ), j < d →
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let S (cut : ℕ) := (printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut).fastReadout D ζ d
        let m := foldedReceivingRadius carry (j + 2) * memory (3 / 4) (d + 1) (j + 2)
        (∀ ω i, ‖(S (j + 3)).slope ω i - (S (j + 2)).slope ω i‖ ≤ A * η * m) ∧
          ‖(S (j + 3)).quartic - (S (j + 2)).quartic‖ ≤ Q * η ^ 2 * m := by
  obtain ⟨A, Q, ε, hA, hQ, hε, H⟩ := printedFixedRatioFoldedProjectionCut_signedMass D
  refine ⟨ε, A, Q, hε, hA, hQ, ?_⟩
  intro η hη hε a w z ha hw hz carry fresh line j d hj ζ S m
  let n := d - (j + 1)
  have hl : j + 2 + n = d + 1 := by dsimp only [n]; omega
  let g (l : ℕ) := (printedFixedRatioFoldedLineCut D a w z fresh line).pair l
  let R (l : ℕ) := printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j l
  let Raw (l : ℕ) :=
    let t := infraredScale D l / 2
    let X := (JetKernel.tsum (printedFixedRatioTerminalFast (g l) (R l).2.1)).localReadout t
    let Y := (JetKernel.tsum (printedFixedRatioTerminalFast (g l) (R l).2.2)).localReadout t
    (∀ ω i, ‖Y.slope ω i - X.slope ω i‖ ≤ A * η * m) ∧ ‖Y.quartic - X.quartic‖ ≤ Q * η ^ 2 * m
  obtain ⟨hs, hq, ⟨F⟩, κ, b, hκ, hb, hC, hT, hN⟩ :=
    H η hη hε a w z ha hw hz carry fresh line j n
  let l := j + 2 + n
  let N := printedFixedRatioTerminalMarks (g l) (R l).2.1 (R l).2.2
    (printedFixedRatioFoldedProjectionCut_descendants D a w z carry fresh line j n).2
  have ht : infraredScale D (l + 1) = infraredScale D l / 2 := infraredScale_succ D l
  rw [ht] at hC hT
  have hN' (i : _) : (N i).FiniteAt κ b (infraredScale D l / 2) :=
    (congrArg (fun t => (N i).FiniteAt κ b t) ht).mp (hN i)
  have e (c : ℝ) : c * (foldedReceivingRadius carry (j + 2) * memory (3 / 4) l (j + 2)) = c * m := by
    change c * (foldedReceivingRadius carry (j + 2) * memory (3 / 4) (j + 2 + n) (j + 2)) = _
    rw [hl]
  rw [e (A * η)] at hs
  rw [e (Q * η ^ 2)] at hq
  have hm : 0 ≤ m := by exact mul_nonneg (foldedReceivingRadius_nonneg carry _) (by unfold memory; positivity)
  have hr : Raw l :=
    lineFibre_localReadout_sub_le (s := infraredScale D l / 2) F hκ hb
      (half_pos (div_pos D.dStar.property (by positivity))) (by positivity) (by positivity)
      hC hT hN' hs hq
  have hr' : Raw (d + 1) := hl ▸ hr
  obtain ⟨hX, hY⟩ := printedFixedRatioFoldedProjectionCut_sides_fastReadout D a w z carry fresh line j d hj
  dsimp only [Raw, g, R] at hr'
  dsimp only at hX hY
  rw [hX, hY] at hr'
  exact hr'

/-- An adjacent receiving replacement, observed before the outgoing
divisor, keeps both birth radii and three-quarter memory in the scalar
and raw-quartic readouts of the full mixed trees. -/
theorem printedFixedRatioFoldedProjectionCut_rawReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (carry : Bool) (fresh line j d : ℕ), j < d →
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let S (cut : ℕ) := (printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut).rawReadout D ζ d
        let m := foldedReceivingRadius carry (j + 2) * memory (3 / 4) (d + 1) (j + 2)
        (∀ ω i, ‖(S (j + 3)).slope ω i - (S (j + 2)).slope ω i‖ ≤ A * η * m) ∧
          ‖(S (j + 3)).quartic - (S (j + 2)).quartic‖ ≤ Q * η ^ 2 * m := by
  obtain ⟨ε₀, A, Q, hε₀, hA, hQ, H⟩ := foldedProjection_fastReadout_sub_le D
  obtain ⟨ε₁, hε₁, HS⟩ := printedFixedRatioFoldedProjectionCut_rawReadout_split D
  refine ⟨min ε₀ ε₁, A, Q, lt_min hε₀ hε₁, hA, hQ, ?_⟩
  intro η hη hε a w z ha hw hz carry fresh line j d hj ζ S m
  let T (cut : ℕ) := printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut
  let B := ((T (j + 2)).fresh (d + 1)).localReadout (infraredScale D (d + 2))
  let F (cut : ℕ) := (T cut).fastReadout D ζ d
  have split (cut : ℕ) :
      jetFlowLocalEncode (S cut) = jetFlowLocalEncode B + jetFlowLocalEncode (F cut) :=
    HS η hη (hε.trans (min_le_right _ _)) a w z ha hw hz carry fresh line cut d
  obtain ⟨hS, hQ⟩ := H η hη (hε.trans (min_le_left _ _)) a w z ha hw hz carry fresh line j d hj
  constructor
  · intro ω i
    have eqSlope (cut : ℕ) : (S cut).slope ω i = B.slope ω i + (F cut).slope ω i :=
      congrArg (fun x : JetFlowLocalVector => x.2.1 ω i) (split cut)
    rw [eqSlope, eqSlope, add_sub_add_left_eq_sub]
    exact hS ω i
  · have eqQuartic (cut : ℕ) : (S cut).quartic = B.quartic + (F cut).quartic :=
      congrArg (fun x : JetFlowLocalVector => x.2.2) (split cut)
    rw [eqQuartic, eqQuartic, add_sub_add_left_eq_sub]
    exact hQ

end TiltedIsing.Impl.Reference.GMT17Printed
