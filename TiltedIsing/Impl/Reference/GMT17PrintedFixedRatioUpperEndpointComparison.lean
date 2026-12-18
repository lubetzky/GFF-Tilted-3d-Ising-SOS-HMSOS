-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpointMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFreshComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFastTransport
import Mathlib.Tactic

/-! # Uniform comparison for removing the printed product-top seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem upperEndpoint_sides_fastReadout (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut d : ℕ) :
    let l := d + 1
    let t := infraredScale D l / 2
    let R := printedFixedRatioUpperEndpoint_sides D a w z fresh cut l
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let C := printedFixedRatioFoldedLineCut D 0 w z fresh cut
    let P := printedFixedRatioFoldedLineCut D a w z fresh cut
    let g := P.pair l
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t = C.fastReadout D ζ d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t = P.fastReadout D ζ d := by
  intro l t R ζ C P g
  let X := C.input ζ d
  let Y := P.input ζ d
  let h := printedFixedRatioUpperEndpoint_seed_index D a w z fresh cut
  let e : X.Ix = Y.Ix := congrArg (fun I : Type => Unit ⊕ I) (C.inherit_index_eq P h ζ d)
  have hLeft : R.2.1 = X.term := by
    simp only [R, l, X, C, ζ, printedFixedRatioUpperEndpoint_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have hRight : R.2.2 = Y.term ∘ Equiv.cast e := by
    simp only [R, l, Y, C, P, ζ, printedFixedRatioUpperEndpoint_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have ht : t = infraredScale D (d + 2) := (infraredScale_succ D l).symm
  constructor
  · rw [hLeft, ht]
    rfl
  · rw [hRight]
    change (JetKernel.tsum (printedFixedRatioTerminalFast g (Y.term ∘ Equiv.cast e))).localReadout t = _
    rw [terminalFast_tsum_equiv X Y e g, ht]
    rfl

/-- Removing the bare product-top seed from the actual folded schedule
costs one activity in the scalar and two in the raw quartic.
All fresh insertions, positive lines and projections are shared. -/
theorem printedFixedRatioUpperEndpoint_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ fresh cut d : ℕ,
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let C := (printedFixedRatioFoldedLineCut D 0 w z fresh cut).rawReadout D ζ d
          let P := (printedFixedRatioFoldedLineCut D a w z fresh cut).rawReadout D ζ d
          (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 1) ∧
            ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 1 := by
  obtain ⟨A, Q, ε₁, hA, hQ, hε₁, H⟩ := printedFixedRatioUpperEndpoint_signedMass E
  obtain ⟨ε₂, hε₂, HS⟩ := printedFixedRatioFoldedLineCut_rawReadout_split E
  refine ⟨min ε₁ ε₂, A, Q, lt_min hε₁ hε₂, hA, hQ, ?_⟩
  intro D η hη hε a w z ha hw hz fresh cut d ζ C P
  let S (a : ℝ) := printedFixedRatioFoldedLineCut E a w z fresh cut
  let l := d + 1
  let t := infraredScale E l / 2
  let R := printedFixedRatioUpperEndpoint_sides E a w z fresh cut l
  let M := printedFixedRatioUpperEndpoint_descendants E a w z fresh cut d
  let g := (S a).pair l
  let N := printedFixedRatioTerminalMarks g R.2.1 R.2.2 M.2
  let m := memory (3 / 4) l 1
  have hm : 0 ≤ m := by unfold m memory; positivity
  obtain ⟨hS, hQuartic, ⟨F⟩, κ, b, hκ, hb, hC, hP, hN⟩ :=
    H η hη (hε.trans (min_le_left _ _)) a w z ha hw hz fresh cut d
  have ht : infraredScale E (d + 2) = t := infraredScale_succ E l
  rw [ht] at hC hP
  have hN' (i : _) : (N i).FiniteAt κ b t :=
    (congrArg (fun s => (N i).FiniteAt κ b s) ht).mp (hN i)
  have h := lineFibre_localReadout_sub_le (s := t) F hκ hb
    (half_pos (div_pos E.dStar.property (by positivity)))
    (show 0 ≤ A * η * m by positivity) (show 0 ≤ Q * η ^ 2 * m by positivity)
    hC hP hN' hS hQuartic
  obtain ⟨hLeft, hRight⟩ := upperEndpoint_sides_fastReadout E a w z fresh cut d
  dsimp only at h hLeft hRight
  rw [hLeft, hRight] at h
  have hC' : (C.slope, C.quartic) =
      (((S 0).rawReadout E ζ d).slope, ((S 0).rawReadout E ζ d).quartic) :=
    printedFixedRatioFoldedLineCut_rawReadout_eq D E 0 w z fresh cut d
  have hP' : (P.slope, P.quartic) =
      (((S a).rawReadout E ζ d).slope, ((S a).rawReadout E ζ d).quartic) :=
    printedFixedRatioFoldedLineCut_rawReadout_eq D E a w z fresh cut d
  let B := ((S a).fresh l).localReadout (infraredScale E (d + 2))
  have hSplit (u : ℝ) (hu : |u| ≤ η) :
      jetFlowLocalEncode ((S u).rawReadout E ζ d) =
        jetFlowLocalEncode B + jetFlowLocalEncode ((S u).fastReadout E ζ d) :=
    HS η hη (hε.trans (min_le_right _ _)) u w z hu hw hz fresh cut d
  have hz₀ : |(0 : ℝ)| ≤ η := by simpa using hη
  constructor
  · intro ω i
    have hs (u : ℝ) (hu : |u| ≤ η) :
        ((S u).rawReadout E ζ d).slope ω i =
          B.slope ω i + ((S u).fastReadout E ζ d).slope ω i :=
      congrArg (fun x : JetFlowLocalVector => x.2.1 ω i) (hSplit u hu)
    have hp : P.slope = ((S a).rawReadout E ζ d).slope := congrArg Prod.fst hP'
    have hc : C.slope = ((S 0).rawReadout E ζ d).slope := congrArg Prod.fst hC'
    rw [hp, hc, hs a ha, hs 0 hz₀, add_sub_add_left_eq_sub]
    exact h.1 ω i
  · have hq (u : ℝ) (hu : |u| ≤ η) :
        ((S u).rawReadout E ζ d).quartic = B.quartic + ((S u).fastReadout E ζ d).quartic :=
      congrArg (fun x : JetFlowLocalVector => x.2.2) (hSplit u hu)
    have hp : P.quartic = ((S a).rawReadout E ζ d).quartic := congrArg Prod.snd hP'
    have hc : C.quartic = ((S 0).rawReadout E ζ d).quartic := congrArg Prod.snd hC'
    rw [hp, hc, hq a ha, hq 0 hz₀, add_sub_add_left_eq_sub]
    exact h.2

/-- The fresh carry, positive line and printed upper-endpoint changes
can be made consecutively on the same schedules. The outgoing scalar
and raw-quartic bounds are uniform over the receiver data and depth. -/
theorem printedFixedRatioFoldedLineFreshUpper_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ d : ℕ,
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
          let T := (printedFixedRatioFoldedLineCut D 0 w z (d + 2) (d + 2)).rawReadout D ζ d
          (∀ ω i, ‖T.slope ω i - P.slope ω i‖ ≤ A * η * memory (1 / 2) d 0) ∧
            ‖T.quartic - P.quartic‖ ≤ Q * η ^ 2 * memory (1 / 2) d 0 := by
  obtain ⟨ε₁, A₁, Q₁, hε₁, hA₁, hQ₁, H₁⟩ :=
    printedFixedRatioFoldedLineFresh_rawReadout_comparison_uniform E
  obtain ⟨ε₂, A₂, Q₂, hε₂, hA₂, hQ₂, H₂⟩ :=
    printedFixedRatioUpperEndpoint_rawReadout_comparison_uniform E
  refine ⟨min ε₁ ε₂, A₁ + A₂, Q₁ + Q₂, lt_min hε₁ hε₂, by positivity, by positivity, ?_⟩
  intro D η hη hε a w z ha hw hz d ζ P T
  let M := (printedFixedRatioFoldedLineCut D a w z (d + 2) (d + 2)).rawReadout D ζ d
  have h₁ := H₁ D η hη (hε.trans (min_le_left _ _)) a w z ha hw hz d
  have h₂ := H₂ D η hη (hε.trans (min_le_right _ _)) a w z ha hw hz (d + 2) (d + 2) d
  have hMem₁ : memory (1 / 2) (d + 1) 0 ≤ memory (1 / 2) d 0 := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    linarith
  have hMem₂ : memory (3 / 4) (d + 1) 1 ≤ memory (1 / 2) d 0 := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    nlinarith only [Nat.cast_nonneg (α := ℝ) d]
  constructor
  · intro ω i
    calc
      _ ≤ ‖T.slope ω i - M.slope ω i‖ + ‖M.slope ω i - P.slope ω i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₂ * η * memory (1 / 2) d 0 + A₁ * η * memory (1 / 2) d 0 :=
        add_le_add ((norm_sub_rev _ _).le.trans
          ((h₂.1 ω i).trans (mul_le_mul_of_nonneg_left hMem₂ (by positivity))))
          ((h₁.1 ω i).trans (mul_le_mul_of_nonneg_left hMem₁ (by positivity)))
      _ = _ := by ring
  · calc
      _ ≤ ‖T.quartic - M.quartic‖ + ‖M.quartic - P.quartic‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Q₂ * η ^ 2 * memory (1 / 2) d 0 + Q₁ * η ^ 2 * memory (1 / 2) d 0 :=
        add_le_add ((norm_sub_rev _ _).le.trans
          (h₂.2.trans (mul_le_mul_of_nonneg_left hMem₂ (by positivity))))
          (h₁.2.trans (mul_le_mul_of_nonneg_left hMem₁ (by positivity)))
      _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
