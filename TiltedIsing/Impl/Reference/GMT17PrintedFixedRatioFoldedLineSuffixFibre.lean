-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSuffixMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSeedFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import Mathlib.Tactic

/-! # Signed line descendants on the actual ordered suffix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- After a line replacement, the signed difference of the terminal
fast roots is the fibre sum of its descendants. The starting condition
is finiteness of the two unmarked birth outputs, with all later
finiteness stated on the actual cuts and their marked suffix. -/
theorem printedFixedRatioFoldedLineCut_terminalFibre_of_finiteAt (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh j n : ℕ) {κ b c₁ cΓ : ℝ},
      0 < κ → κ ≤ cap → 0 < b →
      let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
      let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
      let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
      let U := S.input ζ j
      let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j
      let M := printedFixedRatioFoldedLineCut_descendants D a w z fresh j
      let g := printedFixedRatioReceivingPair D w z
      (∀ k, ‖ζ k - 1‖ ≤ 1 / 96) →
      (∀ u : ℂ, ‖u - 1‖ ≤ 1 / 96 →
        (2 * ‖u‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) →
      (∀ i : PrintedFastIx U.Ix,
        (printedFixedRatioLineRaw U (S.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
          (infraredScale D (j + 2)) ∧
        (printedFixedRatioLineRaw U (T.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
          (infraredScale D (j + 2))) →
      (∀ d ≤ n, let l := j + 2 + d
        Nonempty (JetKernelTreeShellControl (g l) κ (infraredScale D l) c₁ cΓ) ∧
        (∀ i, ((R l).2.1 i).FiniteAt κ b (infraredScale D l) ∧
          ((R l).2.2 i).FiniteAt κ b (infraredScale D l)) ∧
        (∀ i, ((M d).2 i).FiniteAt κ b (infraredScale D l))) →
      let l := j + 2 + n
      Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast (g l) (R l).2.1)
        (printedFixedRatioTerminalFast (g l) (R l).2.2)
        (printedFixedRatioTerminalMarks (g l) (R l).2.1 (R l).2.2 (M n).2)) := by
  obtain ⟨p, hp, HP⟩ := printedFixedRatioFoldedLineCut_seedFibre_of_finiteAt
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro a w z fresh j n κ b c₁ cΓ hκ hk hb S T ζ U R M g hζ hres hBirth H
  have hIx : S.seed.Ix = T.seed.Ix := rfl
  let Q (l : ℕ) : JetKernelTreeNormParameters :=
    ⟨κ, b, infraredScale D l, hb, div_pos D.dStar.property (by positivity)⟩
  have hFibre (d : ℕ) (hd : d ≤ n) :
      Nonempty (PrintedFixedRatioSignedFibre (S.inherit ζ (j + 1 + d)).term
        ((T.inherit ζ (j + 1 + d)).term ∘ Equiv.cast (S.inherit_index_eq T hIx ζ (j + 1 + d)))
        (M d).2) := by
    induction d with
    | zero => exact HP D a w z fresh j hκ (hk.trans (min_le_left _ _)) hb hBirth
    | succ d ih =>
      let t := j + 1 + d
      have hl : j + 2 + d = t + 1 := by dsimp only [t]; omega
      obtain ⟨⟨G⟩, hSide, hMark⟩ := H d (by omega)
      rw [hl] at G hSide hMark
      have hS : S.pair (t + 1) = g (t + 1) :=
        printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh _ _
          (by dsimp only [t]; omega)
      have hT : T.pair (t + 1) = g (t + 1) :=
        printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh _ _
          (by dsimp only [t]; omega)
      have h := HQ D S T hIx ζ t (Q (t + 1)) rfl hκ (hk.trans (min_le_right _ _))
        G (hζ _) (hres _ (hζ _)) rfl hS hT rfl rfl (M d) hSide hMark (ih (by omega))
      let nextAt (l : ℕ) : Σ I : Type, I → JetKernel chartCellFermi :=
        let A := R l
        let F := M d
        let prep := printedPreparedReceivingRepresentative D (l + 1)
        ⟨F.1 ⊕ (JetKernelOneStepCanonicalSelfIndex × F.1) ⊕ SingleMarkBranchIx A.1 F.1,
          Sum.elim (fun m => (F.2 m).normalize (ζ (l + 1)))
            (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf (g l) p.1 (F.2 p.2)).normalize (ζ (l + 1))))
              (fun p => prep (preparedParentMixedBranchTerm (g l) A.2.1 A.2.2 F.2 (ζ (l + 1)) p)))⟩
      have hNext : M (d + 1) = nextAt (t + 1) := by
        refine (show M (d + 1) = nextAt (j + 2 + d) from ?_).trans (congrArg nextAt hl)
        change (⟨_, _⟩ : Σ I : Type, I → JetKernel chartCellFermi) = ⟨_, _⟩
        congr 1
        funext i
        rcases i with i | (p | p) <;> rfl
      change Nonempty (PrintedFixedRatioSignedFibre _ _ (M (d + 1)).2)
      rw [hNext]
      exact h
  let t := j + 1 + n
  have hl : j + 2 + n = t + 1 := by dsimp only [t]; omega
  obtain ⟨⟨G⟩, hSide, hMark⟩ := H n le_rfl
  obtain ⟨F⟩ := hFibre n le_rfl
  rw [hl] at G hSide hMark ⊢
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  exact S.terminalFibre_of_finiteAt T hIx ζ t (Q (t + 1)) hκ.le G
    (hres 1 hOne) rfl (M n) F hSide hMark

end TiltedIsing.Impl.Reference.GMT17Printed
