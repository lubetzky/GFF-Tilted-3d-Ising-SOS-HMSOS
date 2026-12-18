-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpoint
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import Mathlib.Tactic

/-! # Signed fibres of the upper-endpoint marks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem upperEndpoint_fibre_from_zero {I J : Type} (e : I ≃ J)
    (C : I → JetKernel chartCellFermi) (P : J → JetKernel chartCellFermi)
    (hC : ∀ i, C i = 0) :
    Nonempty (PrintedFixedRatioSignedFibre C (P ∘ e) P) := by
  classical
  let fin (i : I) : Finite {m : J // e.symm m = i} :=
    Finite.of_injective (fun _ => PUnit.unit)
      (fun m n _ => Subtype.ext (e.symm.injective (m.property.trans n.property.symm)))
  refine ⟨⟨e.symm, fin, ?_⟩⟩
  intro i
  letI : Finite {m : J // e.symm m = i} := fin i
  letI : Fintype {m : J // e.symm m = i} := Fintype.ofFinite _
  change (∑ m : {m : J // e.symm m = i}, P m.val) = P (e i) - C i
  rw [hC i, sub_zero, Fintype.sum_eq_single (⟨e i, e.symm_apply_apply i⟩ : {m : J // e.symm m = i})]
  · intro m hm
    exact (hm (Subtype.ext (e.symm.injective (m.property.trans (e.symm_apply_apply i).symm)))).elim

/-- The signed descendants of an upper endpoint give the difference
between the two actual terminal fast families, at a common reserve
where the adjacent sibling and marked families have finite norms. -/
theorem printedFixedRatioUpperEndpoint_terminalFibre_of_finiteAt (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh cut d : ℕ) {κ b c₁ cΓ : ℝ},
        0 < κ → κ ≤ cap → 0 < b → |z 1| ≤ 1 / 96 →
        let C := printedFixedRatioFoldedLineCut D 0 w z fresh cut
        let P := printedFixedRatioFoldedLineCut D a w z fresh cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let R := printedFixedRatioUpperEndpoint_sides D a w z fresh cut
        let M := printedFixedRatioUpperEndpoint_descendants D a w z fresh cut
        (∀ k, ‖ζ k - 1‖ ≤ 1 / 96) →
        (∀ v : ℂ, ‖v - 1‖ ≤ 1 / 96 →
          (2 * ‖v‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) →
        (∀ n ≤ d, let l := 1 + n
          Nonempty (JetKernelTreeShellControl (P.pair l) κ (infraredScale D l) c₁ cΓ) ∧
          (∀ i, ((R l).2.1 i).FiniteAt κ b (infraredScale D l) ∧
            ((R l).2.2 i).FiniteAt κ b (infraredScale D l)) ∧
          ∀ i, ((M n).2 i).FiniteAt κ b (infraredScale D l)) →
        let l := 1 + d
        Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast (C.pair l) (R l).2.1)
          (printedFixedRatioTerminalFast (P.pair l) (R l).2.2)
          (printedFixedRatioTerminalMarks (P.pair l) (R l).2.1 (R l).2.2 (M d).2)) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt
  refine ⟨cap, hcap, ?_⟩
  intro a w z fresh cut d κ b c₁ cΓ hκ hk hb hz C P ζ R M hζ hRes hData l
  let e := printedFixedRatioUpperEndpoint_seed_index D a w z fresh cut
  let Q (l : ℕ) : JetKernelTreeNormParameters :=
    ⟨κ, b, infraredScale D l, hb, div_pos D.dStar.property (by positivity)⟩
  have hF (n : ℕ) (hn : n ≤ d) :
      Nonempty (PrintedFixedRatioSignedFibre (C.inherit ζ n).term
        ((P.inherit ζ n).term ∘ Equiv.cast (C.inherit_index_eq P e ζ n)) (M n).2) := by
    induction n with
    | zero =>
      have hZero (i : C.seed.Ix) : C.seed.term i = 0 := printedPreparedShellOneSeed_term_zero D (z 1) hz i
      have h := upperEndpoint_fibre_from_zero (Equiv.cast e) C.seed.term P.seed.term hZero
      exact h
    | succ n ih =>
      have hl : 1 + n = n + 1 := Nat.add_comm 1 n
      obtain ⟨⟨G⟩, hSide, hMark⟩ := hData n (by omega)
      rw [hl] at G hSide hMark
      have h := H D C P e ζ n (Q (n + 1)) rfl hκ hk G (hζ _) (hRes _ (hζ _))
        rfl rfl rfl rfl rfl (M n) hSide hMark (ih (by omega))
      let next (l : ℕ) : Σ I : Type, I → JetKernel chartCellFermi :=
        let A := R l
        let F := M n
        let prep := printedPreparedReceivingRepresentative D (l + 1)
        ⟨F.1 ⊕ (JetKernelOneStepCanonicalSelfIndex × F.1) ⊕ SingleMarkBranchIx A.1 F.1,
          Sum.elim (fun i => (F.2 i).normalize (ζ (l + 1)))
            (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf (P.pair l) p.1 (F.2 p.2)).normalize
              (ζ (l + 1)))) (fun p => prep (preparedParentMixedBranchTerm (P.pair l)
                A.2.1 A.2.2 F.2 (ζ (l + 1)) p)))⟩
      have hNext : M (n + 1) = next (n + 1) := by
        refine (show M (n + 1) = next (1 + n) from ?_).trans (congrArg next hl)
        change (⟨_, _⟩ : Σ I : Type, I → JetKernel chartCellFermi) = ⟨_, _⟩
        congr 1
        funext i
        rcases i with i | (i | i) <;> rfl
      rw [hNext]
      exact h
  have hl : 1 + d = d + 1 := Nat.add_comm 1 d
  obtain ⟨⟨G⟩, hSide, hMark⟩ := hData d le_rfl
  obtain ⟨F⟩ := hF d le_rfl
  rw [hl] at G hSide hMark
  have hl' : l = d + 1 := hl
  rw [hl']
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  exact C.terminalFibre_of_finiteAt P e ζ d (Q (d + 1)) hκ.le G
    (hRes 1 hOne) rfl (M d) F hSide hMark

end TiltedIsing.Impl.Reference.GMT17Printed
