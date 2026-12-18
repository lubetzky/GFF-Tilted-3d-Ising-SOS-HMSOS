-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSeed
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReceivingAdd
import Mathlib.Tactic

/-! # Signed alignment at the receiving shell of a line birth -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

-- The line parameter affects only the pairing field of the schedule.
private theorem foldedLineSchedule_seed_eq (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (fresh : ℕ) (θ θ' : ℕ → ℂ) :
    (printedFixedRatioFoldedLineSchedule D a w z fresh θ).seed =
      (printedFixedRatioFoldedLineSchedule D a w z fresh θ').seed := by
  simp only [printedFixedRatioFoldedLineSchedule]

private theorem foldedLineSchedule_fresh_eq (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (fresh k : ℕ) (θ θ' : ℕ → ℂ) :
    (printedFixedRatioFoldedLineSchedule D a w z fresh θ).fresh k =
      (printedFixedRatioFoldedLineSchedule D a w z fresh θ').fresh k := by
  simp only [printedFixedRatioFoldedLineSchedule]

private theorem foldedLineSchedule_prepare_eq (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (fresh k : ℕ) (θ θ' : ℕ → ℂ) :
    (printedFixedRatioFoldedLineSchedule D a w z fresh θ).prepare k =
      (printedFixedRatioFoldedLineSchedule D a w z fresh θ').prepare k := by
  simp only [printedFixedRatioFoldedLineSchedule]

private theorem foldedLine_prev_inherit_eq (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh j : ℕ) :
    let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
    let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    S.inherit ζ j = T.inherit ζ j := by
  intro S T ζ
  apply S.inherit_congr T ζ j
  · exact foldedLineSchedule_seed_eq D a w z fresh _ _
  · intro k _
    exact foldedLineSchedule_fresh_eq D a w z fresh _ _ _
  · intro k hk
    simp only [S, T, printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
      ite_eq_left (Nat.lt_succ_of_le hk),
      ite_eq_left (Nat.lt_succ_of_le (Nat.le_succ_of_le hk))]
  · intro k _
    exact foldedLineSchedule_prepare_eq D a w z fresh _ _ _

private theorem lineReceiving_sub (D : InfraredShellData) (l : ℕ) {κ b : ℝ}
    (P : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (hAdd : ∀ K L : JetKernel chartCellFermi,
      K.FiniteAt κ b (infraredScale D l) → L.FiniteAt κ b (infraredScale D l) →
        P (K.add L) = (P K).add (P L))
    (K L : JetKernel chartCellFermi)
    (hK : K.FiniteAt κ b (infraredScale D l)) (hL : L.FiniteAt κ b (infraredScale D l)) :
    P (K - L) = P K - P L := by
  have hs : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  have hKL : (K - L).FiniteAt κ b (infraredScale D l) :=
    hK.add (hL.smul (-1)) hs.le
  have h : P (K - L + L) = P (K - L) + P L := hAdd (K - L) L hKL hL
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem lineBirth_align_inherited (R T : KernelRoots chartCellFermi)
    (h : R = T) (e : R.Ix = T.Ix) : T.term ∘ Equiv.cast e = R.term := by
  subst T
  simp only [Equiv.cast_refl, Equiv.coe_refl, Function.comp_id]

private theorem lineBirthFibre_of_pointwise_sub {I : Type}
    (X Y M : I → JetKernel chartCellFermi) (h : ∀ i, M i = Y i - X i) :
    Nonempty (PrintedFixedRatioSignedFibre X Y M) := by
  classical
  let F (i : I) : Finite {m : I // id m = i} :=
    Finite.of_injective (fun _ => PUnit.unit) (fun m n _ => Subtype.ext (m.property.trans n.property.symm))
  refine ⟨⟨id, F, ?_⟩⟩
  intro i
  letI := F i
  letI := Fintype.ofFinite {m : I // id m = i}
  change (∑ m : {m : I // id m = i}, M m.val) = Y i - X i
  rw [Fintype.sum_eq_single (⟨i, rfl⟩ : {m : I // id m = i})]
  · exact h i
  · intro m hm
    exact (hm (Subtype.ext m.property)).elim

private theorem lineBirthFibre_extend_slow {I J : Type}
    (carry : I → JetKernel chartCellFermi) (X Y M : J → JetKernel chartCellFermi)
    (h : ∀ i, M i = Y i - X i) :
    Nonempty (PrintedFixedRatioSignedFibre (Sum.elim carry X) (Sum.elim carry Y)
      (Sum.elim (fun _ : I => 0) M)) := by
  apply lineBirthFibre_of_pointwise_sub
  intro i
  rcases i with i | i
  · exact (sub_self (carry i)).symm
  · exact h i

private theorem lineBirthFibre_congr {I J : Type}
    {X Y X' Y' : I → JetKernel chartCellFermi} {M : J → JetKernel chartCellFermi}
    (hX : X = X') (hY : Y = Y') (H : Nonempty (PrintedFixedRatioSignedFibre X Y M)) :
    Nonempty (PrintedFixedRatioSignedFibre X' Y' M) := by
  subst X'
  subst Y'
  exact H

private theorem receiving_lineRaw_eq (R : KernelRoots chartCellFermi)
    (B : JetKernel chartCellFermi) (g : JetKernelOneStepPairingData chartCellFermi)
    (ν : ℂ) (P : JetKernel chartCellFermi → JetKernel chartCellFermi) :
    (suffixReceivingRoots R B g ν P).term =
      Sum.elim (fun i => (R.term i).normalize ν)
        (fun i => P (printedFixedRatioLineRaw (R.insert B) g ν i)) := by
  simp only [suffixReceivingRoots, printedFixedRatioLineRaw]

private theorem inherit_succ_receiving (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) :
    S.inherit ζ (j + 1) = suffixReceivingRoots (S.inherit ζ j) (S.fresh (j + 1))
      (S.pair (j + 1)) (ζ (j + 2)) (S.prepare (j + 2)) := by
  simp only [PrintedFixedRatioSchedule.inherit, suffixReceivingRoots]

private theorem inherit_succ_lineRaw (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) :
    (S.inherit ζ (j + 1)).term =
      Sum.elim (fun i => ((S.inherit ζ j).term i).normalize (ζ (j + 2)))
        (S.prepare (j + 2) ∘
          printedFixedRatioLineRaw (S.input ζ j) (S.pair (j + 1)) (ζ (j + 2))) := by
  simpa only [PrintedFixedRatioSchedule.inherit, PrintedFixedRatioSchedule.input,
    Function.comp_def, suffixReceivingRoots] using
    receiving_lineRaw_eq (S.inherit ζ j) (S.fresh (j + 1)) (S.pair (j + 1))
      (ζ (j + 2)) (S.prepare (j + 2))

private theorem scheduleLineBirth_alignment
    (S T : PrintedFixedRatioSchedule) (e : S.seed.Ix = T.seed.Ix)
    (ζ : ℕ → ℂ) (j : ℕ) (hRT : S.inherit ζ j = T.inherit ζ j)
    (B : JetKernel chartCellFermi) (g : JetKernelOneStepPairingData chartCellFermi)
    (P : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (hB : T.fresh (j + 1) = B) (hg : T.pair (j + 1) = g)
    (hP : T.prepare (j + 2) = P) :
    let R := S.inherit ζ j
    let Y := suffixReceivingRoots R B g (ζ (j + 2)) P
    (T.inherit ζ (j + 1)).term ∘ Equiv.cast (S.inherit_index_eq T e ζ (j + 1)) = Y.term := by
  intro R Y
  have hRoots : Y = T.inherit ζ (j + 1) := by
    simp only [Y, R, inherit_succ_receiving, ← hRT, hB, hg, hP]
  exact lineBirth_align_inherited Y (T.inherit ζ (j + 1)) hRoots
    (S.inherit_index_eq T e ζ (j + 1))

private theorem scheduleLineBirth_fibre
    (S T : PrintedFixedRatioSchedule) (e : S.seed.Ix = T.seed.Ix)
    (ζ : ℕ → ℂ) (j : ℕ) (hRT : S.inherit ζ j = T.inherit ζ j)
    (hB : T.fresh (j + 1) = S.fresh (j + 1))
    (P : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (hPS : S.prepare (j + 2) = P) (hPT : T.prepare (j + 2) = P) :
    let R := S.inherit ζ j
    let U := S.input ζ j
    let C := printedFixedRatioLineRaw U (S.pair (j + 1)) (ζ (j + 2))
    let F := printedFixedRatioLineRaw U (T.pair (j + 1)) (ζ (j + 2))
    (∀ i, P (F i - C i) = P (F i) - P (C i)) →
    Nonempty (PrintedFixedRatioSignedFibre (S.inherit ζ (j + 1)).term
      ((T.inherit ζ (j + 1)).term ∘ Equiv.cast (S.inherit_index_eq T e ζ (j + 1)))
      (Sum.elim (fun _ : R.Ix => 0) (fun i => P (F i - C i)))) := by
  intro R U C F hMark
  let B := S.fresh (j + 1)
  let ν := ζ (j + 2)
  let slow (i : R.Ix) := (R.term i).normalize ν
  have hX : (S.inherit ζ (j + 1)).term = Sum.elim slow (P ∘ C) := by
    simpa only [hPS] using inherit_succ_lineRaw S ζ j
  have hY : (T.inherit ζ (j + 1)).term ∘ Equiv.cast (S.inherit_index_eq T e ζ (j + 1)) =
      Sum.elim slow (P ∘ F) := by
    have hAlign := scheduleLineBirth_alignment S T e ζ j hRT B (T.pair (j + 1)) P hB rfl hPT
    have hRead := receiving_lineRaw_eq R B (T.pair (j + 1)) ν P
    exact hAlign.trans hRead
  exact lineBirthFibre_congr hX.symm hY.symm
    (lineBirthFibre_extend_slow slow (P ∘ C) (P ∘ F) (fun i => P (F i - C i)) hMark)

private theorem foldedLineCut_prepare_eq (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (fresh cut k : ℕ) :
    (printedFixedRatioFoldedLineCut D a w z fresh cut).prepare k =
      printedPreparedReceivingRepresentative D k := by
  simp only [printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
    printedFixedRatioFreshCut, printedFixedRatioSchedule]

/-- Both line cuts enter the birth with the same inherited roots.
The signed fibre at the first receiver is the prepared line difference
on fast addresses and zero on the unchanged all-slow addresses. -/
theorem printedFixedRatioFoldedLineCut_seedFibre_of_finiteAt :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j : ℕ) {κ b : ℝ},
        0 < κ → κ ≤ cap → 0 < b →
        let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
        let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let R := S.inherit ζ j
        let U := S.input ζ j
        let M := printedFixedRatioFoldedLineCut_mark D a w z fresh j (ζ (j + 2))
        let P := printedPreparedReceivingRepresentative D (j + 2)
        (∀ i : PrintedFastIx U.Ix,
          (printedFixedRatioLineRaw U (S.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
            (infraredScale D (j + 2)) ∧
          (printedFixedRatioLineRaw U (T.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
            (infraredScale D (j + 2))) →
        Nonempty (PrintedFixedRatioSignedFibre (S.inherit ζ (j + 1)).term
          ((T.inherit ζ (j + 1)).term ∘ Equiv.cast (S.inherit_index_eq T rfl ζ (j + 1)))
          (Sum.elim (fun _ : R.Ix => 0) (fun i => P (M i)))) := by
  obtain ⟨cap, hc, HA⟩ := printedPreparedReceivingRepresentative_add_of_finiteAt
  refine ⟨cap, hc, ?_⟩
  intro D a w z fresh j κ b hκ hk hb S T ζ R U M P H
  have hRT : R = T.inherit ζ j := foldedLine_prev_inherit_eq D a w z fresh j
  have hSeed : S.seed = T.seed := by
    exact foldedLineSchedule_seed_eq D a w z fresh _ _
  have hB : T.fresh (j + 1) = S.fresh (j + 1) := by
    exact foldedLineSchedule_fresh_eq D a w z fresh _ _ _
  have hPS : S.prepare (j + 2) = P := foldedLineCut_prepare_eq D a w z fresh (j + 1) (j + 2)
  have hPT : T.prepare (j + 2) = P := foldedLineCut_prepare_eq D a w z fresh (j + 2) (j + 2)
  have hPoint (i : PrintedFastIx U.Ix) :
      P (M i) =
        P (printedFixedRatioLineRaw U (T.pair (j + 1)) (ζ (j + 2)) i) -
        P (printedFixedRatioLineRaw U (S.pair (j + 1)) (ζ (j + 2)) i) := by
    simp only [M, printedFixedRatioFoldedLineCut_mark]
    exact lineReceiving_sub D (j + 2) P (HA D (j + 2) hκ hk hb) _ _ (H i).2 (H i).1
  exact scheduleLineBirth_fibre S T (congrArg KernelRoots.Ix hSeed) ζ j hRT hB P hPS hPT hPoint

end TiltedIsing.Impl.Reference.GMT17Printed
