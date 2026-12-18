-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Tactic

/-! # Signed fast fibres before the outgoing field absorption -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Forget the marked child along the same fast occurrence used for the
unmarked terminal contraction. -/
@[expose] def printedFixedRatioForgetTerminal {I J : Type} (f : J → I) :
    (JetKernelOneStepCanonicalSelfIndex × J) ⊕ SingleMarkBranchIx (Unit ⊕ I) J →
      PrintedFastIx (Unit ⊕ I) :=
  Sum.elim (fun d => .inl (d.1, .inr (f d.2))) (printedFixedRatioForgetBranch (Sum.inr ∘ f))

private def terminalFibreEquiv {I J : Type} (f : J → I) (i : PrintedFastIx (Unit ⊕ I)) :
    {m // printedFixedRatioForgetTerminal f m = i} ≃
      {m // printedFixedRatioForgetMarkStep f m = .inr i} where
  toFun m := ⟨.inr m.val, by
    rcases m with ⟨m | m, hm⟩
    · exact congrArg Sum.inr hm
    · exact congrArg Sum.inr hm⟩
  invFun m := by
    rcases m with ⟨m | m, hm⟩
    · exact (Sum.inl_ne_inr hm).elim
    · rcases m with m | m
      · exact ⟨.inl m, Sum.inr.inj hm⟩
      · exact ⟨.inr m, Sum.inr.inj hm⟩
  left_inv := by rintro ⟨m | m, hm⟩ <;> rfl
  right_inv := by
    rintro ⟨m | (m | m), hm⟩
    · exact (Sum.inl_ne_inr hm).elim
    · rfl
    · rfl

/-- The fast terminal contractions with the incoming field units kept
through the readout. -/
@[expose] noncomputable def printedFixedRatioTerminalFast {I : Type}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : I → JetKernel chartCellFermi) :
    PrintedFastIx I → JetKernel chartCellFermi :=
  Sum.elim (fun p => (JetKernel.oneStepCanonicalSelf g p.1 (K p.2)).normalize 1)
    (fun p => ((JetKernel.oneStepColorContraction g (p.1 + 2) p.2.1 (K ∘ p.2.2)).smul
      ((Nat.factorial (p.1 + 2) : ℂ)⁻¹)).normalize 1)

/-- The terminal fast descendants of an inherited signed mark. -/
@[expose] noncomputable def printedFixedRatioTerminalMarks {I J : Type}
    (g : JetKernelOneStepPairingData chartCellFermi) (C P : I → JetKernel chartCellFermi)
    (M : J → JetKernel chartCellFermi) :
    (JetKernelOneStepCanonicalSelfIndex × J) ⊕ SingleMarkBranchIx I J → JetKernel chartCellFermi :=
  Sum.elim (fun p => (JetKernel.oneStepCanonicalSelf g p.1 (M p.2)).normalize 1)
    (preparedParentMixedBranchTerm g C P M 1)

/-- At the terminal shell the signed difference of the actual fast
contractions is the marked fibre itself. The outgoing normalization is
one and there is no receiving trim inside this equality. -/
theorem printedFixedRatio_terminalFibre_of_finiteAt
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    {I J : Type} (C P : Unit ⊕ I → JetKernel chartCellFermi) (M : J → JetKernel chartCellFermi)
    (hFresh : C (.inl ()) = P (.inl ()))
    (hSide : ∀ i, (C i).FiniteAt Q.κ Q.ρ Q.s ∧ (P i).FiniteAt Q.κ Q.ρ Q.s)
    (hM : ∀ i, (M i).FiniteAt Q.κ Q.ρ Q.s)
    (F : PrintedFixedRatioSignedFibre (fun i => C (.inr i)) (fun i => P (.inr i)) M) :
    Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast g C)
      (printedFixedRatioTerminalFast g P) (printedFixedRatioTerminalMarks g C P M)) := by
  let raw := @printedFixedRatioTerminalFast (Unit ⊕ I) g
  let mark := printedFixedRatioTerminalMarks g C P M
  let X := JetKernelFiniteInputSpace chartCellFermi Q
  let Y := JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters Q)
  let C' (i : Unit ⊕ I) : X := ⟨C i, (hSide i).1⟩
  let P' (i : Unit ⊕ I) : X := ⟨P i, (hSide i).2⟩
  let M' (m : J) : X := ⟨M m, hM m⟩
  let val : X →+ JetKernel chartCellFermi := ⟨⟨fun K => K.val, rfl⟩, fun _ _ => rfl⟩
  let out : Y →+ JetKernel chartCellFermi := ⟨⟨fun K => K.val, rfl⟩, fun _ _ => rfl⟩
  letI fin (i : I) : Finite {m : J // F.forget m = i} := F.finite i
  letI ft (i : I) : Fintype {m : J // F.forget m = i} := Fintype.ofFinite _
  have hStepFinite := printedFixedRatioForgetMarkStep_finite F.forget F.finite
  letI fs (i : I ⊕ PrintedFastIx (Unit ⊕ I)) :
      Fintype {m // printedFixedRatioForgetMarkStep F.forget m = i} := @Fintype.ofFinite _ (hStepFinite i)
  have hF (i : I) : ∑ m : {m : J // F.forget m = i}, M' m.val = P' (.inr i) - C' (.inr i) := by
    apply Subtype.ext
    change val (∑ m : {m : J // F.forget m = i}, M' m.val) = _
    rw [map_sum]
    exact F.sum_eq i
  have H := printedFixedRatioReceivingStep_fibreSum_of_additivePreparation Q hκ S id out
    (fun _ => rfl) 1 (by norm_num) hreserve F.forget C' P' M' (Subtype.ext hFresh) hF
  have hf (i : PrintedFastIx (Unit ⊕ I)) : Finite {m // printedFixedRatioForgetTerminal F.forget m = i} :=
    @Finite.of_equiv _ _ (hStepFinite (.inr i)) (terminalFibreEquiv F.forget i).symm
  refine ⟨⟨printedFixedRatioForgetTerminal F.forget, hf, ?_⟩⟩
  intro i
  letI : Finite {m // printedFixedRatioForgetTerminal F.forget m = i} := hf i
  letI : Fintype {m // printedFixedRatioForgetTerminal F.forget m = i} := Fintype.ofFinite _
  let G := Sum.elim (fun m => (M m).normalize 1) (fun m => mark m)
  calc
    ∑ m : {m // printedFixedRatioForgetTerminal F.forget m = i}, mark m.val =
        ∑ m : {m // printedFixedRatioForgetMarkStep F.forget m = .inr i}, G m.val :=
      (terminalFibreEquiv F.forget i).sum_comp (fun m => G m.val)
    _ = raw P i - raw C i := H (.inr i)

/-- At the last shell the raw terminal identity uses the same alignment
as the mixed receiving step on the two actual schedules. -/
theorem PrintedFixedRatioSchedule.terminalFibre_of_finiteAt
    (C P : PrintedFixedRatioSchedule) (h : C.seed.Ix = P.seed.Ix) (ζ : ℕ → ℂ) (j : ℕ)
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (hFresh : C.fresh (j + 1) = P.fresh (j + 1))
    (M : Σ J : Type, J → JetKernel chartCellFermi)
    (F : PrintedFixedRatioSignedFibre (C.inherit ζ j).term
      ((P.inherit ζ j).term ∘ Equiv.cast (C.inherit_index_eq P h ζ j)) M.2) :
    let A := C.sides P h ζ (j + 1)
    (∀ i, (A.2.1 i).FiniteAt Q.κ Q.ρ Q.s ∧ (A.2.2 i).FiniteAt Q.κ Q.ρ Q.s) →
    (∀ m, (M.2 m).FiniteAt Q.κ Q.ρ Q.s) →
    Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast g A.2.1)
      (printedFixedRatioTerminalFast g A.2.2) (printedFixedRatioTerminalMarks g A.2.1 A.2.2 M.2)) := by
  intro A hA hM
  have hC : A.2.1 = Sum.elim (fun _ => C.fresh (j + 1)) (C.inherit ζ j).term := by
    simp only [A, PrintedFixedRatioSchedule.sides, Nat.succ_sub_one, PrintedFixedRatioSchedule.input, KernelRoots.insert]
  have hP : A.2.2 = Sum.elim (fun _ => P.fresh (j + 1))
      ((P.inherit ζ j).term ∘ Equiv.cast (C.inherit_index_eq P h ζ j)) := by
    unfold A PrintedFixedRatioSchedule.sides
    simp only [Nat.succ_sub_one, PrintedFixedRatioSchedule.input]
    exact insert_align (C.inherit ζ j) (P.inherit ζ j) (C.inherit_index_eq P h ζ j) (P.fresh (j + 1))
  have hFresh' : A.2.1 (.inl ()) = A.2.2 (.inl ()) := by rw [hC, hP]; exact hFresh
  have F' : PrintedFixedRatioSignedFibre (fun i => A.2.1 (.inr i)) (fun i => A.2.2 (.inr i)) M.2 := by
    rw [hC, hP]
    exact F
  exact printedFixedRatio_terminalFibre_of_finiteAt Q hκ S hreserve A.2.1 A.2.2 M.2 hFresh' hA hM F'

end TiltedIsing.Impl.Reference.GMT17Printed
