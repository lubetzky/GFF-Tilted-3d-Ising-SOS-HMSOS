-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshFastFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import Mathlib.Tactic

/-! # The fresh carry at the cut's actual input and receiver -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem freshBirth_align_inherited (C P : KernelRoots chartCellFermi)
    (h : C = P) (hI : C.Ix = P.Ix) :
    P.term ∘ Equiv.cast hI = C.term := by
  subst P
  rfl

/-- The marked kernel is the signed difference at the fresh input
address. Both cuts use the same inherited kernels at this shell. -/
theorem printedFixedRatioFreshCutMark_eq_sub
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    let R := printedFixedRatioFreshCutSides D a w z j (j + 1)
    ∀ i, printedFixedRatioFreshCutMark D a w z j i = R.2.2 i - R.2.1 i := by
  classical
  intro R i
  let C := printedFixedRatioFreshCut D a w z (j + 2)
  let P := printedFixedRatioFreshCut D a w z (j + 1)
  let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
  let I := C.inherit ζ j
  let J := P.inherit ζ j
  let e := C.inherit_index_eq P rfl ζ j
  obtain ⟨hI, hFresh⟩ := printedFixedRatioFreshCut_birth D a w z j
  have hC : R.2.1 = Sum.elim (fun _ => C.fresh (j + 1)) I.term := by
    simp only [R, I, C, P, ζ, printedFixedRatioFreshCutSides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one, PrintedFixedRatioSchedule.input, KernelRoots.insert]
  have hP : R.2.2 = Sum.elim (fun _ => P.fresh (j + 1)) I.term := by
    have h := insert_align I J e (P.fresh (j + 1))
    change R.2.2 = _
    have he : R.2.2 = (J.insert (P.fresh (j + 1))).term ∘
        Equiv.cast (congrArg (fun I : Type => Unit ⊕ I) e) := by
      simp only [R, I, J, C, P, ζ, e, printedFixedRatioFreshCutSides, PrintedFixedRatioSchedule.sides,
        Nat.succ_sub_one, PrintedFixedRatioSchedule.input]
      rfl
    rw [he, h, freshBirth_align_inherited I J hI e]
  rw [hP, hC]
  rcases i with i | i
  · cases i
    change _ = P.fresh (j + 1) - C.fresh (j + 1)
    rw [show P.fresh (j + 1) = _ from hFresh]
    change printedFixedRatioFreshCutMark D a w z j (.inl ()) =
      C.fresh (j + 1) + GMT17NativeShell.preparedParentCarryKernel
        (chartCellSamplingRadius D (j + 1)) (w (j + 1)) - C.fresh (j + 1)
    rw [add_sub_cancel_left]
    dsimp only [printedFixedRatioFreshCutMark, preparedParentSingleCarryMark]
    split
    · rfl
    · rename_i h
      exact (h rfl).elim
  · rw [Sum.elim_inr, Sum.elim_inr, sub_self]
    dsimp only [printedFixedRatioFreshCutMark, preparedParentSingleCarryMark]
    split
    · rename_i h
      exact (Sum.inr_ne_inl h).elim
    · rfl

private def extendFreshBirthEquiv {I J K : Type} (f : K → J) (j : J) :
    {m // (Sum.inr (f m) : I ⊕ J) = .inr j} ≃ {m // f m = j} where
  toFun x := ⟨x.val, Sum.inr.inj x.property⟩
  invFun x := ⟨x.val, congrArg Sum.inr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem PrintedFixedRatioSignedFibre.extend_common_slow {I J K : Type}
    {C P : J → JetKernel chartCellFermi} {M : K → JetKernel chartCellFermi}
    (F : PrintedFixedRatioSignedFibre C P M) (slow : I → JetKernel chartCellFermi) :
    Nonempty (PrintedFixedRatioSignedFibre (Sum.elim slow C) (Sum.elim slow P) M) := by
  classical
  let f : K → I ⊕ J := Sum.inr ∘ F.forget
  have hf (i : I ⊕ J) : Finite {m // f m = i} := by
    cases i with
    | inl i => exact Finite.of_injective (fun _ => ()) (fun m => (Sum.inr_ne_inl m.property).elim)
    | inr i =>
      exact @Finite.of_equiv _ _ (F.finite i) (extendFreshBirthEquiv F.forget i).symm
  refine ⟨⟨f, hf, ?_⟩⟩
  intro i
  cases i with
  | inl i =>
    letI : Finite {m // f m = .inl i} := hf (.inl i)
    letI : Fintype {m // f m = .inl i} := Fintype.ofFinite _
    let : IsEmpty {m // f m = .inl i} := ⟨fun m => Sum.inr_ne_inl m.property⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, Sum.elim_inl, Sum.elim_inl, sub_self]
  | inr i =>
    letI : Finite {m // (Sum.inr (F.forget m) : I ⊕ J) = .inr i} := hf (.inr i)
    letI : Fintype {m // (Sum.inr (F.forget m) : I ⊕ J) = .inr i} := Fintype.ofFinite _
    let : Finite {m // F.forget m = i} := F.finite i
    let : Fintype {m // F.forget m = i} := Fintype.ofFinite _
    exact ((extendFreshBirthEquiv (I := I) F.forget i).symm.sum_comp
      (fun m => M m.val)).symm.trans (F.sum_eq i)

private noncomputable def freshBirthRaw {I : Type}
    (g : JetKernelOneStepPairingData chartCellFermi) (ζ : ℂ)
    (prep : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (K : I → JetKernel chartCellFermi) : PrintedFastIx I → JetKernel chartCellFermi :=
  Sum.elim (fun a => prep ((JetKernel.oneStepCanonicalSelf g a.1 (K a.2)).normalize ζ))
    (fun a => prep (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 (K ∘ a.2.2)).smul
      ((Nat.factorial (a.1 + 2) : ℂ)⁻¹)).normalize ζ))

private theorem freshBirth_terms
    (C P : PrintedFixedRatioSchedule) (hSeed : C.seed.Ix = P.seed.Ix)
    (ζ : ℕ → ℂ) (j : ℕ) (hI : C.inherit ζ j = P.inherit ζ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (prep : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (hgC : C.pair (j + 1) = g) (hgP : P.pair (j + 1) = g)
    (hpC : C.prepare (j + 2) = prep) (hpP : P.prepare (j + 2) = prep) :
    let R := C.sides P hSeed ζ (j + 1)
    let slow (i : (C.inherit ζ j).Ix) := ((C.inherit ζ j).term i).normalize (ζ (j + 2))
    (C.inherit ζ (j + 1)).term = Sum.elim slow (freshBirthRaw g (ζ (j + 2)) prep R.2.1) ∧
      (P.inherit ζ (j + 1)).term ∘ Equiv.cast (C.inherit_index_eq P hSeed ζ (j + 1)) =
        Sum.elim slow (freshBirthRaw g (ζ (j + 2)) prep R.2.2) := by
  intro R slow
  let I := C.inherit ζ j
  let J := P.inherit ζ j
  let e := C.inherit_index_eq P hSeed ζ j
  have hC : R.2.1 = (I.insert (C.fresh (j + 1))).term := by
    simp only [R, I, PrintedFixedRatioSchedule.sides, Nat.succ_sub_one, PrintedFixedRatioSchedule.input]
  have hP : R.2.2 = (I.insert (P.fresh (j + 1))).term := by
    have h := insert_align I J e (P.fresh (j + 1))
    have hR : R.2.2 = (J.insert (P.fresh (j + 1))).term ∘
        Equiv.cast (congrArg (fun I : Type => Unit ⊕ I) e) := by
      simp only [R, J, PrintedFixedRatioSchedule.sides, Nat.succ_sub_one, PrintedFixedRatioSchedule.input]
      rfl
    rw [hR, h, freshBirth_align_inherited I J hI e]
    rfl
  let W : KernelRoots chartCellFermi := ⟨I.Ix, J.term ∘ Equiv.cast e, J.initialR ∘ Equiv.cast e⟩
  have hTerm : W.term = I.term := freshBirth_align_inherited I J hI e
  have hStep : (suffixReceivingRoots W (P.fresh (j + 1)) g (ζ (j + 2)) prep).term =
      (suffixReceivingRoots I (P.fresh (j + 1)) g (ζ (j + 2)) prep).term := by
    dsimp only [suffixReceivingRoots, KernelRoots.insert, KernelRoots.contract]
    rw [hTerm]
  constructor
  · change (suffixReceivingRoots I (C.fresh (j + 1)) (C.pair (j + 1)) (ζ (j + 2))
      (C.prepare (j + 2))).term = _
    rw [hgC, hpC, hC]
    funext i
    rcases i with i | (i | i) <;> rfl
  · refine (inherit_succ_align C P hSeed ζ j (P.fresh (j + 1)) g prep rfl hgP hpP).symm.trans
      (hStep.trans ?_)
    rw [hP]
    funext i
    rcases i with i | (i | i) <;> rfl

/-- At first reception the fast birth marks sum to the difference
of the two actual inherited families. They have no all-slow fresh
address, since that address is removed at preparation. -/
theorem printedFixedRatioFreshCutSeed_fibre_of_finiteAt :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ)
      (Q : JetKernelTreeNormParameters), Q.s = infraredScale D (j + 1) → 0 < Q.κ → Q.κ ≤ cap →
      let C := printedFixedRatioFreshCut D a w z (j + 2)
      let P := printedFixedRatioFreshCut D a w z (j + 1)
      let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
      let R := printedFixedRatioFreshCutSides D a w z j (j + 1)
      let g := printedFixedRatioReceivingPair D w z (j + 1)
      let M := printedFixedRatioFreshCutSeed D a w z j
      ∀ {c₁ cΓ : ℝ}, JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ →
        ‖ζ (j + 2) - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ (j + 2)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 →
        (∀ i, (R.2.1 i).FiniteAt Q.κ Q.ρ Q.s ∧ (R.2.2 i).FiniteAt Q.κ Q.ρ Q.s) →
        Nonempty (PrintedFixedRatioSignedFibre (C.inherit ζ (j + 1)).term
          ((P.inherit ζ (j + 1)).term ∘ Equiv.cast (C.inherit_index_eq P rfl ζ (j + 1))) M.2) := by
  obtain ⟨cap, hcap, H⟩ := printedPreparedReceivingRepresentative_add_of_finiteAt
  refine ⟨cap, hcap, ?_⟩
  intro D a w z j Q hs hκ hk C P ζ R g M c₁ cΓ S hz hr hSide
  let prep := printedPreparedReceivingRepresentative D (j + 2)
  let Y := JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters Q)
  have hfinite (v : Y) : v.val.FiniteAt Q.κ Q.ρ (infraredScale D (j + 2)) := by
    rw [infraredScale_succ, ← hs]
    exact v.property
  have ha (v u : Y) : prep (v + u).val = prep v.val + prep u.val :=
    H D (j + 2) hκ hk Q.rho_pos v.val u.val (hfinite v) (hfinite u)
  have h0 : prep (0 : Y).val = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let A : Y →+ JetKernel chartCellFermi := ⟨⟨fun K => prep K.val, h0⟩, ha⟩
  let mark := printedFixedRatioFreshCutMark D a w z j
  have hm : ∀ i, mark i = R.2.2 i - R.2.1 i := printedFixedRatioFreshCutMark_eq_sub D a w z j
  obtain ⟨F⟩ := printedFixedRatioFast_fibre_of_pointwise_difference Q hκ.le S (ζ (j + 2))
    hz hr R.2.1 R.2.2 mark hSide hm prep A (fun _ => rfl)
  have hI : C.inherit ζ j = P.inherit ζ j := (printedFixedRatioFreshCut_birth D a w z j).1
  let slow (i : (C.inherit ζ j).Ix) := ((C.inherit ζ j).term i).normalize (ζ (j + 2))
  have h := freshBirth_terms C P rfl ζ j hI g prep rfl rfl rfl rfl
  dsimp only at h
  change (C.inherit ζ (j + 1)).term = Sum.elim slow (freshBirthRaw g (ζ (j + 2)) prep R.2.1) ∧
    (P.inherit ζ (j + 1)).term ∘ Equiv.cast (C.inherit_index_eq P rfl ζ (j + 1)) =
      Sum.elim slow (freshBirthRaw g (ζ (j + 2)) prep R.2.2) at h
  let N : M.1 → JetKernel chartCellFermi :=
    Sum.elim (fun a => prep ((JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize (ζ (j + 2))))
      (fun a => prep (preparedParentMixedBranchTerm g R.2.1 R.2.2 mark (ζ (j + 2)) a))
  have hM : M.2 = N := by
    funext i
    cases i <;> rfl
  rw [h.1, h.2, hM]
  exact F.extend_common_slow slow

end TiltedIsing.Impl.Reference.GMT17Printed
