-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReceivingFibreStep
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import Mathlib.Tactic

/-! # Signed identification of the inherited carry suffix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Signed terms in a finite fibre sum to the difference at the underlying occurrence. -/
structure PrintedFixedRatioSignedFibre {I J : Type}
    (C P : I → JetKernel chartCellFermi) (M : J → JetKernel chartCellFermi) where
  forget : J → I
  finite : ∀ i, Finite {m : J // forget m = i}
  sum_eq (i : I) :
    letI := finite i
    letI := Fintype.ofFinite {m : J // forget m = i}
    ∑ m : {m : J // forget m = i}, M m.val = P i - C i

private noncomputable def suffixReceivingRoots (R : KernelRoots chartCellFermi)
    (B : JetKernel chartCellFermi) (g : JetKernelOneStepPairingData chartCellFermi)
    (ζ : ℂ) (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) :
    KernelRoots chartCellFermi :=
  let U := R.insert B
  let O := U.contract g
  ⟨R.Ix ⊕ PrintedFastIx U.Ix, Sum.elim (fun i => (R.term i).normalize ζ)
    (fun i => prep ((O.term (.inr i)).normalize ζ)),
    Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩

private theorem suffixReceiving_align (R U : KernelRoots chartCellFermi) (h : R.Ix = U.Ix)
    (B : JetKernel chartCellFermi) (g : JetKernelOneStepPairingData chartCellFermi)
    (ζ : ℂ) (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) :
    let V := suffixReceivingRoots U B g ζ prep
    let W := suffixReceivingRoots
      { Ix := R.Ix, term := U.term ∘ Equiv.cast h, initialR := U.initialR ∘ Equiv.cast h } B g ζ prep
    let e := Equiv.cast (congrArg (fun I : Type => I ⊕ PrintedFastIx (Unit ⊕ I)) h)
    W.term = V.term ∘ e := by
  cases R with
  | mk I R a =>
    cases U with
    | mk J U b =>
      change I = J at h
      cases h
      rfl

/-- The common folded address may be fixed before the child replacement.
The first family supplies the address type, and the second is transported
by the same equality of index types used to specify the ordered siblings. -/
private theorem inherit_succ_align
    (C P : PrintedFixedRatioSchedule) (h : C.seed.Ix = P.seed.Ix) (ζ : ℕ → ℂ) (j : ℕ)
    (B : JetKernel chartCellFermi) (g : JetKernelOneStepPairingData chartCellFermi)
    (prep : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (hB : P.fresh (j + 1) = B) (hg : P.pair (j + 1) = g) (hP : P.prepare (j + 2) = prep) :
    let R := C.inherit ζ j
    let U := P.inherit ζ j
    let e := Equiv.cast (C.inherit_index_eq P h ζ j)
    let V := suffixReceivingRoots
      { Ix := R.Ix, term := U.term ∘ e, initialR := U.initialR ∘ e } B g (ζ (j + 2)) prep
    V.term = (P.inherit ζ (j + 1)).term ∘ Equiv.cast (C.inherit_index_eq P h ζ (j + 1)) := by
  intro R U e V
  subst B
  subst g
  subst prep
  exact suffixReceiving_align R U (C.inherit_index_eq P h ζ j) _ _ _ _

private theorem insert_align (R U : KernelRoots chartCellFermi) (h : R.Ix = U.Ix)
    (B : JetKernel chartCellFermi) :
    (U.insert B).term ∘ Equiv.cast (congrArg (fun I : Type => Unit ⊕ I) h) =
      Sum.elim (fun _ => B) (U.term ∘ Equiv.cast h) := by
  cases R with
  | mk I R a =>
    cases U with
    | mk J U b =>
      change I = J at h
      cases h
      funext i
      cases i <;> rfl

/-- At a common subsequent receiver the signed fibre equality is
preserved using the two schedules' actual ordered sibling kernels. -/
theorem printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (D : InfraredShellData) (C P : PrintedFixedRatioSchedule)
      (h : C.seed.Ix = P.seed.Ix) (ζ : ℕ → ℂ) (j : ℕ)
      (Q : JetKernelTreeNormParameters) (hs : Q.s = infraredScale D (j + 1))
      (hκ : 0 < Q.κ) (hcap : Q.κ ≤ cap)
      {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
      (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
      (hζ : ‖ζ (j + 2) - 1‖ ≤ 1 / 96)
      (hres : (2 * ‖ζ (j + 2)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
      (hB : C.fresh (j + 1) = P.fresh (j + 1))
      (hgC : C.pair (j + 1) = g) (hgP : P.pair (j + 1) = g)
      (hpC : C.prepare (j + 2) = printedPreparedReceivingRepresentative D (j + 2))
      (hpP : P.prepare (j + 2) = printedPreparedReceivingRepresentative D (j + 2))
      (M : Σ J : Type, J → JetKernel chartCellFermi),
      let R := C.inherit ζ j
      let U := P.inherit ζ j
      let R' := C.inherit ζ (j + 1)
      let U' := P.inherit ζ (j + 1)
      let side := C.sides P h ζ (j + 1)
      let prep := printedPreparedReceivingRepresentative D (j + 2)
      let mark := Sum.elim (fun m => (M.2 m).normalize (ζ (j + 2)))
        (Sum.elim (fun p : JetKernelOneStepCanonicalSelfIndex × M.1 =>
          prep ((JetKernel.oneStepCanonicalSelf g p.1 (M.2 p.2)).normalize (ζ (j + 2))))
          (fun p => prep (preparedParentMixedBranchTerm g side.2.1 side.2.2 M.2 (ζ (j + 2)) p)))
      (∀ i, (side.2.1 i).FiniteAt Q.κ Q.ρ Q.s ∧ (side.2.2 i).FiniteAt Q.κ Q.ρ Q.s) →
      (∀ i, (M.2 i).FiniteAt Q.κ Q.ρ Q.s) →
      Nonempty (PrintedFixedRatioSignedFibre R.term
        (U.term ∘ Equiv.cast (C.inherit_index_eq P h ζ j)) M.2) →
      Nonempty (PrintedFixedRatioSignedFibre R'.term
        (U'.term ∘ Equiv.cast (C.inherit_index_eq P h ζ (j + 1))) mark) := by
  obtain ⟨cap, hc, H⟩ := printedFixedRatioReceivingStep_fibreSum
  refine ⟨cap, hc, ?_⟩
  intro D C P h ζ j Q hs hκ hcap g c₁ cΓ S hζ hres hB hgC hgP hpC hpP M R U R' U' side prep mark
    hSide hM ⟨F⟩
  have sideC : side.2.1 = Sum.elim (fun _ => C.fresh (j + 1)) R.term := by
    simp only [side, R, PrintedFixedRatioSchedule.sides, Nat.succ_sub_one, PrintedFixedRatioSchedule.input,
      KernelRoots.insert]
  have sideP : side.2.2 = Sum.elim (fun _ => P.fresh (j + 1))
      (U.term ∘ Equiv.cast (C.inherit_index_eq P h ζ j)) := by
    unfold side PrintedFixedRatioSchedule.sides
    simp only [Nat.succ_sub_one, PrintedFixedRatioSchedule.input]
    exact insert_align (C.inherit ζ j) (P.inherit ζ j)
      (C.inherit_index_eq P h ζ j) (P.fresh (j + 1))
  let A (i : Unit ⊕ R.Ix) : JetKernelFiniteInputSpace chartCellFermi Q := ⟨side.2.1 i, (hSide i).1⟩
  let B (i : Unit ⊕ R.Ix) : JetKernelFiniteInputSpace chartCellFermi Q := ⟨side.2.2 i, (hSide i).2⟩
  let N (i : M.1) : JetKernelFiniteInputSpace chartCellFermi Q := ⟨M.2 i, hM i⟩
  have hAB : A (.inl ()) = B (.inl ()) := Subtype.ext (by
    change side.2.1 (.inl ()) = side.2.2 (.inl ())
    rw [sideC, sideP]; exact hB)
  letI (i : R.Ix) : Finite {m : M.1 // F.forget m = i} := F.finite i
  letI (i : R.Ix) : Fintype {m : M.1 // F.forget m = i} := Fintype.ofFinite _
  have hF (i : R.Ix) : ∑ m : {m : M.1 // F.forget m = i}, N m.val = B (.inr i) - A (.inr i) := by
    apply Subtype.ext
    let v : JetKernelFiniteInputSpace chartCellFermi Q →+ JetKernel chartCellFermi :=
      ⟨⟨fun K => K.val, rfl⟩, fun _ _ => rfl⟩
    change v (∑ m : {m : M.1 // F.forget m = i}, N m.val) = _
    rw [map_sum]
    change ∑ m : {m : M.1 // F.forget m = i}, M.2 m.val = side.2.2 (.inr i) - side.2.1 (.inr i)
    rw [sideC, sideP]
    exact F.sum_eq i
  let G := printedFixedRatioForgetMarkStep F.forget
  have hG := printedFixedRatioForgetMarkStep_finite F.forget F.finite
  let inst (i : R.Ix ⊕ PrintedFastIx (Unit ⊕ R.Ix)) :
      Fintype {m // printedFixedRatioForgetMarkStep F.forget m = i} :=
    @Fintype.ofFinite _ (hG i)
  refine ⟨⟨G, hG, ?_⟩⟩
  have hStep := @H D (j + 1) Q hs hκ hcap g c₁ cΓ S (ζ (j + 2)) hζ hres R.Ix M.1 F.forget
    (fun i => Fintype.ofFinite {m : M.1 // F.forget m = i}) inst A B N hAB hF
  have hRight := inherit_succ_align C P h ζ j _ g prep rfl hgP hpP
  let W := suffixReceivingRoots R (C.fresh (j + 1)) g (ζ (j + 2)) prep
  have hLeft : R'.term = W.term := by
    change (suffixReceivingRoots R (C.fresh (j + 1)) (C.pair (j + 1))
      (ζ (j + 2)) (C.prepare (j + 2))).term = W.term
    rw [hgC, hpC]
  have hA (i : R'.Ix) : W.term i =
      (Sum.elim (fun i => (A (.inr i)).val.normalize (ζ (j + 2)))
        (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf g p.1 (A p.2).val).normalize (ζ (j + 2))))
          (fun p => prep (((JetKernel.oneStepColorContraction g (p.1 + 2) p.2.1
            (fun i => (A (p.2.2 i)).val)).smul ((Nat.factorial (p.1 + 2) : ℂ)⁻¹)).normalize (ζ (j + 2)))))) i := by
    rcases i with i | (p | p) <;> simp only [A, sideC, W, suffixReceivingRoots,
      KernelRoots.insert, KernelRoots.contract, Sum.elim_inl, Sum.elim_inr, JetKernel.oneStepCanonicalSelf] <;> rfl
  intro i
  letI : Finite {m // G m = i} := hG i
  letI := Fintype.ofFinite {m // G m = i}
  change (∑ m : {m // G m = i}, mark m.val) = U'.term (Equiv.cast (C.inherit_index_eq P h ζ (j + 1)) i) - R'.term i
  have hBi (i : Unit ⊕ R.Ix) : (B i).val =
      Sum.elim (fun _ => P.fresh (j + 1))
        (U.term ∘ Equiv.cast (C.inherit_index_eq P h ζ j)) i :=
    congrFun sideP i
  have e := hStep i
  change (∑ m : {m // G m = i}, mark m.val) = _ at e
  refine e.trans (congrArg₂ (· - ·) ?_ ((hA i).symm.trans (congrFun hLeft i).symm))
  refine Eq.trans ?_ (congrFun hRight i)
  rcases i with i | (p | p) <;> simp only [hBi, suffixReceivingRoots, KernelRoots.insert, KernelRoots.contract,
    Sum.elim_inl, Sum.elim_inr, JetKernel.oneStepCanonicalSelf, Function.comp_apply] <;> rfl

end TiltedIsing.Impl.Reference.GMT17Printed
