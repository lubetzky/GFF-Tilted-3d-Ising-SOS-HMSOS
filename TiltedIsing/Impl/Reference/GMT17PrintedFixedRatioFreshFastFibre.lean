-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutSeed
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReceivingFibreStep
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMarkFibre
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Tactic

/-! # Fast fibres of a single changed fresh address -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private def forgetFreshFast {I : Type} :
    (JetKernelOneStepCanonicalSelfIndex × I) ⊕ SingleMarkBranchIx I I → PrintedFastIx I :=
  Sum.elim Sum.inl (printedFixedRatioForgetBranch id)

private def freshFastUnaryFibre {I : Type} (a : JetKernelOneStepCanonicalSelfIndex × I) :
    {m // forgetFreshFast m = .inl a} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.inl a, rfl⟩
  left_inv := by
    rintro ⟨m | ⟨r, d, slot, j, siblings⟩, hm⟩
    · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj hm).symm)
    · exact (Sum.inr_ne_inl hm).elim
  right_inv := by intro u; cases u; rfl

private def freshFastBranchFibre {I : Type} (r : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (ch : Fin (r + 2) → I) :
    {m // forgetFreshFast m = .inr ⟨r, d, ch⟩} ≃
      (Σ i : Fin (r + 2), {m : I // id m = ch i}) :=
  (Equiv.mk
    (by
      rintro ⟨m | m, hm⟩
      · exact (Sum.inl_ne_inr hm).elim
      · exact ⟨m, hm⟩)
    (fun m => ⟨.inr m.val, m.property⟩)
    (by
      rintro ⟨m | m, hm⟩
      · exact (Sum.inl_ne_inr hm).elim
      · rfl)
    (fun _ => rfl)).trans (printedFixedRatioBranchFibreEquiv id r d ch)

/-- A pointwise signed difference on the input addresses expands
into finite fast fibres after any additive operation on the
normalized output. The branching fibre retains the marked slot and
the original factorial. This includes a change of the fresh vertex. -/
theorem printedFixedRatioFast_fibre_of_pointwise_difference
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (hres : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    {I : Type} (C P M : I → JetKernel chartCellFermi)
    (hSide : ∀ i, (C i).FiniteAt Q.κ Q.ρ Q.s ∧ (P i).FiniteAt Q.κ Q.ρ Q.s)
    (hM : ∀ i, M i = P i - C i)
    (prep : JetKernel chartCellFermi → JetKernel chartCellFermi)
    (A : JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters Q) →+ JetKernel chartCellFermi)
    (hA : ∀ v, A v = prep v.val) :
    let raw (K : I → JetKernel chartCellFermi) : PrintedFastIx I → JetKernel chartCellFermi :=
      Sum.elim (fun a => prep ((JetKernel.oneStepCanonicalSelf g a.1 (K a.2)).normalize ζ))
        (fun a => prep (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 (K ∘ a.2.2)).smul
          ((Nat.factorial (a.1 + 2) : ℂ)⁻¹)).normalize ζ))
    let mark : (JetKernelOneStepCanonicalSelfIndex × I) ⊕ SingleMarkBranchIx I I →
        JetKernel chartCellFermi :=
      Sum.elim (fun a => prep ((JetKernel.oneStepCanonicalSelf g a.1 (M a.2)).normalize ζ))
        (fun a => prep (preparedParentMixedBranchTerm g C P M ζ a))
    Nonempty (PrintedFixedRatioSignedFibre (raw C) (raw P) mark) := by
  classical
  intro raw mark
  let X := JetKernelFiniteInputSpace chartCellFermi Q
  let C' (i : I) : X := ⟨C i, (hSide i).1⟩
  let P' (i : I) : X := ⟨P i, (hSide i).2⟩
  let M' (i : I) : X := P' i - C' i
  have hm (i : I) : (M' i).val = M i := (hM i).symm
  letI (i : I) : Unique {m : I // id m = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun m => Subtype.ext m.property⟩
  have hf (i : PrintedFastIx I) : Finite {m // forgetFreshFast m = i} := by
    rcases i with a | ⟨r, d, ch⟩
    · exact Finite.of_equiv _ (freshFastUnaryFibre a).symm
    · exact Finite.of_equiv _ (freshFastBranchFibre r d ch).symm
  refine ⟨⟨forgetFreshFast, hf, ?_⟩⟩
  intro i
  rcases i with a | ⟨r, d, ch⟩
  · letI : Finite {m // forgetFreshFast m = .inl a} := hf (.inl a)
    letI : Fintype {m // forgetFreshFast m = .inl a} := Fintype.ofFinite _
    let e := freshFastUnaryFibre a
    rw [← e.symm.sum_comp (fun m => mark m.val), Fintype.sum_unique]
    let T := (ContinuousMultilinearMap.ofSubsingleton ℂ _ _ (0 : Fin 1)).symm
      (S.selfDatumUntrimmedContinuous Q hκ (1 / 96) ζ le_rfl hz hres a.1)
    have hT (v : X) : (T v).val = (JetKernel.oneStepCanonicalSelf g a.1 v.val).normalize ζ :=
      S.vertexNormalized_unary_apply Q a.1.datum ζ v
    change prep ((JetKernel.oneStepCanonicalSelf g a.1 (M a.2)).normalize ζ) =
      prep ((JetKernel.oneStepCanonicalSelf g a.1 (P a.2)).normalize ζ) -
        prep ((JetKernel.oneStepCanonicalSelf g a.1 (C a.2)).normalize ζ)
    rw [← hm a.2]
    change prep ((JetKernel.oneStepCanonicalSelf g a.1 (M' a.2).val).normalize ζ) =
      prep ((JetKernel.oneStepCanonicalSelf g a.1 (P' a.2).val).normalize ζ) -
        prep ((JetKernel.oneStepCanonicalSelf g a.1 (C' a.2).val).normalize ζ)
    simp only [← hT, ← hA, M', map_sub]
  · letI : Finite {m // forgetFreshFast m = .inr ⟨r, d, ch⟩} := hf (.inr ⟨r, d, ch⟩)
    letI : Fintype {m // forgetFreshFast m = .inr ⟨r, d, ch⟩} := Fintype.ofFinite _
    let e := freshFastBranchFibre r d ch
    rw [← e.symm.sum_comp (fun m => mark m.val), Fintype.sum_sigma]
    have hsum (i : Fin (r + 2)) :
        (∑ m : {m : I // id m = ch i}, M' m.val) = P' (ch i) - C' (ch i) := by
      rw [Fintype.sum_unique]
      rfl
    have h := printedFixedRatioBranch_difference_of_fibres Q S hκ (1 / 96) ζ le_rfl hz hres
      r d ch id C' P' M' hsum prep A hA
    dsimp only at h
    simp only [hm] at h
    change (∑ x : Fin (r + 2), ∑ y : {m // id m = ch x},
      prep (preparedParentMixedBranchTerm g C P M ζ ⟨r, d, x, y.val, x.removeNth ch⟩)) = _
    exact h.symm

end TiltedIsing.Impl.Reference.GMT17Printed
