-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4GroupedChildren

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SeedOperators
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import Mathlib.Tactic

/-! # Signed child replacement in the successor differential -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private def item4ChildSumEquiv (I A B : Type) :
    EndpointMarkStepIx I (A ⊕ B) ≃ EndpointMarkStepIx I A ⊕ EndpointMarkStepIx I B where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl (d, .inl a)) => .inl (.inr (.inl (d, a)))
    | .inr (.inl (d, .inr b)) => .inr (.inr (.inl (d, b)))
    | .inr (.inr ⟨j, d, l, .inl a, ch⟩) => .inl (.inr (.inr ⟨j, d, l, a, ch⟩))
    | .inr (.inr ⟨j, d, l, .inr b, ch⟩) => .inr (.inr (.inr ⟨j, d, l, b, ch⟩))
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inl (.inr (.inl (d, a))) => .inr (.inl (d, .inl a))
    | .inr (.inr (.inl (d, b))) => .inr (.inl (d, .inr b))
    | .inl (.inr (.inr ⟨j, d, l, a, ch⟩)) => .inr (.inr ⟨j, d, l, .inl a, ch⟩)
    | .inr (.inr (.inr ⟨j, d, l, b, ch⟩)) => .inr (.inr ⟨j, d, l, .inr b, ch⟩)
  left_inv i := by
    rcases i with (a | b) | (⟨d, a | b⟩ | ⟨j, d, l, a | b, ch⟩) <;> rfl
  right_inv i := by
    rcases i with (a | (⟨d, a⟩ | ⟨j, d, l, a, ch⟩)) | (b | (⟨d, b⟩ | ⟨j, d, l, b, ch⟩)) <;> rfl

private theorem item4ChildSumEquiv_term {p : Fin 2 → ℝ × ℝ}
    (W : KernelRoots p) (g : JetKernelOneStepPairingData p)
    {A B : Type} (K : A → JetKernel p) (L : B → JetKernel p)
    (i : EndpointMarkStepIx W.Ix A ⊕ EndpointMarkStepIx W.Ix B) :
    W.endpointMarkedContract g (Sum.elim K L) ((item4ChildSumEquiv W.Ix A B).symm i) =
      Sum.elim (W.endpointMarkedContract g K) (W.endpointMarkedContract g L) i := by
  rcases i with (a | (⟨d, a⟩ | ⟨j, d, l, a, ch⟩)) | (b | (⟨d, b⟩ | ⟨j, d, l, b, ch⟩)) <;> rfl

private theorem item4_trimMarked_mass_lt_top
    {D : KernelChart} {Qin Q : JetKernelTreeNormParameters} {J : ℕ}
    {P : Item4Pencil D} {L : Item4Lift D Qin Q J} {R r : ℝ} (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin J) (hx : x ∈ ball 0 r) :
    (∑' a, (D.rem (J + 1) (P.mark x v a)).normAt Q.κ Q.ρ Q.s) < ⊤ := by
  obtain ⟨_, _, e, he, hE⟩ := hL
  have hE' := (he.comp_injective (i := Sum.inr) Sum.inr_injective).mul_right ‖v‖
  have hN : Summable (fun a => ‖L.trimMarked a x v‖) := hE'.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans ((hE x hx).2.2.2 a).2) (norm_nonneg _)))
  have heq a : (D.rem (J + 1) (P.mark x v a)).normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖L.trimMarked a x v‖ := by
    rw [← (((hE x hx).2.2.2 a).1 v).2]
    exact (ENNReal.ofReal_toReal (L.trimMarked a x v).property.ne).symm
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => norm_nonneg (L.trimMarked a x v)) hN]
  exact ENNReal.ofReal_lt_top

/-- The normalized grouped child derivative sums to exactly the inherited
occurrences and the two current local replacements. All entries use the
original ordered multiplicities, and the incoming marked family is the
fixed trim at the preceding point on the same pencil. -/
theorem Item4Pencil.item4_positiveChildren_hasSum_of_normalReserve
    {D : KernelChart} {Qin Q Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (hs : Q.s = infraredScale D.shell (J + 1))
    {Lprev : Item4Lift D Qin Q J} {L : Item4Lift D Qin Qout (J + 1)} {R r : ℝ}
    (hPrev : P.NormalReserve Lprev R r) (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin (J + 1)) (hx : x ∈ ball 0 r)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let H : Hist (J + 1) := fun a => u a.val
    let ζ := 1 + KernelChart.z H
    let W₀ := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let W := D.oldUnitRootInput H (W₀.insert (D.oldLocal H))
    let G := (P.basePair (J + 1)).perturb (P.covarianceDirection (J + 1)) (a.1.covariance (J + 1))
    let f := Item4EndpointCoordinates.prefixCLM (p := D.p) (Q := Qin) (Nat.le_succ J)
    let B (i : Item4MarkedIx D J) := D.rem (J + 1) (P.mark (f x) (f v) i)
    let K := P.localInputVariation J x v
    let e := item4MarkedSuccessorEquiv D J
    ζ ≠ 0 →
    ∀ {c₁ cΓ : ℝ} (S : JetKernelTreeShellControl G Q.κ Q.s c₁ cΓ)
      (dG : JetKernelOneStepPairingData D.p) (U dU : JetKernelFiniteInputSpace D.p Q),
      U.val = JetKernel.tsum W.term →
      (∑' i, (W.term i).normAt Q.κ Q.ρ Q.s) < ⊤ →
      dU.val = ((JetKernel.tsum B).add (K false)).add (K true) →
      HasSum (fun a => ζ⁻¹ ^ ((n + 2) / 2) * groupedShellDifferentialCoefficient Q S dG U dU 0 n α z a)
        ((∑' i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J),
          (P.mark x v (e.symm (.inl i))).value (n + 2) α z) +
          ∑' i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool,
            ((P.seed x v (J + 1) .endpoint).term (.inl i)).value (n + 2) α z) := by
  intro a u g V H ζ W₀ W G f B K e hζ c₁ cΓ S dG U dU hU hWU hD
  let Z : Item4MarkedIx D J ⊕ Bool → JetKernel D.p := Sum.elim B K
  have hB := item4_trimMarked_mass_lt_top hPrev (f x) (f v)
    (Item4EndpointCoordinates.prefixCLM_mem_ball (Nat.le_succ J) hx)
  have hK : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr (fun i _ => ?_)
    rw [hs]
    exact P.item4_localInputVariation_finiteAt x v J i Q.κ Q.ρ Q.rho_pos
  have hZ : (∑' i, (Z i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hB, hK⟩
  have hZval : JetKernel.tsum Z = dU.val := by
    rw [show Z = Sum.elim B K by rfl]
    rw [jetKernelTree_tsum_sum _ _ (jetKernelTree_coefficient_summable_all _ _ _ _ Q.rho_pos Q.scale_pos hB)
      (jetKernelTree_coefficient_summable_all _ _ _ _ Q.rho_pos Q.scale_pos hK), hD]
    apply JetKernel.ext_value
    funext m l y
    simp only [jetKernelTree_tsum_value, tsum_fintype, JetKernel.add, Fintype.sum_bool]
    ring
  let s := ζ⁻¹ ^ ((n + 2) / 2)
  let F (i : EndpointMarkStepIx (Item4PositiveInputIx J) (Item4MarkedIx D J ⊕ Bool)) :=
    (W.endpointMarkedContract G Z i).value (n + 2) α z
  let A (i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J)) :=
    (W.endpointMarkedContract G B i).value (n + 2) α z
  let C (i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool) :=
    (W.endpointMarkedContract G K i).value (n + 2) α z
  let q := item4ChildSumEquiv (Item4PositiveInputIx J) (Item4MarkedIx D J) Bool
  have hFq : (fun i => F (q.symm i)) = Sum.elim A C := by
    funext i
    rcases i with i | i
    · exact congrArg (fun K : JetKernel D.p => K.value (n + 2) α z)
        (item4ChildSumEquiv_term W G B K (.inl i))
    · exact congrArg (fun K : JetKernel D.p => K.value (n + 2) α z)
        (item4ChildSumEquiv_term W G B K (.inr i))
  obtain ⟨hI, hCur, _⟩ := hL.markCoefficient_tsum_succ x v hx n α z
  have hPrevTerm (i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J)) :
      (P.mark x v (e.symm (.inl i))).value (n + 2) α z = s * A i :=
    congrArg (fun K : JetKernel D.p => K.value (n + 2) α z)
      (P.mark_successorEquiv_inherited_oldUnit x v i hζ)
  have hNextTerm (i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool) :
      ((P.seed x v (J + 1) .endpoint).term (.inl i)).value (n + 2) α z = s * C i := by
    have hG : rescalePairing (g (J + 1)) ζ⁻¹ = G :=
      item4_rescalePairing_cancel G ζ hζ
    change ((W.endpointMarkedContract (rescalePairing (g (J + 1)) ζ⁻¹) K i).normalize ζ).value
      (n + 2) α z = _
    rw [hG]
    rfl
  have hs' : s ≠ 0 := pow_ne_zero _ (inv_ne_zero hζ)
  have hA : Summable A := by
    have h := ((hI.congr hPrevTerm).mul_left s⁻¹)
    simpa only [← mul_assoc, inv_mul_cancel₀ hs', one_mul] using h
  have hC : Summable C := by
    have hC' (i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool) :=
      hNextTerm i
    have h := (((hCur .endpoint).comp_injective (i := Sum.inl) Sum.inl_injective).congr hC').mul_left s⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hs', one_mul] using h
  have hF : Summable F := by
    have h : Summable (fun i => F (q.symm i)) := hFq.symm ▸ (Summable.sum _ hA hC)
    exact q.symm.summable_iff.mp h
  have hGroup := W.hasSum_groupedChildVariationCoefficient_of_finiteMass Z Q S hWU hZ dG n α z hF
  have hGroup' : HasSum (groupedShellDifferentialCoefficient Q S dG U dU 0 n α z) (∑' i, F i) := by
    have hU' : (⟨JetKernel.tsum W.term, (JetKernel.tsum_normAt_le W.term Q.κ Q.ρ Q.s).trans_lt hWU⟩ :
        JetKernelFiniteInputSpace D.p Q) = U := Subtype.ext hU.symm
    have hD' : (⟨JetKernel.tsum Z, (JetKernel.tsum_normAt_le Z Q.κ Q.ρ Q.s).trans_lt hZ⟩ :
        JetKernelFiniteInputSpace D.p Q) = dU := Subtype.ext hZval
    rw [hU', hD'] at hGroup
    exact hGroup
  have hSplit : (∑' i, F i) = (∑' i, A i) + ∑' i, C i := by
    rw [← q.symm.tsum_eq F, hFq]
    exact Summable.tsum_sum hA hC
  have ho : (∑' i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J),
      (P.mark x v (e.symm (.inl i))).value (n + 2) α z) = s * (∑' i, A i) :=
    (tsum_congr hPrevTerm).trans tsum_mul_left
  have hn : (∑' i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool,
      ((P.seed x v (J + 1) .endpoint).term (.inl i)).value (n + 2) α z) = s * (∑' i, C i) :=
    (tsum_congr hNextTerm).trans tsum_mul_left
  have heq := (congrArg₂ (· + ·) ho hn).trans ((mul_add s _ _).symm.trans
    (congrArg (s * ·) hSplit.symm))
  rw [heq]
  exact hGroup'.mul_left s

end TiltedIsing.Impl.RG.Packet3
