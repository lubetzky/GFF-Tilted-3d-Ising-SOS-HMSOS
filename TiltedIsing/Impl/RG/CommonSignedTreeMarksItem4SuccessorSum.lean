-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorPartition
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Coefficient sums on the canonical successor partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- A coefficient of the literal marked kernel is summable on the inner
ball by the operator majorant of the normal reserve. -/
theorem Item4Pencil.NormalReserve.summable_markCoefficient
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    {P : Item4Pencil D} {L : Item4Lift D Qin Qout J} {R r : ℝ} (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin J) (hx : x ∈ ball 0 r)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
    Summable (fun i => (P.mark x v i).value (n + 2) α z) := by
  obtain ⟨_, _, e, he, hE⟩ := hL
  have hE' := (he.comp_injective (i := Sum.inr) Sum.inr_injective).mul_right ‖v‖
  have hN : Summable (fun i => ‖L.marked i x v‖) := hE'.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ((hE x hx).2.2.2 i).2) (norm_nonneg _)))
  let ev := jetKernelTreeFullCoefficientCLM (p := D.p) Qout n α z
  have hv (i : Item4MarkedIx D J) : ev (L.marked i x v) = (P.mark x v i).value (n + 2) α z :=
    congrArg (fun K : JetKernel D.p => K.value (n + 2) α z) (((hE x hx).2.2.2 i).1 v).1
  exact (ev.hasSum hN.of_norm.hasSum).summable.congr hv

private def item4CurrentChannelEquiv (D : KernelChart) (J : ℕ) :
    ((c : Item4BirthChannel) × Item4SeedIx D.loc J c) ≃
      Item4SeedIx D.loc J .endpoint ⊕ Item4SeedIx D.loc J .unary ⊕ Item4SeedIx D.loc J .branch where
  toFun
    | ⟨.endpoint, i⟩ => .inl i
    | ⟨.unary, i⟩ => .inr (.inl i)
    | ⟨.branch, i⟩ => .inr (.inr i)
  invFun
    | .inl i => ⟨.endpoint, i⟩
    | .inr (.inl i) => ⟨.unary, i⟩
    | .inr (.inr i) => ⟨.branch, i⟩
  left_inv i := by rcases i with ⟨c,i⟩; cases c <;> rfl
  right_inv i := by rcases i with i | (i | i) <;> rfl

private theorem item4CurrentChannel_tsum (D : KernelChart) (J : ℕ)
    (F : (c : Item4BirthChannel) → Item4SeedIx D.loc J c → ℂ)
    (hF : ∀ c, Summable (F c)) :
    (∑' i : (c : Item4BirthChannel) × Item4SeedIx D.loc J c, F i.1 i.2) =
      (∑' i, F .endpoint i) + ((∑' i, F .unary i) + ∑' i, F .branch i) := by
  let f := item4CurrentChannelEquiv D J
  let A (i : (c : Item4BirthChannel) × Item4SeedIx D.loc J c) := F i.1 i.2
  let B := Sum.elim (F .endpoint) (Sum.elim (F .unary) (F .branch))
  have he : A ∘ f.symm = B := by
    funext i
    rcases i with i | (i | i) <;> rfl
  calc
    _ = ∑' i, A (f.symm i) := (f.symm.tsum_eq A).symm
    _ = ∑' i, B i := congrArg tsum he
    _ = (∑' i, F .endpoint i) + ∑' i, Sum.elim (F .unary) (F .branch) i :=
      Summable.tsum_sum (hF .endpoint) (Summable.sum _ (hF .unary) (hF .branch))
    _ = _ := congrArg ((∑' i, F .endpoint i) + ·) (Summable.tsum_sum (hF .unary) (hF .branch))

/-- On the normal reserve the signed coefficient sum partitions into
the inherited replacements and the three current birth channels. Each
summand is summable before taking its signed sum. -/
theorem Item4Pencil.NormalReserve.markCoefficient_tsum_succ
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    {P : Item4Pencil D} {L : Item4Lift D Qin Qout (J + 1)} {R r : ℝ} (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin (J + 1)) (hx : x ∈ ball 0 r)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
    let e := item4MarkedSuccessorEquiv D J
    let out (i : Item4MarkedIx D (J + 1)) := (P.mark x v i).value (n + 2) α z
    let prev (i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J)) := out (e.symm (.inl i))
    let cur (c : Item4BirthChannel) (i : Item4SeedIx D.loc (J + 1) c) :=
      ((P.seed x v (J + 1) c).term i).value (n + 2) α z
    Summable prev ∧ (∀ c, Summable (cur c)) ∧
      (∑' i, out i) = (∑' i, prev i) + (∑' i, cur .endpoint i) + (∑' i, cur .unary i) + ∑' i, cur .branch i := by
  intro e out prev cur
  have hOut := hL.summable_markCoefficient x v hx n α z
  let C (i : (c : Item4BirthChannel) × Item4SeedIx D.loc (J + 1) c) := cur i.1 i.2
  have hC (i : (c : Item4BirthChannel) × Item4SeedIx D.loc (J + 1) c) :
      out (e.symm (.inr i)) = C i :=
    congrArg (fun K : JetKernel D.p => K.value (n + 2) α z) (P.mark_successorEquiv_current x v i.1 i.2)
  have hPrev : Summable prev :=
    (hOut.comp_injective e.symm.injective).comp_injective Sum.inl_injective
  have hCur : Summable C :=
    ((hOut.comp_injective e.symm.injective).comp_injective Sum.inr_injective).congr hC
  have hEach (c : Item4BirthChannel) : Summable (cur c) := hCur.sigma_factor c
  have hAll : (fun i => out (e.symm i)) = Sum.elim prev C := by
    funext i
    rcases i with i | i
    · rfl
    · exact hC i
  refine ⟨hPrev, hEach, ?_⟩
  calc
    _ = ∑' i, out (e.symm i) := (e.symm.tsum_eq out).symm
    _ = ∑' i, Sum.elim prev C i := congrArg tsum hAll
    _ = (∑' i, prev i) + ∑' i, C i := Summable.tsum_sum hPrev hCur
    _ = _ := by rw [item4CurrentChannel_tsum D (J + 1) cur hEach, ← add_assoc, ← add_assoc]

end TiltedIsing.Impl.RG.Packet3
