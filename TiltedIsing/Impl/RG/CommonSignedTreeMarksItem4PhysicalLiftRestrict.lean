-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic

/-! # Common output norms for the ordinary and marked physical lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- The full-kernel inclusion at smaller spatial and degree weights
keeps the literal kernel coefficients. -/
theorem item4Physical_outputInclusion_of_weights {p : Fin 2 → ℝ × ℝ}
    (Q Q' : JetKernelTreeNormParameters) (hs : Q.s = Q'.s)
    (hκ : Q'.κ ≤ Q.κ) (hb : Q'.ρ ≤ Q.ρ) :
    ∃ I : JetKernelTreeFullSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q',
      (∀ W, (I W).val = W.val) ∧ ∀ W, ‖I W‖ ≤ ‖W‖ := by
  obtain ⟨I, hI⟩ := item4_fullChartInclusion_of_weights (p := p) Q Q' hs hκ hb
  refine ⟨I, hI, fun W => ?_⟩
  change ((I W).val.normAt Q'.κ Q'.ρ Q'.s).toReal ≤ (W.val.normAt Q.κ Q.ρ Q.s).toReal
  rw [hI, ← hs]
  exact ENNReal.toReal_mono W.property.ne
    (item4_normAt_le_of_weights W.val hκ Q'.rho_pos.le hb Q.scale_pos)

/-- Apply a bounded inclusion to each ordinary term and each marked
operator, retaining the signed root and birth indices. -/
@[expose] noncomputable def Item4Lift.mapPhysicalOutput
    {D : KernelChart} {Qin Q Q' : JetKernelTreeNormParameters} {J : ℕ}
    (L : Item4Lift D Qin Q J)
    (I : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q') :
    Item4Lift D Qin Q' J where
  value i x := I (L.value i x)
  trim i x := I (L.trim i x)
  marked i x := I.comp (L.marked i x)
  trimMarked i x := I.comp (L.trimMarked i x)

/-- A bounded output map commutes with both ordinary signed sums on
the inner normal reserve. -/
theorem Item4Pencil.mapPhysicalOutput_values
    {D : KernelChart} {Qin Q Q' : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Q J)
    (I : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q')
    {R r : ℝ} (hN : P.NormalReserve L R r)
    {x : Item4EndpointCoordinates D.p Qin J} (hx : x ∈ ball 0 r) :
    (L.mapPhysicalOutput I).action x = I (L.action x) ∧
    (L.mapPhysicalOutput I).remainder x = I (L.remainder x) := by
  obtain ⟨_, _, e, he, hNormal⟩ := hN
  have h := (hNormal x hx).2.2.1
  have hV (i : Item4RootIx J) : ‖L.value i x‖ ≤ e (.inl i) := by
    linarith only [h i, norm_nonneg (L.trim i x), norm_nonneg (fderiv ℂ (L.value i) x),
      norm_nonneg (fderiv ℂ (L.trim i) x)]
  have hT (i : Item4RootIx J) : ‖L.trim i x‖ ≤ e (.inl i) := by
    linarith only [h i, norm_nonneg (L.value i x), norm_nonneg (fderiv ℂ (L.value i) x),
      norm_nonneg (fderiv ℂ (L.trim i) x)]
  have hSumm := he.comp_injective Sum.inl_injective
  have hSv : Summable (fun i => L.value i x) :=
    (hSumm.of_nonneg_of_le (fun _ => norm_nonneg _) hV).of_norm
  have hSt : Summable (fun i => L.trim i x) :=
    (hSumm.of_nonneg_of_le (fun _ => norm_nonneg _) hT).of_norm
  exact ⟨(I.map_tsum hSv).symm, (I.map_tsum hSt).symm⟩

/-- Change the output norm of the normal reserve by a bounded map
that represents exactly the same underlying kernels. -/
theorem Item4Pencil.normalReserve_map_of_kernelIdentity
    {D : KernelChart} {Qin Q Q' : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Q J)
    (I : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q')
    (hI : ∀ K, (I K).val = K.val) {R r : ℝ} (hR : r ≤ R)
    (hN : P.NormalReserve L R r) :
    P.NormalReserve (L.mapPhysicalOutput I) R r
    := by
  obtain ⟨hDiff, hValue, e, he, hAll⟩ := hN
  let L' := L.mapPhysicalOutput I
  let d := ‖I‖
  have hd : 0 ≤ d := norm_nonneg _
  refine ⟨fun i => ⟨I.differentiable.comp_differentiableOn (hDiff i).1,
    I.differentiable.comp_differentiableOn (hDiff i).2⟩, ?_, (fun a => d * e a), he.mul_left d, ?_⟩
  · intro x hx i
    exact ⟨(hI _).trans (hValue x hx i).1, (hI _).trans (hValue x hx i).2⟩
  intro x hx
  have hx' := isOpen_ball.mem_nhds (ball_subset_ball hR hx)
  obtain ⟨hAction, hTrim, hOrd, hMark⟩ := hAll x hx
  obtain ⟨hAEq, hREq⟩ := P.mapPhysicalOutput_values L I ⟨hDiff, hValue, e, he, hAll⟩ hx
  refine ⟨(congrArg Subtype.val hAEq).trans ((hI _).trans hAction),
    (congrArg Subtype.val hREq).trans ((hI _).trans hTrim), ?_, ?_⟩
  · intro i
    have hv := (hDiff i).1.differentiableAt hx'
    have ht := (hDiff i).2.differentiableAt hx'
    have heV : fderiv ℂ (L'.value i) x = I.comp (fderiv ℂ (L.value i) x) :=
      (I.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
    have heT : fderiv ℂ (L'.trim i) x = I.comp (fderiv ℂ (L.trim i) x) :=
      (I.hasFDerivAt.comp x ht.hasFDerivAt).fderiv
    change ‖I (L.value i x)‖ + ‖I (L.trim i x)‖ +
      ‖fderiv ℂ (L'.value i) x‖ + ‖fderiv ℂ (L'.trim i) x‖ ≤ d * e (.inl i)
    rw [heV, heT]
    have h := add_le_add
      (add_le_add (add_le_add (I.le_opNorm (L.value i x)) (I.le_opNorm (L.trim i x)))
        (I.opNorm_comp_le (fderiv ℂ (L.value i) x)))
      (I.opNorm_comp_le (fderiv ℂ (L.trim i) x))
    refine h.trans ?_
    change d * ‖L.value i x‖ + d * ‖L.trim i x‖ + d * ‖fderiv ℂ (L.value i) x‖ +
      d * ‖fderiv ℂ (L.trim i) x‖ ≤ d * e (.inl i)
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left (hOrd i) hd
  · intro a
    obtain ⟨hKernel, hMass⟩ := hMark a
    refine ⟨fun v => ⟨(hI _).trans (hKernel v).1, (hI _).trans (hKernel v).2⟩, ?_⟩
    change ‖I.comp (L.marked a x)‖ + ‖I.comp (L.trimMarked a x)‖ ≤ d * e (.inr a)
    refine (add_le_add (I.opNorm_comp_le (L.marked a x)) (I.opNorm_comp_le (L.trimMarked a x))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hMass hd

end TiltedIsing.Impl.RG.Packet3
