-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries

import TiltedIsing.Impl.RG.CommonSignedTreeMarksChartPencilDerivative
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import Mathlib.Tactic

/-! # The fixed spatial trim of the signed differential -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal Topology

private theorem item4_fullChartInclusion {p : Fin 2 → ℝ × ℝ}
    (Q Q' : JetKernelTreeNormParameters) (hs : Q.s = Q'.s) (hk : Q'.κ ≤ Q.κ) (hb : Q'.ρ ≤ Q.ρ) :
    ∃ I : JetKernelTreeFullSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q', ∀ W, (I W).val = W.val := by
  have hm (W : JetKernel p) : W.normAt Q'.κ Q'.ρ Q'.s ≤ W.normAt Q.κ Q.ρ Q.s := by
    rw [← hs]
    exact item4_normAt_le_of_weights W hk Q'.rho_pos.le hb Q.scale_pos
  let L : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetKernelTreeFullSpace p Q' :=
    { toFun W := ⟨W.val, (hm W.val).trans_lt W.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL (W : JetKernelTreeFullSpace p Q) : ‖L W‖ ≤ 1 * ‖W‖ := by
    rw [one_mul]
    exact ENNReal.toReal_mono W.property.ne (hm W.val)
  exact ⟨L.mkContinuous 1 hL, fun _ => rfl⟩

/-- The signed action identity implies the signed fixed-trim identity on
the same lift. A weaker spatial norm makes the trim bounded in the proof.
Injectivity of the kernel inclusion recovers the identity at the original
output weights, where the normal reserve supplies absolute convergence. -/
theorem Item4Pencil.NormalReserve.hasSum_trimMarked_of_action
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    {P : Item4Pencil D} {L : Item4Lift D Qin Qout J} {R r : ℝ}
    (hL : P.NormalReserve L R r) (hr : r ≤ R)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (hκ : 0 < Qout.κ) (hb : 1 ≤ Qout.ρ) (hs : Qout.s = infraredScale D.shell (J + 1))
    {x : Item4EndpointCoordinates D.p Qin J} (hx : x ∈ ball 0 r)
    (v : Item4EndpointCoordinates D.p Qin J)
    (hSum : HasSum (fun i => L.marked i x v) (fderiv ℂ L.action x v)) :
    HasSum (fun i => L.trimMarked i x v) (fderiv ℂ L.remainder x v) := by
  obtain ⟨cap, hCap, hRem⟩ := D.fixedRem_exists_clm A hS hSh
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let κ' := min cap (Qout.κ / Real.sqrt 2)
  have hκ' : 0 < κ' := lt_min hCap (div_pos hκ hTwo)
  have hRate : Real.sqrt 2 * κ' ≤ Qout.κ := by
    rw [mul_comm]
    exact (le_div_iff₀ hTwo).mp (min_le_right _ _)
  have hRate' : κ' ≤ Qout.κ := by
    have h := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)) hκ'.le
    rw [one_mul] at h
    exact h.trans hRate
  let s := infraredScale D.shell (J + 1)
  let hpos : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Qplus : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ', Qout.ρ, s, Qout.rho_pos, hpos⟩
  let Qweak : JetKernelTreeNormParameters := ⟨κ', Qout.ρ, s, Qout.rho_pos, hpos⟩
  obtain ⟨I, hI⟩ := item4_fullChartInclusion Qout Qweak hs hRate' le_rfl
  obtain ⟨F, hF⟩ := item4_fullChartInclusion Qout Qplus hs hRate le_rfl
  obtain ⟨T, hT⟩ := hRem hκ' (min_le_left _ _) J hb
  let T' : JetKernelTreeFullSpace D.p Qplus →L[ℂ] JetKernelTreeFullSpace D.p Qweak := T
  let B := T'.comp F
  have hB (W : JetKernelTreeFullSpace D.p Qout) : (B W).val = D.rem (J + 1) W.val :=
    (hT (F W)).trans (congrArg (D.rem (J + 1)) (hF W))
  obtain ⟨hA, hR⟩ := hL.hasFDerivAt_ordinary hr hx
  obtain ⟨_, _, e, he, hE⟩ := hL
  have hEq : (fun y => I (L.remainder y)) =ᶠ[𝓝 x] fun y => B (L.action y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    apply Subtype.ext
    rw [hI, hB, (hE y hy).1, (hE y hy).2.1]
  have hA' : HasFDerivAt L.action (fderiv ℂ L.action x) x := by
    rw [hA.fderiv]
    exact hA
  have hR' : HasFDerivAt L.remainder (fderiv ℂ L.remainder x) x := by
    rw [hR.fderiv]
    exact hR
  have hp := (B.hasFDerivAt.comp x hA').congr_of_eventuallyEq hEq
  have hDeriv : I (fderiv ℂ L.remainder x v) = B (fderiv ℂ L.action x v) :=
    congrArg (fun L' => L' v) ((I.hasFDerivAt.comp x hR').unique hp)
  have hTerm (i : Item4MarkedIx D J) : I (L.trimMarked i x v) = B (L.marked i x v) := by
    have h := ((hE x hx).2.2.2 i).1 v
    apply Subtype.ext
    rw [hI, hB, h.1, h.2]
  have hpSum : HasSum (fun i => I (L.trimMarked i x v)) (I (fderiv ℂ L.remainder x v)) := by
    rw [hDeriv]
    exact (B.hasSum hSum).congr_fun hTerm
  have he' : Summable (fun i : Item4MarkedIx D J => e (.inr i) * ‖v‖) :=
    (he.comp_injective (i := Sum.inr) Sum.inr_injective).mul_right _
  have hTrim : Summable (fun i => ‖L.trimMarked i x v‖) := he'.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans
        ((hE x hx).2.2.2 i).2) (norm_nonneg v)))
  have heq := (I.hasSum hTrim.of_norm.hasSum).unique hpSum
  have hInj : Function.Injective I := fun W Z h =>
    Subtype.ext ((hI W).symm.trans ((congrArg Subtype.val h).trans (hI Z)))
  exact (hInj heq) ▸ hTrim.of_norm.hasSum

end TiltedIsing.Impl.RG.Packet3
