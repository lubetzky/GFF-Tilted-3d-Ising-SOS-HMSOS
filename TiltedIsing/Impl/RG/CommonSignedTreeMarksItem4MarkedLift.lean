-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

/-! # The marked operator lift from an addresswise kernel bound -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_markedCLM_of_kernel_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (L : E →ₗ[ℂ] JetKernel p) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ v, (L v).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (m * ‖v‖)) :
    ∃ T : E →L[ℂ] JetKernelTreeFullSpace p Q, (∀ v, (T v).val = L v) ∧ ‖T‖ ≤ m := by
  let F : E →ₗ[ℂ] JetKernelTreeFullSpace p Q :=
    { toFun := fun v => ⟨L v, (h v).trans_lt ENNReal.ofReal_lt_top⟩
      map_add' := fun v w => Subtype.ext (L.map_add v w)
      map_smul' := fun c v => Subtype.ext (L.map_smul c v) }
  have hF (v : E) : ‖F v‖ ≤ m * ‖v‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h v)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hm (norm_nonneg _)))
  refine ⟨F.mkContinuous m hF, fun _ => rfl, ?_⟩
  exact F.mkContinuous_norm_le hm hF

private theorem item4_linearKernelBound_of_unitDirection
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (U V : E →ₗ[ℂ] JetKernel p) (m : ℝ)
    (h : ∀ v, ‖v‖ ≤ 1 →
      (U v).normAt Q.κ Q.ρ Q.s + (V v).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal m)
    (v : E) :
    (U v).normAt Q.κ Q.ρ Q.s + (V v).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (m * ‖v‖) := by
  by_cases hz : v = 0
  · subst v
    rw [map_zero, map_zero, norm_zero, mul_zero, ENNReal.ofReal_zero]
    change (JetKernel.zero p).normAt _ _ _ + (JetKernel.zero p).normAt _ _ _ ≤ _
    simp only [JetKernel.zero_normAt, add_zero, le_refl]
  have hn := norm_ne_zero_iff.mpr hz
  let c : ℂ := (‖v‖ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hcN : ‖c‖ = ‖v‖ := (Complex.norm_real _).trans (Real.norm_of_nonneg (norm_nonneg _))
  let u := c⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, hcN, inv_mul_cancel₀ hn]
  have he : c • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hscale (L : E →ₗ[ℂ] JetKernel p) :
      (L v).normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖v‖ * (L u).normAt Q.κ Q.ρ Q.s := by
    have hl : L v = (L u).smul c := (congrArg L he.symm).trans (L.map_smul c u)
    rw [hl, JetKernel.smul_normAt, hcN]
  rw [hscale U, hscale V, ← mul_add, mul_comm m, ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul_right (h u hu) _

/-- A uniform, summable addresswise bound for the signed kernels in a
unit direction yields the marked operator envelopes on the same ball. The
linear representatives keep the individual birth and suffix addresses. -/
theorem Item4Pencil.markedEnvelope_of_directionBound {D : KernelChart}
    {Qin Qout : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D) (r : ℝ) :
    let E := Item4EndpointCoordinates D.p Qin J
    let X := JetKernelTreeFullSpace D.p Qout
    ∀ e : Item4MarkedIx D J → ℝ,
      Summable e → (∀ a, 0 ≤ e a) →
      (∀ x ∈ ball (0 : E) r, ∀ a,
        ∃ U V : E →ₗ[ℂ] JetKernel D.p,
          (∀ v, U v = P.mark x v a ∧ V v = D.rem (J + 1) (P.mark x v a)) ∧
          ∀ v, ‖v‖ ≤ 1 →
            (U v).normAt Qout.κ Qout.ρ Qout.s + (V v).normAt Qout.κ Qout.ρ Qout.s ≤
              ENNReal.ofReal (e a)) →
      ∃ M N : Item4MarkedIx D J → E → E →L[ℂ] X,
        ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧
          ∀ x ∈ ball (0 : E) r, ∀ a,
            (∀ v, (M a x v).val = P.mark x v a ∧
              (N a x v).val = D.rem (J + 1) (P.mark x v a)) ∧
            ‖M a x‖ + ‖N a x‖ ≤ w a := by
  classical
  intro E X e he he₀ h
  have hCLM (a : Item4MarkedIx D J) (x : E) (hx : x ∈ ball 0 r) :
      ∃ M N : E →L[ℂ] X,
        (∀ v, (M v).val = P.mark x v a ∧ (N v).val = D.rem (J + 1) (P.mark x v a)) ∧
        ‖M‖ + ‖N‖ ≤ 2 * e a := by
    obtain ⟨U, V, hv, hunit⟩ := h x hx a
    have hnorm (v : E) := item4_linearKernelBound_of_unitDirection Qout U V (e a) hunit v
    obtain ⟨M, hM, hMn⟩ := item4_markedCLM_of_kernel_bound Qout U (e a) (he₀ a)
      (fun v => (le_add_of_nonneg_right (bot_le : 0 ≤ (V v).normAt Qout.κ Qout.ρ Qout.s)).trans (hnorm v))
    obtain ⟨N, hN, hNn⟩ := item4_markedCLM_of_kernel_bound Qout V (e a) (he₀ a)
      (fun v => (le_add_of_nonneg_left (bot_le : 0 ≤ (U v).normAt Qout.κ Qout.ρ Qout.s)).trans (hnorm v))
    exact ⟨M, N, fun v => ⟨(hM v).trans (hv v).1, (hN v).trans (hv v).2⟩,
      (add_le_add hMn hNn).trans_eq (by ring)⟩
  choose M N hv hn using hCLM
  refine ⟨fun a x => if hx : x ∈ ball 0 r then M a x hx else 0,
    fun a x => if hx : x ∈ ball 0 r then N a x hx else 0, fun a => 2 * e a, he.mul_left _, ?_⟩
  intro x hx a
  simpa only [dite_eq_left hx] using And.intro (hv a x hx) (hn a x hx)

end TiltedIsing.Impl.RG.Packet3
