-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchingLocalCount
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCompleteBlock
import Mathlib.Tactic

/-! # The complete-degree local branching block with the input -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- The canonical retained choices for the local bilinear readout. -/
@[expose] noncomputable def sourceRGRawLocalRetained {r : ℕ}
    (d : Fin (r + 1) → ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (sourceRGBilinearOutgoingRetained d).filter (fun e => ∑ i, e i = 2)

/-- Inserting the ordinary kernel in every unmarked slot turns the
ordinary child factors into its actual complete-degree masses. The local
readout on each fiber keeps the arity factorial and the inverse field
ratio (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBranchingLocalComplete_le_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (U : SourceRGRawKernel)
    {r : ℕ} (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (heven : ∀ i, Even (d i + 2)) (ζ : ℂ) (w w' : Fin 2) :
    let M := sourceRGChildMassTerm True (0 : Fin (d root + 2)) κ s 0 U
    Summable M →
    let P := ((ρ * Real.sqrt s) ^ (d root + 2) / ((d root + 2).factorial : ℝ)) * ∑' y, M y
    let E := sourceRGRawLocalRetained d
    let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
    let Data := Σ e : E, Σ S : Sel e, JetKernelOneStepColorFiber d e.val S
    let α : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    let T (v : Data × (Fin 2 → ℤ × ℤ)) :=
      ((r + 1).factorial : ℂ)⁻¹ * (ζ⁻¹ * sourceRGRawColorContraction g (r + 1)
        (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d v.1.1.val v.1.2.1 v.1.2.2)
        (Function.update (fun _ => V.value) root U) 2 α v.2)
    Summable (fun v => ‖T v‖) ∧
      (∑' v, ‖T v‖) ≤ (s / ρ ^ 2) *
        jetKernelOneStepCountedBranching (fun i => d i + 2)
          (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
        ∏ i, (if i = root then P else V.oneStepInputDegreeMass κ ρ s (d i + 2)) := by
  intro M hM P E Sel Data α T
  let K := Function.update (fun _ : Fin (r + 1) => V.value) root U
  let F (i : Fin (r + 1)) :=
    sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s 0 (K i)
  have htrans i (hi : i ≠ root) a x t : ‖K i (d i + 2) a (fun f => x f + t)‖ =
      ‖K i (d i + 2) a x‖ := by
    rw [show K i = V.value from Function.update_of_ne hi ..]
    exact V.norm_translate _ a x t
  have hF i : Summable (F i) := by
    by_cases hi : i = root
    · subst i
      simpa only [F, K, Function.update_self, eq_self] using hM
    · simpa only [F, K, Function.update_of_ne hi, hi] using
        (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ G.scale_pos 0 (d i) 0).1
  have hmass i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      ∑' y, F i y = if i = root then P else V.oneStepInputDegreeMass κ ρ s (d i + 2) := by
    by_cases hi : i = root
    · subst i
      simp only [F, K, Function.update_self, eq_self, ite_true, P, M]
    · simpa only [F, K, Function.update_of_ne hi, hi, ite_false, mul_pow] using
        sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ G.scale_pos 0 (d i) (heven i) 0
  let q (e : Fin (r + 1) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  have hE e (he : e ∈ E) : (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 ∧
      (∑ i, (d i + 2)) = 2 * q e + 2 ∧ r ≤ q e := by
    obtain ⟨hret, h₂⟩ := Finset.mem_filter.mp he
    obtain ⟨hle, hretEq, htot, hq⟩ := sourceRGBilinearOutgoingRetained_spec heven hret
    refine ⟨hle, h₂, ?_, hq⟩
    dsimp only [q]
    omega
  obtain ⟨hrow, hblock⟩ := sourceRGRawBranchingLocalBlock_le_of_completeDegreeMass
    G hρ d root (fun _ => 0) K htrans ζ w w' E q hE hF
  have hrows (v : Data) : Summable (fun x => ‖T (v, x)‖) := hrow v.1 v.2.1 v.2.2
  have hsum : Summable (fun v : Data × (Fin 2 → ℤ × ℤ) => ‖T v‖) :=
    (summable_prod_of_nonneg fun v => norm_nonneg (T v)).mpr ⟨hrows, Summable.of_finite⟩
  refine ⟨hsum, ?_⟩
  rw [Summable.tsum_prod hsum, tsum_fintype]
  change (∑ v : Data, ∑' x, ‖T (v, x)‖) ≤ _
  simp_rw [Data, Fintype.sum_sigma]
  simpa only [hmass, F, K, T] using hblock

end TiltedIsing.Impl.RG
