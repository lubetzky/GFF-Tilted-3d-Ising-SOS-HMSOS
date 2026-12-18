-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarBranchReadout
import Mathlib.Tactic

/-! # The unary part of the literal centered planar order -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal

/-- Absolute summation over canonical contracted unary colours of the bulk input. -/
theorem SourceRGOrdinaryWickWordBudget.rawSelfColours_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0) (R : NNReal)
    (h : SourceRGOrdinaryWickWordBudget g input ρ s ζ R)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    Summable fun d : JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawColorContraction g 1 d.datum (fun _ => input 0) n α x := by
  classical
  let labels {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : JetLeg :=
    if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
  let sites {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : ℤ × ℤ :=
    if h : d.external = n then x (Fin.cast h i) else 0
  let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
    sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0
  let C := ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (n / 2)‖ *
    (s ^ jetWordOrder α / (n.factorial : ℝ))
  have hC : 0 < C := by
    have hN : 0 < ‖ζ⁻¹ ^ (n / 2)‖ := norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    dsimp only [C]
    positivity
  let row (d : JetKernelOneStepColorDatum 1) :=
    sourceRGRawColorContraction g 1 d (fun _ => input 0) n α x
  have hMass (d : JetKernelOneStepColorDatum 1) :
      ‖row d‖ ≤ C⁻¹ * mass d := by
    by_cases hd : d.external = n
    · subst n
      let f (u : SourceRGOutgoingWickIndex d) :=
        sourceRGOutgoingWickTerm g d (fun _ => input 0) α x u
      have hf : Summable (fun u => ‖f u‖) := h.1 d α x
      have hsigned := sourceRGRawColorContraction_hasSum_of_wickRows g d (fun _ => input 0) α x hf
      have he : mass d = C * (∑' u, ‖f u‖) := by
        let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
        let P := Equiv.Perm (Fin d.external)
        let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
        let e : (H × P × Z) ≃ SourceRGOutgoingWickIndex d :=
          { toFun := fun u => (u.2.1, u.2.2, u.1)
            invFun := fun u => (u.2.2, u.1, u.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have he' : (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖) = ∑' u, ‖f u‖ := by
          rw [← e.tsum_eq (fun u => ‖f u‖)]
          have hm := e.summable_iff.mpr hf
          change _ = ∑' u, ((fun u => ‖f u‖) ∘ e) u
          rw [hm.tsum_prod, tsum_fintype]
          apply Finset.sum_congr rfl
          intro v _
          rw [(hm.prod_factor v).tsum_prod, tsum_fintype]
          rfl
        have hlabels : labels d = α := by
          funext i
          change (if h : d.external = d.external then α (Fin.cast h i) else _) = α i
          rw [dite_eq_left rfl]
          rfl
        have hsites : sites d = x := by
          funext i
          change (if h : d.external = d.external then x (Fin.cast h i) else _) = x i
          rw [dite_eq_left rfl]
          rfl
        change sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0 = _
        rw [hlabels, hsites]
        unfold sourceRGOutgoingWickBasisMass
        simp only [coefficientRgSourceTaylorReadout_zero_order, Fintype.sum_unique, pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, norm_one, mul_one]
        change (_ * (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖)) = _
        rw [he']
      dsimp only [row]
      rw [he, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
      rw [← hsigned.tsum_eq]
      exact norm_tsum_le_tsum_norm hf
    · have hz' : sourceRGRawColorContraction g 1 d (fun _ => input 0) n α x = 0 := by
        unfold sourceRGRawColorContraction sourceRGRawSector
        exact dite_eq_right (Ne.symm hd)
      have hz : row d = 0 := by
        dsimp only [row]
        exact hz'
      rw [hz, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hC.le) (by unfold mass sourceRGOutgoingWickBasisMass; positivity)
  have hMassSum : Summable (fun d : JetKernelOneStepCanonicalSelfIndex => mass d.datum) :=
    (h.2 n α x).1
  have hNormSum : Summable (fun d : JetKernelOneStepCanonicalSelfIndex => ‖row d.datum‖) :=
    (hMassSum.mul_left C⁻¹).of_nonneg_of_le
      (fun d => norm_nonneg (row d.datum)) (fun d => hMass d.datum)
  exact hNormSum.of_norm

/-- At order zero the canonical contracted colours and the carry give the
difference of the two literal raw orders. -/
theorem sourcedPlanarSelf_eq_carry_add_of_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (n : ℕ)
    (B S : SourceRGRawKernel) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (z : ℂ) :
    let row (d : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction G 1 d.datum (fun _ => S) n α x
    let bulk (d : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction G 1 d.datum (fun _ => B) n α x
    let full (d : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction G 1 d.datum (fun _ => sourceRGRawAdd B S) n α x
    Summable bulk →
    Summable row →
    (∀ d, full d - bulk d = row d) →
    z * (Transfer.hmsosSampledShell_planarRawOrder G (sourceRGRawAdd B S) 0 n α x -
        Transfer.hmsosSampledShell_planarRawOrder G B 0 n α x) =
      z * S n α x + ∑' d, z * row d := by
  intro row bulk full hBulk hRow hDiff
  have hFull : Summable full :=
    (hRow.add hBulk).congr (fun d => by rw [← hDiff, sub_add_cancel])
  change z * ((B n α x + S n α x + ∑' d, full d) -
    (B n α x + ∑' d, bulk d)) = _
  rw [add_sub_add_comm, add_sub_cancel_left, ← hFull.tsum_sub hBulk,
    mul_add, ← tsum_mul_left]
  exact congrArg (z * S n α x + ·) (tsum_congr fun d => congrArg (z * ·) (hDiff d))

end TiltedIsing.Impl.RG

end
