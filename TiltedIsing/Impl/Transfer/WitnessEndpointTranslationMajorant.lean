-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteLiftSum
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Relative majorants for extra marked slots in the affine expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Summing the absolute endpoint row over its pivot produces an ordinary
relative row of the same integrated mass. This lets one keep exactly one
marked slot as the absolute tree root when controlling the higher powers
of the affine endpoint (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_relativeMajorant_of_absoluteRow
    {n : ℕ} (pivot : Fin n)
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (κ s : ℝ) :
    let X := Fin n → JetLeg × (ℤ × ℤ)
    let Y := {z : X // (z pivot).2 = 0}
    let E := witnessEndpoint_rootDisplacementEquiv pivot
    let W (z : X) := jetPositionWeight κ s (fun i => (z i).2)
    let A (z : X) := ‖K (fun i => (z i).1) (fun i => (z i).2)‖
    let M (z : X) := ∑' v : ℤ × ℤ, A (E ⟨v, (E.symm z).2⟩)
    Summable (fun z => W z * A z) →
    (∀ z, A z ≤ M z) ∧
    (∀ (z : X) (t : ℤ × ℤ), M (fun i => ((z i).1, (z i).2 + t)) = M z) ∧
    Summable (fun y : Y => W y.val * M y.val) ∧
    (∑' y : Y, W y.val * M y.val) = ∑' z, W z * A z := by
  intro X Y E W A M hmass
  have hW (v : ℤ × ℤ) (y : Y) : W (E ⟨v, y⟩) = W y.val := by
    simp only [W, E, witnessEndpoint_rootDisplacementEquiv, Equiv.coe_fn_mk,
      jetPositionWeight, jetPositionDiameter_translate]
  let F (y : Y) (v : ℤ × ℤ) := W y.val * A (E ⟨v, y⟩)
  let R : (Y × (ℤ × ℤ)) ≃ X := (Equiv.prodComm Y (ℤ × ℤ)).trans
    ((Equiv.sigmaEquivProd (ℤ × ℤ) Y).symm.trans E)
  have hF (p : Y × (ℤ × ℤ)) : F p.1 p.2 = W (R p) * A (R p) := by
    change W p.1.val * A (E ⟨p.2, p.1⟩) = W (E ⟨p.2, p.1⟩) * A (E ⟨p.2, p.1⟩)
    rw [hW]
  have hsumF : Summable (fun p : Y × (ℤ × ℤ) => F p.1 p.2) :=
    (R.summable_iff.mpr hmass).congr (fun p => (hF p).symm)
  have hslice (y : Y) : Summable (F y) := hsumF.prod_factor y
  have hA (y : Y) : Summable (fun v : ℤ × ℤ => A (E ⟨v, y⟩)) := by
    have h := (hslice y).mul_left (W y.val)⁻¹
    have hn : W y.val ≠ 0 := Real.exp_ne_zero _
    simpa only [F, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] using h
  have hpin (y : Y) : (E.symm y.val).2 = y := by
    apply Subtype.ext
    funext j
    simp only [E, witnessEndpoint_rootDisplacementEquiv, Equiv.coe_fn_symm_mk,
      y.property, sub_zero]
  have htranslate (z : X) (t : ℤ × ℤ) :
      (E.symm (fun i => ((z i).1, (z i).2 + t))).2 = (E.symm z).2 := by
    apply Subtype.ext
    funext i
    simp only [E, witnessEndpoint_rootDisplacementEquiv, Equiv.coe_fn_symm_mk,
      add_sub_add_right_eq_sub]
  have hread (y : Y) : (∑' v, F y v) = W y.val * M y.val := by
    simp only [F, M, hpin, tsum_mul_left]
  refine ⟨?_, fun z t => by simp only [M, htranslate z t], ?_, ?_⟩
  · intro z
    have h := (hA (E.symm z).2).le_tsum ((E.symm z).1) (fun _ _ => norm_nonneg _)
    have hz : (⟨(E.symm z).1, (E.symm z).2⟩ : Σ _ : ℤ × ℤ, Y) = E.symm z := by
      cases E.symm z
      rfl
    simpa only [hz, Equiv.apply_symm_apply, M] using h
  · have hnonneg : 0 ≤ (fun p : Y × (ℤ × ℤ) => F p.1 p.2) :=
      fun p => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    exact ((summable_prod_of_nonneg hnonneg).mp hsumF).2.congr hread
  · simp_rw [← hread]
    rw [← hsumF.tsum_prod]
    exact (tsum_congr hF).trans (R.tsum_eq (fun z => W z * A z))

end TiltedIsing.Impl.Transfer
