-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetDatum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import Mathlib.Tactic

/-! # Weighted output of a fixed marked branching datum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- An uncentered signed color datum has a finite full retained jet mass
with the source in the spatial weight. At zero extra displacement reserve
the centered input carrier supplies exactly the masses required by the
uncentered Wick estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.sourceAnchoredJetMass_le_of_inputs
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s 0 U N) :
    let B (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖sourceRGRawColorContraction g (r + 1) d U
          d.external u.1 u.2‖) / (d.external.factorial : ℝ)
    Summable B ∧ (∑' u, B u) ≤
      (1 / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => d.degree v + 2 - d.retained v)) : ℝ) *
          ((cΓ * s) ^ (d.pairs - r) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  intro B
  let K := sourceRGRawMaskedInput d.family d.mask U
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖K i α (fun j => x j + t)‖ = ‖K i α x‖ := by
    by_cases hm : d.mask i α
    · simpa [K, sourceRGRawMaskedInput, hm] using hInputs.ordinaryTranslation i hi α x t
    · simp [K, sourceRGRawMaskedInput, hm]
  have hOrd (i : Fin (r + 1)) (hi : i ≠ root) :
      let Y := {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
      let f (y : Y) := (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        (s ^ jetWordOrder (fun j => (y.val j).1) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
      Summable f ∧ ∑' y, f y ≤ N i := by
    intro Y f
    have he : f = fun y : Y => (s ^ 2)⁻¹ *
        ‖(s : ℂ) ^ jetWordOrder (fun j => (y.val j).1) *
          K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖ *
        jetPositionWeight κ s (fun j => (y.val j).2) := by
      funext y
      dsimp only [f]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos]
      ring
    rw [he]
    exact hInputs.ordinaryMass i hi
  have hMark :
      let f (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          (s ^ jetWordOrder (fun j => (y j).1) * ‖K root (fun j => (y j).1) (fun j => (y j).2)‖)
      Summable f ∧ ∑' y, f y ≤ N root := by
    intro f
    have he : f = fun y => jetPositionWeight (κ + 0 * Real.sqrt (Real.sqrt 2)) s
        (Fin.cons 0 (fun j => (y j).2)) *
        ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun j => (y j).1) *
          K root (fun j => (y j).1) (fun j => (y j).2)‖) := by
      funext y
      dsimp only [f, sourceAnchoredAreaWeight]
      rw [zero_mul, add_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos G.scale_pos]
      ring
    rw [he]
    exact hInputs.markedMass
  have h := sourceRGAlternatingDatum_sourceAnchored_jetTotal_le_of_shellControl
    (q := d.pairs) (n := d.external) G d.family
    (fun i => (d.length i).symm ▸ d.even i) K root pivot hK N hN hOrd hMark
  have hraw (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g (r + 1) d U d.external α x =
        jetKernelOneStepAlternatingContraction d.family g.value K α x := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction d.family g.value K) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
  have hcap : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
      fun v => d.degree v + 2 - d.retained v := funext d.capacity
  dsimp only [B]
  rw [← hcap]
  simp only [hraw]
  simpa only [pow_mul, Real.sq_sqrt (mul_nonneg G.gram_pos.le G.scale_pos.le)] using h

end TiltedIsing.Impl.RG
