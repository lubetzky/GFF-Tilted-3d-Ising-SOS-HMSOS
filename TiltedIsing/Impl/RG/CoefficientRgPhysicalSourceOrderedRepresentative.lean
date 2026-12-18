-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedRetainedTest
import Mathlib.Tactic

/-! # Restoring the contraction normalization in a centered representative -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A centered half-scale representative acts as the physical selected
contraction after restoring the removed area factor and the datum
factorial. This identity applies on each retained test for which the
representative is constructed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinear_retainedTest_eq_representative_of_hasSum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s c₁ cΓ b : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hs₁ : s ≤ 1) (hb : 0 ≤ b) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (U : Fin (r + 1) → SourceRGRawKernel) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (α : Fin d.external → JetLeg)
    (test : (Fin d.external → ℤ × ℤ) → ℂ) {B : ℝ}
    (htest : ∀ x, ‖test x‖ ≤ B) (W : (Fin d.external → ℤ × ℤ) → ℂ) :
    let a := d.family
    let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let i := (a.words root).get (order 0)
    let l := (a.words root).get (order 1)
    let center (v : V) := sourceRGMarkedOccurrenceAssignment v i l 0
    let jet (v : V) (j : Fin d.external) := (v (sourceRetainedBlock d.pairs d.external j)).1
    let sites (v : V) (j : Fin d.external) := (v (sourceRetainedBlock d.pairs d.external j)).2
    let K := sourceRGRawMaskedInput a d.mask (sourceRGOrderedMarkedChildren d root order U)
    let L := sourceRGRawLocalizedBilinearInput d root order U
    let T (v : V) :=
      renormalizedVertexCumulant (q := d.pairs) (n := d.external) a (fun i j =>
        g.value (v (sourceBlackBlock d.pairs d.external i))
          (v (sourceWhiteBlock d.pairs d.external j))) * test (sites v)
    let coeff (v : V) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K v
    HasSum (fun x => W x * test x)
        (∑' v : {v : V // jet v = α}, coeff v.val * (T v.val - T (center v.val))) →
      (∑' x, jetKernelOneStepNormalizedContraction a g.value L α x * test x) =
        jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a * (s : ℂ) ^ 2 * ∑' x, W x * test x := by
  intro a V i l center jet sites K L T coeff hW
  let raw (v : {v : V // jet v = α}) :=
    jetKernelOneStepInputProduct a K v.val * (T v.val - T (center v.val))
  have h := (d.localizedBilinear_retainedTest_of_shellControl
    g G hs₁ hb root order pivot U hU α test htest).2
  change HasSum _ (jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a * ∑' v, raw v) at h
  rw [h.tsum_eq, hW.tsum_eq]
  have hscalar (v : {v : V // jet v = α}) :
      coeff v.val * (T v.val - T (center v.val)) = ((s : ℂ) ^ 2)⁻¹ * raw v := by
    simp only [coeff, raw, Complex.ofReal_inv, Complex.ofReal_pow, mul_assoc]
  simp_rw [hscalar]
  rw [tsum_mul_left]
  have hs : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G.scale_pos.ne')
  rw [mul_assoc (jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a),
    ← mul_assoc ((s : ℂ) ^ 2), mul_inv_cancel₀ hs, one_mul]

/-- At the source, the two marked position moves commute. This identifies
the black–white order in the localized word with the contracted-first
order of the one-retained sampling calculation. Their jet labels agree. -/
theorem sourceRGMarkedOccurrenceAssignment_zero_swap
    {m : ℕ} (v : Fin m → JetLeg × (ℤ × ℤ)) {i l : Fin m} (hil : i ≠ l) :
    sourceRGMarkedOccurrenceAssignment v i l 0 =
      sourceRGMarkedOccurrenceAssignment v l i 0 := by
  simp only [sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, Option.elim_some,
    Pi.zero_apply, Function.update_of_ne hil, Function.update_of_ne hil.symm]
  exact Function.update_comm hil ((v i).1, 0) ((v l).1, 0) v

end TiltedIsing.Impl.RG
