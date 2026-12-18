-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceTestInputs
import Mathlib.Tactic

/-! # The centered mass controls the tested pairing summed over labels -/

public section

namespace TiltedIsing.Impl.RG

/-- The anchored centered mass pays for summing the tested Wick
coefficient first over positions, then over labels. The retained
jet powers stay in the label sum. The external factorial and the
two-dimensional area normalization are displayed explicitly
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredColor_fourierNorm_le_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (i l : Fin (d.family.words root).length) (k : Fin d.external → ℂ)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (h : Summable (sourceRGCenteredColorMass g κ s d root i l k U)) :
    let n := d.pairs + d.pairs + d.external
    let z (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := fun j => (α j, x j)
    let T (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
      let w := sourceRGMarkedOccurrenceAssignment (z α x) ((d.family.words root).get i)
        ((d.family.words root).get l) 0
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (w ∘ sourceRetainedBlock d.pairs d.external) k : ℂ)) *
        sourceRGCenteredColorTerm g d root i l k U (z α x)
    let W (α : Fin n → JetLeg) :=
      s ^ jetWordOrder (α ∘ sourceRetainedBlock d.pairs d.external)
    (∀ α, Summable fun x => ‖T α x‖) ∧
    (Summable fun α => W α * ‖∑' x, T α x‖) ∧
    (∑' α, W α * ‖∑' x, T α x‖) ≤
      (s ^ 2 * (d.external.factorial : ℝ)) * ∑' v, sourceRGCenteredColorMass g κ s d root i l k U v := by
  intro n z T W
  let A := Fin n → JetLeg
  let X := Fin n → ℤ × ℤ
  let M := sourceRGCenteredColorMass g κ s d root i l k U
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => ℤ × ℤ)).symm
  have he (α : A) (x : X) : e (α, x) = z α x := rfl
  let c := s ^ 2 * (d.external.factorial : ℝ)
  have hp : Summable (M ∘ e) := e.summable_iff.mpr h
  have hpos (α : A) : 0 < W α := pow_pos hs _
  have hW (x : Fin d.external → ℤ × ℤ) :
      1 ≤ s ^ 2 * sourceAnchoredAreaWeight κ s 0 x := by
    unfold sourceAnchoredAreaWeight jetPositionWeight
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hle (α : A) (x : X) : W α * ‖T α x‖ ≤ c * (M ∘ e) (α, x) := by
    let f := sourceRGCenteredColorTerm g d root i l k U (z α x)
    let y : Fin d.external → ℤ × ℤ := x ∘ sourceRetainedBlock d.pairs d.external
    have hnorm : ‖T α x‖ = ‖f‖ := by
      unfold T f
      simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hm : (M ∘ e) (α, x) =
        sourceAnchoredAreaWeight κ s 0 y * W α *
          (‖f‖ / (d.external.factorial : ℝ)) := by
      change M (e (α, x)) = _
      rw [he]
      rfl
    rw [hnorm, hm]
    calc
      W α * ‖f‖ = (W α * ‖f‖) * 1 := (mul_one _).symm
      _ ≤ (W α * ‖f‖) * (s ^ 2 * sourceAnchoredAreaWeight κ s 0 y) :=
        mul_le_mul_of_nonneg_left (hW y) (mul_nonneg (hpos α).le (norm_nonneg _))
      _ = _ := by
        dsimp only [c]
        have hf : (d.external.factorial : ℝ) ≠ 0 := by positivity
        field_simp
  have hnorm (α : A) : Summable fun x : X => ‖T α x‖ := by
    have hsum := ((hp.prod_factor α).mul_left c).of_nonneg_of_le
      (fun x : X => mul_nonneg (hpos α).le (norm_nonneg (T α x))) (hle α)
    simpa only [← mul_assoc, inv_mul_cancel₀ (hpos α).ne', one_mul] using
      hsum.mul_left (W α)⁻¹
  have hbound (α : A) : W α * ‖∑' x, T α x‖ ≤ c * ∑' x : X, (M ∘ e) (α, x) := by
    calc
      _ ≤ W α * ∑' x, ‖T α x‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm α)) (hpos α).le
      _ = ∑' x, W α * ‖T α x‖ := tsum_mul_left.symm
      _ ≤ ∑' x : X, c * (M ∘ e) (α, x) :=
        ((hnorm α).mul_left (W α)).tsum_le_tsum (hle α) ((hp.prod_factor α).mul_left c)
      _ = _ := tsum_mul_left
  have hsum : Summable fun α : A => W α * ‖∑' x, T α x‖ :=
    (hp.prod.mul_left c).of_nonneg_of_le
      (fun α => mul_nonneg (hpos α).le (norm_nonneg _)) hbound
  refine ⟨hnorm, hsum, (hsum.tsum_le_tsum hbound (hp.prod.mul_left c)).trans_eq ?_⟩
  rw [tsum_mul_left, ← hp.tsum_prod]
  exact congrArg (fun m : ℝ => c * m) (e.tsum_eq M)

end TiltedIsing.Impl.RG
