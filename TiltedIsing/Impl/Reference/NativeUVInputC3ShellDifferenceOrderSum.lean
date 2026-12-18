-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityDifferenceNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum

/-! # Positive-order summation of the transported C.3 shell cutoff difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The actual cutoff difference at one nonlinear arity, summed
at all coupling and source orders. -/
theorem nativeUVC3TopShellArityDifference_summedNorm_le
    (b : ℕ) (hb : 2 ≤ b) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q) :
    let v := nativeUVTorusPotential L width hL hw
    let Γ := 1000 * (2 : ℝ)^h
    let V (r q : ℕ) :=
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3TopShellArityCoefficient (r := r) L hL top' M' ((h : ℤ)-1) h b v χ u.val α (j r q u) -
             nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b v χ u.val α (j r q u)).variation)
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      (nativeUVC3TopSteinerInputMass L width hL hw top' M' h δ A r q f +
       nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f)
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * V r q) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) * ((b : ℝ≥0∞) * (D * N^(b-1))) := by
  classical
  intro v Γ V N D
  let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
  let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
  let B := fun r q => 2*(r+q)
  let W (r q f : ℕ) := nativeUVC3TopSteinerInputMass L width hL hw top' M' h δ A r q f +
    nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f
  let D₀ := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A
  let Γ₁ := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1))
  let G (r q : ℕ) := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
    referenceUV_markedAllocationProduct (fun i => W (e i) (s i) (f i).val)
      (fun i => D₀ (e i) (s i) (f i).val)
  have hi (r q : ℕ) : (b.factorial : ℝ≥0∞) * V r q ≤ Γ₁ * G r q :=
    nativeUVC3TopShellArityDifference_steinerNorm_le hb L width hL hw hL₁
      top top' M M' h hM hcut hv (U r q) (hU r q) (j r q) δ μ a A hδ hμ ha hreserve hμbound
  calc
    _ = ∑' r, ∑' q, (γ^r * ζ^q) * ((b.factorial : ℝ≥0∞) * V r q) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ ∑' r, ∑' q, (γ^r * ζ^q) * (Γ₁ * G r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hi r q)
    _ = Γ₁ * ∑' r, ∑' q, γ^r * ζ^q * G r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (referenceUV_shellArity_markedOrderSum_le b B γ ζ W D₀)

end TiltedIsing.Impl.Reference
