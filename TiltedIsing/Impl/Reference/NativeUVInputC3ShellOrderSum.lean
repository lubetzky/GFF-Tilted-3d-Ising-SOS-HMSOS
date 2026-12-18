-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAritySum
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum

/-! # Joint-order summation of the transported C.3 nonlinear shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The total incoming mass in the coupling and source fugacities controls
each nonlinear arity of the C.3 shell. The degree probes may depend on both
bare orders, with one probe for each selected degree. -/
theorem nativeUVC3TopShellArity_summedNorm_le
    (b : ℕ) (hb : 2 ≤ b)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q) :
    let Γ : ℝ := 1000 * (2 : ℝ)^h
    let V (r q : ℕ) := ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
      ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b
            (nativeUVTorusPotential L width hL hw) χ u.val α (j r q u)).variation
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * V r q) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) * N^b := by
  classical
  intro Γ V N
  let R r := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
  let Q q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
  let B r q := 2*(r+q)
  let mass := nativeUVC3TopSteinerInputMass L width hL hw top M h δ A
  let c := ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1))
  let W r q := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
    ∏ i, mass (e i) (s i) (f i).val
  have hi (r q : ℕ) : (b.factorial : ℝ≥0∞) * V r q ≤ c * W r q :=
    nativeUVC3TopShellArity_steinerNorm_le hb L width hL hw hL₁ top M h hM hv
      (U r q) (hU r q) (j r q) δ μ a A hδ hμ ha hreserve hη
  calc
    _ = ∑' r, ∑' q, (γ^r * ζ^q) * ((b.factorial : ℝ≥0∞) * V r q) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ ∑' r, ∑' q, (γ^r * ζ^q) * (c * W r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hi r q)
    _ = c * ∑' r, ∑' q, γ^r * ζ^q * W r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (referenceUV_shellArity_orderSum_le b B γ ζ mass)

end TiltedIsing.Impl.Reference
