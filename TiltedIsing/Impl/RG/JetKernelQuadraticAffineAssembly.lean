-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticPinnedAssembly
import Mathlib.Tactic

/-! # The three genuine affine terms in quadratic subtraction
 The spatial moment and both input-jet sums
remain separate until the unpinned summation-by-parts identity.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The integrated directional affine term is exactly the sum of its
two spatial moments against the actual coordinate derivatives. -/
theorem JetKernel.FiniteAt.quadratic_affine_coordinate_sum
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg) (x : ℂ) :
    (∑' z : ℤ × ℤ, K.value 2 a ![0,z] *
      (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x) =
      ∑ e : Fin 2, (∑' z : ℤ × ℤ, K.value 2 a ![0,z] *
        (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) *
          (φ.jet (JetMultiIndex.unit e)).value x := by
  have hm (e : Fin 2) : Summable (fun z : ℤ × ℤ =>
      K.value 2 a ![0,z] * (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) := by
    convert (hK.quadratic_monomial_summable hκ hρ hs a (JetMultiIndex.unit e)).of_norm using 1
    ext z
    fin_cases e <;> simp [jetTaylorMonomial, JetMultiIndex.unit, jetMomentumCoordinate, Fin.prod_univ_two]
  have hd (z : ℤ × ℤ) : K.value 2 a ![0,z] *
      (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x =
      ∑ e : Fin 2, K.value 2 a ![0,z] *
        (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ) *
          (φ.jet (JetMultiIndex.unit e)).value x := by
    rw [φ.directional_coordinate_value]
    simp only [Fin.sum_univ_two]
    simp [JetLowFunction.jet_unit, jetMomentumCoordinate, rgIntegerDisplacement]
    ring
  simp_rw [hd]
  rw [Summable.tsum_finsetSum (fun e _ => (hm e).mul_right _)]
  simp only [tsum_mul_right]

/-- The original quadratic rows of total derivative order below two,
paired at a translated anchor. -/
@[expose] noncomputable def JetKernel.quadraticLowInputPairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ}
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i)) (x : ℂ) : ℂ :=
  ∑ b : Fin 2 → JetMultiIndex, if (∑ i, (b i).order) < 2 then
    ((φ 0).jet (b 0)).value x *
      ∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
        ((φ 1).jet (b 1)).value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) else 0

/-- The complete actual coefficient pairing removes precisely the mass
and the three affine contributions for each coordinate. -/
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
      K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
        jetTranslatedJetProduct φ m x z.val) =
    K.quadraticLowInputPairing α φ x -
      (∑' z : ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.zero)] ![0,z]) *
        (φ 0).value x * (φ 1).value x -
      ∑ e : Fin 2,
        ((∑' z : ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.zero)] ![0,z] *
            (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) *
          (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x +
        (∑' z : ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.unit e),(α 1,JetMultiIndex.zero)] ![0,z]) *
          ((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
        (∑' z : ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.unit e)] ![0,z]) *
          (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x) := by
  rw [hK.quadraticTrimCoefficient_pinned_rows hκ hρ hs α φ D k hd hR hchart x]
  have ha (b : Fin 2 → JetMultiIndex) : (fun i => (α i,b i)) = ![(α 0,b 0),(α 1,b 1)] := by
    funext i
    fin_cases i <;> rfl
  simp only [JetKernel.quadraticLowInputPairing, jetQuadratic_low_word_sum, ha,
    Matrix.cons_val_zero, Matrix.cons_val_one, JetLowFunction.jet_zero]
  have hz : JetMultiIndex.zero.order = 0 := rfl
  have hu (e : Fin 2) : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  norm_num only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hz, hu, ite_true, ite_false]
  rw [hK.quadratic_affine_coordinate_sum hκ hρ hs (φ 1)]
  simp only [Fin.sum_univ_two]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quadratic_affine_coordinate_sum`

```lean
theorem JetKernel.FiniteAt.quadratic_affine_coordinate_sum
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 {α : Fin 4} (φ : JetLowFunction R α) (a: Fin 2 → JetLeg) (x: ℂ):
 (∑' z: ℤ × ℤ, K.value 2 a ![0,z] *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x) =
 ∑ e: Fin 2, (∑' z: ℤ × ℤ, K.value 2 a ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)) *
 (φ.jet (JetMultiIndex.unit e)).value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_subtraction`

```lean
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 2 → Fin 4) (φ : (i: Fin 2) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 (∑ m: Fin 2 → JetMultiIndex, ∑' z: RGAnchoredPositionTuple 1,
 K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
 jetTranslatedJetProduct φ m x z.val) =
 K.quadraticLowInputPairing α φ x -
 (∑' z: ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.zero)] ![0,z]) *
 (φ 0).value x * (φ 1).value x -
 ∑ e: Fin 2,
 ((∑' z: ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.zero)] ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)) *
 (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x +
 (∑' z: ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.unit e),(α 1,JetMultiIndex.zero)] ![0,z]) *
 ((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
 (∑' z: ℤ × ℤ, K.value 2 ![(α 0,JetMultiIndex.zero),(α 1,JetMultiIndex.unit e)] ![0,z]) *
 (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
