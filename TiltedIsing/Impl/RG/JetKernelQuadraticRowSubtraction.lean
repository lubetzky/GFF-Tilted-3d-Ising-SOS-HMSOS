-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticSampledAssembly
import Mathlib.Tactic

/-! # Subtraction for each admitted quadratic input derivative word
 Coordinate jets are assembled into the actual
sampled Taylor identity, retaining both differentiated input legs.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The first-order output rows remove exactly the original input row's
constant value at the freely translated anchor. -/
theorem JetKernel.FiniteAt.quadraticTaylor_first_coordinate_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 1 then
      ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
        (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0,z] * φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0,z]) * φ.value x := by
  rw [hK.quadraticTaylor_coordinate_assembly hκ hρ hs φ a D k 1 hd x]
  simp_rw [φ.taylor_jet_sum_one]
  exact hK.quadratic_sampled_first_subtraction hκ.le hρ hs φ a D k hd hR hchart x

/-- The second-order output rows remove the original constant and its
actual spatial affine term, with the mixed derivative factor retained. -/
theorem JetKernel.FiniteAt.quadraticTaylor_second_coordinate_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 2 then
      ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
        (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0,z] * φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0,z]) * φ.value x -
        ∑' z : ℤ × ℤ, K.value 2 a ![0,z] *
          (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x := by
  rw [hK.quadraticTaylor_coordinate_assembly hκ hρ hs φ a D k 2 hd x]
  simp_rw [φ.taylor_jet_sum_two]
  exact hK.quadratic_sampled_second_subtraction hκ hρ hs φ a D k hd hR hchart x

/-- The genuine two-field product for an output derivative word has
the unchanged first input jet and the sum of the second input jet with
the Taylor derivative. -/
theorem jetTranslatedJetProduct_quadratic_output
    {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (h : (b 1).order + m.order ≤ 2)
    (x : ℂ) (y : ℤ × ℤ) :
    jetTranslatedJetProduct φ (jetQuadraticOutputWord b m h) x ![0,y] =
      ((φ 0).jet (b 0)).value x *
        (((φ 1).jet (b 1)).jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  rw [JetLowFunction.jet_jet_add_of_order_le]
  simp only [jetTranslatedJetProduct, jetQuadraticOutputWord, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero,
    Int.cast_zero]
  have hz : x + (⟨0,0⟩ : ℂ) = x := by change x + 0 = x; exact add_zero x
  rw [hz]

/-- Exact subtraction for each admitted input derivative word. The
constant term includes both input jets; only the zero-order input row
also removes a spatial affine term. -/
theorem JetKernel.FiniteAt.quadraticTaylor_input_word_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i))
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
      ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i,b i)) ![0,z]) D k m y *
        jetTranslatedJetProduct φ (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) x ![0,y]
      else 0) =
      ((φ 0).jet (b 0)).value x *
        ((∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
            ((φ 1).jet (b 1)).value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
          (∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z]) * ((φ 1).jet (b 1)).value x -
          (if (∑ i, (b i).order) = 0 then
            ∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
              (((φ 1).jet (b 1)).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x else 0)) := by
  have hfactor :
      (∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
        ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i,b i)) ![0,z]) D k m y *
          jetTranslatedJetProduct φ (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) x ![0,y] else 0) =
      ((φ 0).jet (b 0)).value x *
        ∑ m : JetMultiIndex, if m.order = 2 - ∑ i, (b i).order then
          ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i,b i)) ![0,z]) D k m y *
            (((φ 1).jet (b 1)).jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.order = 2 - ∑ i, (b i).order
    · simp only [dif_pos hm, if_pos hm, jetTranslatedJetProduct_quadratic_output]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro y
      ring
    · simp only [dif_neg hm, if_neg hm, mul_zero]
  rw [hfactor]
  congr 1
  by_cases hz : (∑ i, (b i).order) = 0
  · simp only [hz, Nat.sub_zero, if_pos rfl, ite_true]
    exact hK.quadraticTaylor_second_coordinate_subtraction hκ hρ hs
      ((φ 1).jet (b 1)) (fun i => (α i,b i)) D k hd hR hchart x
  · have h1 : (∑ i, (b i).order) = 1 := by omega
    simp only [h1, Nat.reduceSub, if_neg (by decide : (1 : ℕ) ≠ 0), sub_zero]
    exact hK.quadraticTaylor_first_coordinate_subtraction hκ hρ hs
      ((φ 1).jet (b 1)) (fun i => (α i,b i)) D k hd hR hchart x

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quadraticTaylor_first_coordinate_subtraction`

```lean
theorem JetKernel.FiniteAt.quadraticTaylor_first_coordinate_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 {α : Fin 4} (φ : JetLowFunction R α) (a: Fin 2 → JetLeg)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 1 then
 ∑' y: ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
 (∑' z: ℤ × ℤ, K.value 2 a ![0,z] * φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
 (∑' z: ℤ × ℤ, K.value 2 a ![0,z]) * φ.value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTaylor_second_coordinate_subtraction`

```lean
theorem JetKernel.FiniteAt.quadraticTaylor_second_coordinate_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 {α : Fin 4} (φ : JetLowFunction R α) (a: Fin 2 → JetLeg)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 2 then
 ∑' y: ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
 (∑' z: ℤ × ℤ, K.value 2 a ![0,z] * φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
 (∑' z: ℤ × ℤ, K.value 2 a ![0,z]) * φ.value x -
 ∑' z: ℤ × ℤ, K.value 2 a ![0,z] *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTranslatedJetProduct_quadratic_output`

```lean
theorem jetTranslatedJetProduct_quadratic_output
 {R: ℝ} {α : Fin 2 → Fin 4} (φ : (i: Fin 2) → JetLowFunction R (α i))
 (b: Fin 2 → JetMultiIndex) (m: JetMultiIndex) (h: (b 1).order + m.order ≤ 2)
 (x: ℂ) (y: ℤ × ℤ):
 jetTranslatedJetProduct φ (jetQuadraticOutputWord b m h) x ![0,y] =
 ((φ 0).jet (b 0)).value x *
 (((φ 1).jet (b 1)).jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTaylor_input_word_subtraction`

```lean
theorem JetKernel.FiniteAt.quadraticTaylor_input_word_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 2 → Fin 4) (φ : (i: Fin 2) → JetLowFunction R (α i))
 (b: Fin 2 → JetMultiIndex) (hb: (∑ i, (b i).order) < 2)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 (∑ m: JetMultiIndex, if hm: m.order = 2 - ∑ i, (b i).order then
 ∑' y: ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i,b i)) ![0,z]) D k m y *
 jetTranslatedJetProduct φ (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) x ![0,y]
 else 0) =
 ((φ 0).jet (b 0)).value x *
 ((∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
 ((φ 1).jet (b 1)).value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
 (∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z]) * ((φ 1).jet (b 1)).value x -
 (if (∑ i, (b i).order) = 0 then
 ∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
 (((φ 1).jet (b 1)).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x else 0))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
