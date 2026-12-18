-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelTaylorFiniteSampling
public import TiltedIsing.Impl.RG.JetKernelQuadraticSubtraction
import Mathlib.Tactic

/-! # Assembly of the actual quadratic sampled coordinate rows
 The finite coordinate sum is moved through
both position sums only after joint absolute convergence has been proved.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The norm of the actual input-position pairing is summable from the
input monomial mass and the uniform absolute sampling-row mass. -/
theorem jetQuadraticTaylorTerm_input_pairing_summable_norm
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (m : JetMultiIndex)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial z m‖))
    (F : ℤ × ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ y, ‖F y‖ ≤ M) :
    Summable (fun z : ℤ × ℤ => ‖A z * jetTaylorMonomial z m *
      (Nat.factorial m.order : ℂ) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F y‖) := by
  let B := fun z => A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ)
  have hB : Summable (fun z => ‖B z‖) := by
    simpa only [B, norm_mul] using hA.mul_right ‖(Nat.factorial m.order : ℂ)‖
  have hh := jetTaylorSampling_joint_summable D k m.order hd B hB F M hM hF
  have ht := jetOrdered_norm_tsum_summable
    (fun y z => B z * jetTaylorSampling D k m.order z y * F y) hh.prod_symm
  simpa only [B, mul_assoc, tsum_mul_left] using ht

/-- The complete coordinate multi-index sum is the literal sampled
coordinate Taylor row on its input index. -/
theorem JetKernel.FiniteAt.quadraticTaylor_coordinate_assembly
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = r then
      ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
        (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
    ∑' z : ℤ × ℤ, K.value 2 a ![0,z] *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k r z y *
        ∑ m : JetMultiIndex, if m.order = r then
          jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
            (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0 := by
  let A := fun z : ℤ × ℤ => K.value 2 a ![0,z]
  let F := fun (m : JetMultiIndex) (y : ℤ × ℤ) =>
    (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
  let M := fun m : JetMultiIndex => ∫ q, ‖(φ.jet m).density q‖ ∂(φ.jet m).spectralMeasure
  have hM (m) : 0 ≤ M m := integral_nonneg (fun _ => norm_nonneg _)
  have hF (m) (y) : ‖F m y‖ ≤ M m := (φ.jet m).norm_value_le _
  have hterm (m : JetMultiIndex) : Summable (fun z : ℤ × ℤ =>
      A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F m y) :=
    (jetQuadraticTaylorTerm_input_pairing_summable_norm D k hd A m
      (hK.quadratic_monomial_summable hκ hρ hs a m) (F m) (M m) (hM m) (hF m)).of_norm
  calc
    _ = ∑ m : JetMultiIndex, if m.order = r then
        ∑' z : ℤ × ℤ, A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F m y else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      split_ifs
      · exact jetQuadraticTaylorTerm_pairing_bounded D k hd A m
          (hK.quadratic_monomial_summable hκ hρ hs a m) (F m) (M m) (hM m) (hF m)
      · rfl
    _ = ∑' z : ℤ × ℤ, ∑ m : JetMultiIndex, if m.order = r then
        A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F m y else 0 := by
      symm
      convert Summable.tsum_finsetSum (s := Finset.univ)
        (f := fun (m : JetMultiIndex) (z : ℤ × ℤ) => if m.order = r then
          A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
            ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F m y else 0)
        (fun (m : JetMultiIndex) _ => by
        by_cases hm : m.order = r
        · simpa only [if_pos hm] using hterm m
        · simp only [if_neg hm]; exact summable_zero) using 1
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
    _ = _ := by
      apply tsum_congr
      intro z
      have he := φ.taylorSampling_finite_jet_sum D k r hd z x
      rw [← he]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadraticTaylorTerm_input_pairing_summable_norm`

```lean
theorem jetQuadraticTaylorTerm_input_pairing_summable_norm
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: ℤ × ℤ → ℂ) (m: JetMultiIndex)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial z m‖))
 (F: ℤ × ℤ → ℂ) (M: ℝ) (hM: 0 ≤ M) (hF: ∀ y, ‖F y‖ ≤ M):
 Summable (fun z: ℤ × ℤ => ‖A z * jetTaylorMonomial z m *
 (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y * F y‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTaylor_coordinate_assembly`

```lean
theorem JetKernel.FiniteAt.quadraticTaylor_coordinate_assembly
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 {α : Fin 4} (φ : JetLowFunction R α) (a: Fin 2 → JetLeg)
 (D: InfraredShellData) (k r: ℕ) (hd: JetSamplingKernel.Valid D k) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = r then
 ∑' y: ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 a ![0,z]) D k m y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
 ∑' z: ℤ × ℤ, K.value 2 a ![0,z] *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k r z y *
 ∑ m: JetMultiIndex, if m.order = r then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
