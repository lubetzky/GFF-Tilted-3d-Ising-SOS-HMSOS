-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticFiniteJetAssembly
public import TiltedIsing.Impl.RG.JetKernelTaylorCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelTranslatedJetProduct
import Mathlib.Tactic

/-! # Full quadratic coefficient pairing before Taylor subtraction
 Every finite output derivative word is
retained, and every exchange uses an actual absolute sampling mass.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Pairing a literal quadratic coefficient with a genuine low function
is its input-position sum of sampled rows. Absolute convergence is
proved before exchanging the sums; both Taylor factorials are retained. -/
theorem jetQuadraticTaylorTerm_pairing_bounded
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (m : JetMultiIndex)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial z m‖))
    (F : ℤ × ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ y, ‖F y‖ ≤ M) :
    (∑' y : ℤ × ℤ, jetQuadraticTaylorTerm A D k m y * F y) =
      ∑' z : ℤ × ℤ, A z * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * F y := by
  let B := fun z => A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ)
  have hB : Summable (fun z => ‖B z‖) := by
    simpa only [B, norm_mul] using hA.mul_right ‖(Nat.factorial m.order : ℂ)‖
  have hj := jetTaylorSampling_joint_summable D k m.order hd B hB F
    M hM hF
  calc
    _ = ∑' y : ℤ × ℤ, ∑' z : ℤ × ℤ,
        B z * jetTaylorSampling D k m.order z y * F y := by
      simp only [jetQuadraticTaylorTerm, B, tsum_mul_right]
    _ = ∑' z : ℤ × ℤ, ∑' y : ℤ × ℤ,
        B z * jetTaylorSampling D k m.order z y * F y := by
      have hs : Summable (Function.uncurry (fun z y : ℤ × ℤ =>
          B z * jetTaylorSampling D k m.order z y * F y)) := hj.of_norm
      have he := hs.tsum_comm
      exact he
    _ = _ := by simp only [B, mul_assoc, tsum_mul_left]

/-- Pair the complete quadratic coefficient with an arbitrary bounded
family of output words. The result retains every input word and every
Taylor multi-index, including the mixed second coordinate derivative. -/
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pairing
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (F : (Fin 2 → JetMultiIndex) → (ℤ × ℤ) → ℂ)
    (M : (Fin 2 → JetMultiIndex) → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hF : ∀ a y, ‖F a y‖ ≤ M a) :
    (∑ a : Fin 2 → JetMultiIndex, ∑' y : ℤ × ℤ,
      K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) =
    ∑ b : Fin 2 → JetMultiIndex, if hb : (∑ i, (b i).order) < 2 then
      ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
        ∑' z : ℤ × ℤ, K.value 2 (fun i => (α i, b i)) ![0,z] *
          jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
            ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y *
              F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y
        else 0 else 0 := by
  let A := fun (b : Fin 2 → JetMultiIndex) (z : ℤ × ℤ) => K.value 2 (fun i => (α i, b i)) ![0,z]
  have hOut (a : Fin 2 → JetMultiIndex) : Summable (fun y : ℤ × ℤ =>
      K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) := by
    apply Summable.of_norm
    apply ((hK.quadraticTrimCoefficient_summable_norm hκ hρ hs D k hd (fun i => (α i, a i))).mul_right (M a)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF a y) (norm_nonneg _)
  have hTerm (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
      (hb : (∑ i, (b i).order) < 2) (hm : m.order = 2 - ∑ i, (b i).order) :
      Summable (fun y : ℤ × ℤ => jetQuadraticTaylorTerm (A b) D k m y *
        F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y) := by
    apply Summable.of_norm
    apply ((jetQuadraticTaylorTerm_summable_norm D k hd (A b) m
      (hK.quadratic_monomial_summable hκ hρ hs _ m)).mul_right
        (M (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)))).of_nonneg_of_le
          (fun _ => norm_nonneg _)
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _ y) (norm_nonneg _)
  calc
    _ = ∑' y : ℤ × ℤ, ∑ a : Fin 2 → JetMultiIndex,
        K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y :=
      (Summable.tsum_finsetSum (fun a _ => hOut a)).symm
    _ = ∑' y : ℤ × ℤ, ∑ b : Fin 2 → JetMultiIndex, if hb : (∑ i, (b i).order) < 2 then
        ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
          jetQuadraticTaylorTerm (A b) D k m y *
            F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y else 0 else 0 := by
      apply tsum_congr
      intro y
      exact K.quadraticTrimCoefficient_finite_jet_sum D k α y (fun a => F a y)
    _ = ∑ b : Fin 2 → JetMultiIndex, ∑' y : ℤ × ℤ, if hb : (∑ i, (b i).order) < 2 then
        ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
          jetQuadraticTaylorTerm (A b) D k m y *
            F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y else 0 else 0 := by
      apply Summable.tsum_finsetSum
      intro b _
      by_cases hb : (∑ i, (b i).order) < 2
      · simp only [dif_pos hb]
        apply summable_sum
        intro m _
        by_cases hm : m.order = 2 - ∑ i, (b i).order
        · simpa only [dif_pos hm] using hTerm b m hb hm
        · simp only [dif_neg hm]
          exact summable_zero
      · simp only [dif_neg hb]
        exact summable_zero
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : (∑ i, (b i).order) < 2
      · simp only [dif_pos hb]
        rw [Summable.tsum_finsetSum (fun m _ => by
          by_cases hm : m.order = 2 - ∑ i, (b i).order
          · simpa only [dif_pos hm] using hTerm b m hb hm
          · simp only [dif_neg hm]; exact summable_zero)]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m.order = 2 - ∑ i, (b i).order
        · simp only [dif_pos hm]
          exact jetQuadraticTaylorTerm_pairing_bounded D k hd (A b) m
            (hK.quadratic_monomial_summable hκ hρ hs _ m) _ (M _) (hM _) (hF _)
        · simp only [dif_neg hm, tsum_zero]
      · simp only [dif_neg hb, tsum_zero]

/-- Pair the complete quadratic coefficient with an arbitrary bounded
family of output words. The result retains every input word and every
Taylor multi-index, including the mixed second coordinate derivative. -/
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pairing_rows
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (F : (Fin 2 → JetMultiIndex) → (ℤ × ℤ) → ℂ)
    (M : (Fin 2 → JetMultiIndex) → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hF : ∀ a y, ‖F a y‖ ≤ M a) :
    (∑ a : Fin 2 → JetMultiIndex, ∑' y : ℤ × ℤ,
      K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) =
    ∑ b : Fin 2 → JetMultiIndex, if hb : (∑ i, (b i).order) < 2 then
      ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
        ∑' y : ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i, b i)) ![0,z]) D k m y *
          F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y
        else 0 else 0 := by
  let A := fun (b : Fin 2 → JetMultiIndex) (z : ℤ × ℤ) => K.value 2 (fun i => (α i, b i)) ![0,z]
  have hOut (a : Fin 2 → JetMultiIndex) : Summable (fun y : ℤ × ℤ =>
      K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) := by
    apply Summable.of_norm
    apply ((hK.quadraticTrimCoefficient_summable_norm hκ hρ hs D k hd (fun i => (α i, a i))).mul_right (M a)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF a y) (norm_nonneg _)
  have hTerm (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
      (hb : (∑ i, (b i).order) < 2) (hm : m.order = 2 - ∑ i, (b i).order) :
      Summable (fun y : ℤ × ℤ => jetQuadraticTaylorTerm (A b) D k m y *
        F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y) := by
    apply Summable.of_norm
    apply ((jetQuadraticTaylorTerm_summable_norm D k hd (A b) m
      (hK.quadratic_monomial_summable hκ hρ hs _ m)).mul_right
        (M (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)))).of_nonneg_of_le
          (fun _ => norm_nonneg _)
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _ y) (norm_nonneg _)
  calc
    _ = ∑' y : ℤ × ℤ, ∑ a : Fin 2 → JetMultiIndex,
        K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y :=
      (Summable.tsum_finsetSum (fun a _ => hOut a)).symm
    _ = ∑' y : ℤ × ℤ, ∑ b : Fin 2 → JetMultiIndex, if hb : (∑ i, (b i).order) < 2 then
        ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
          jetQuadraticTaylorTerm (A b) D k m y *
            F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y else 0 else 0 := by
      apply tsum_congr
      intro y
      exact K.quadraticTrimCoefficient_finite_jet_sum D k α y (fun a => F a y)
    _ = ∑ b : Fin 2 → JetMultiIndex, ∑' y : ℤ × ℤ, if hb : (∑ i, (b i).order) < 2 then
        ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
          jetQuadraticTaylorTerm (A b) D k m y *
            F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y else 0 else 0 := by
      apply Summable.tsum_finsetSum
      intro b _
      by_cases hb : (∑ i, (b i).order) < 2
      · simp only [dif_pos hb]
        apply summable_sum
        intro m _
        by_cases hm : m.order = 2 - ∑ i, (b i).order
        · simpa only [dif_pos hm] using hTerm b m hb hm
        · simp only [dif_neg hm]
          exact summable_zero
      · simp only [dif_neg hb]
        exact summable_zero
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : (∑ i, (b i).order) < 2
      · simp only [dif_pos hb]
        rw [Summable.tsum_finsetSum (fun m _ => by
          by_cases hm : m.order = 2 - ∑ i, (b i).order
          · simpa only [dif_pos hm] using hTerm b m hb hm
          · simp only [dif_neg hm]; exact summable_zero)]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m.order = 2 - ∑ i, (b i).order
        · simp only [dif_pos hm]
          rfl
        · simp only [dif_neg hm, tsum_zero]
      · simp only [dif_neg hb, tsum_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadraticTaylorTerm_pairing_bounded`

```lean
theorem jetQuadraticTaylorTerm_pairing_bounded
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: ℤ × ℤ → ℂ) (m: JetMultiIndex)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial z m‖))
 (F: ℤ × ℤ → ℂ) (M: ℝ) (hM: 0 ≤ M) (hF: ∀ y, ‖F y‖ ≤ M):
 (∑' y: ℤ × ℤ, jetQuadraticTaylorTerm A D k m y * F y) =
 ∑' z: ℤ × ℤ, A z * jetTaylorMonomial z m *
 (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y * F y
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTrimCoefficient_pairing`

```lean
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pairing
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 2 → Fin 4) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (F: (Fin 2 → JetMultiIndex) → (ℤ × ℤ) → ℂ)
 (M: (Fin 2 → JetMultiIndex) → ℝ) (hM: ∀ a, 0 ≤ M a)
 (hF: ∀ a y, ‖F a y‖ ≤ M a):
 (∑ a: Fin 2 → JetMultiIndex, ∑' y: ℤ × ℤ,
 K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) =
 ∑ b: Fin 2 → JetMultiIndex, if hb: (∑ i, (b i).order) < 2 then
 ∑ m: JetMultiIndex, if hm: m.order = 2 - ∑ i, (b i).order then
 ∑' z: ℤ × ℤ, K.value 2 (fun i => (α i, b i)) ![0,z] *
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y *
 F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y
 else 0 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTrimCoefficient_pairing_rows`

```lean
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pairing_rows
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 2 → Fin 4) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (F: (Fin 2 → JetMultiIndex) → (ℤ × ℤ) → ℂ)
 (M: (Fin 2 → JetMultiIndex) → ℝ) (hM: ∀ a, 0 ≤ M a)
 (hF: ∀ a y, ‖F a y‖ ≤ M a):
 (∑ a: Fin 2 → JetMultiIndex, ∑' y: ℤ × ℤ,
 K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a y) =
 ∑ b: Fin 2 → JetMultiIndex, if hb: (∑ i, (b i).order) < 2 then
 ∑ m: JetMultiIndex, if hm: m.order = 2 - ∑ i, (b i).order then
 ∑' y: ℤ × ℤ, jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i, b i)) ![0,z]) D k m y *
 F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) y
 else 0 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
