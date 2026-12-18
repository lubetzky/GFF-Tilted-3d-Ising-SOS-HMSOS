-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
public import TiltedIsing.Impl.RG.JetKernelOneStepColorSelfFamilySum
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalComparison
public import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Canonical contracted one-input data

 A complete input has `f+2` fields and `c+2` are
contracted. The retained occurrences are selected in their original order.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Canonical one-input indices; two contracted fields are compulsory. -/
@[expose] noncomputable def JetKernelOneStepCanonicalSelfIndex :=
  Σ f : ℕ, Σ c : {c // c ∈ Finset.range (f + 1)},
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
      JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S

/-- The actual canonical datum of a contracted one-input index. -/
@[expose] noncomputable def JetKernelOneStepCanonicalSelfIndex.datum
    (z : JetKernelOneStepCanonicalSelfIndex) : JetKernelOneStepColorDatum 1 :=
  jetKernelOneStepDatumOfFiber (by omega) (fun _ => z.1)
    (fun _ => z.1 - z.2.1.val) z.2.2.1 z.2.2.2

/-- The canonical self index excludes the identity/carry datum by
its actual occurrence count, without an operator-norm assumption. -/
theorem JetKernelOneStepCanonicalSelfIndex.pairs_pos
    (z : JetKernelOneStepCanonicalSelfIndex) : 0 < z.datum.pairs := by
  have ht := z.datum.total_degree
  have he := z.datum.external_eq
  simp only [Fin.sum_univ_one] at ht he
  have hc := Finset.mem_range.mp z.2.1.property
  change z.1 + 2 = z.datum.pairs + z.datum.pairs + z.datum.external at ht
  change z.datum.external = z.1 - z.2.1.val at he
  omega

/-- The actual contracted one-input operator on the jet carrier. -/
@[expose] noncomputable def JetKernel.oneStepCanonicalSelf
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (V : JetKernel p) : JetKernel p :=
  JetKernel.oneStepColorContraction g 1 z.datum (fun _ => V)

/-- The scalar one acts identically on the full algebraic carrier. -/
theorem JetKernel.oneStep_smul_one {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) : V.smul 1 = V := by
  cases V
  simp only [JetKernel.smul, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The full contracted one-input primitive sum for the actual masked
coefficients, including convergence and the exact `4 Cs τ²` constant. -/
theorem jetKernelOneStep_canonical_self_norm
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : JetKernelOneStepPairingData p) (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    let data := fun (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
      (b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) =>
        (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c.val) S b).unitData
          g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl (fun _ => V) (fun _ => hV)
          (fun _ => (((ρ ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ))
    Summable (fun f => ∑ c, ∑ S, ∑ b,
      (data f c S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
    (∑' f, ∑ c, ∑ S, ∑ b,
      (data f c S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * (V.normAt κ ρ s).toReal := by
  dsimp only
  let M := fun n : ℕ =>
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) * V.degreeNorm κ s n).toReal
  have hM (n) : 0 ≤ M n := ENNReal.toReal_nonneg
  have hMs : Summable M := ENNReal.summable_toReal (ne_of_lt hV)
  have hMt : (∑' n, M n) = (V.normAt κ ρ s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt hV))).symm
  let c := fun f (_ : Fin 1) => (((ρ ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ)
  let mass := fun (f : ℕ) (c' : {c // c ∈ Finset.range (f + 1)})
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val))
    (b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S) =>
      (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c'.val) S b).inputMass
        (fun _ => V) κ s (c f)
  have hpartition (f) (c' : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val)) :
      (∑ b, mass f c' S b 0) ≤ M f := by
    by_cases hf : Even (f + 2)
    · have hp := jetKernelOneStepColorFiber_input_partition (by omega : 0 < 1)
        (fun _ => f) (fun _ => f - c'.val) S (fun _ => V) κ ρ s
        (fun _ => hV) hρ hs (c f)
      simp only [Fin.prod_univ_one] at hp
      apply hp.trans_eq
      dsimp only [M, c]
      rw [jetKernelOneStep_input_engineering _ hf ρ s hρ hs,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      push_cast <;> rfl
    · haveI : IsEmpty (JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - c'.val) S) :=
        ⟨fun b => hf (b.property.2.2 0)⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact hM f
  have hh := jetKernelOneStep_color_self_family_norm
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) (c₁ / cΓ)
    (by positivity) (by positivity) (div_nonneg hc₁ hcΓ.le)
    (jetKernelOneStep_history_self_reserve_of_branching ζ ε _ hε hζ hreserve)
    M hM hMs (fun f => Finset.range (f + 1)) (fun _ => Finset.Subset.refl _)
    (fun f c' S => JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S)
    mass (fun f c' S b => by dsimp [mass, JetKernelOneStepColorDatum.inputMass]; positivity)
    hpartition
    (fun f c' S b => (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c'.val) S b).unitData
      g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl (fun _ => V) (fun _ => hV) (c f))
  simpa only [hMt] using hh

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepCanonicalSelfIndex.pairs_pos`

```lean
theorem JetKernelOneStepCanonicalSelfIndex.pairs_pos
 (z: JetKernelOneStepCanonicalSelfIndex): 0 < z.datum.pairs
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStep_smul_one`

```lean
theorem JetKernel.oneStep_smul_one {p: Fin 2 → ℝ × ℝ} (V: JetKernel p): V.smul 1 = V
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_canonical_self_norm`

```lean
theorem jetKernelOneStep_canonical_self_norm
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (g: JetKernelOneStepPairingData p) (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (V: JetKernel p) (hV: V.FiniteAt κ ρ s):
 let data := fun (f: ℕ) (c: {c // c ∈ Finset.range (f + 1)})
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
 (b: JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) =>
 (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c.val) S b).unitData
 g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl (fun _ => V) (fun _ => hV)
 (fun _ => (((ρ ^ (f + 2) * (Real.sqrt s) ^ (f + 2): ℝ)): ℂ))
 Summable (fun f => ∑ c, ∑ S, ∑ b,
 (data f c S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
 (∑' f, ∑ c, ∑ S, ∑ b,
 (data f c S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * (V.normAt κ ρ s).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
