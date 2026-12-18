-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksEnvelope
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranching
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import Mathlib.Tactic

/-!
# A common canonical datum envelope on the perturbation disc

Unlike a pointwise bound on a sum of datum
norms, this envelope is independent of the shell realization. Its
summability therefore proves normal convergence on the entire disc.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Complete-degree, selection and color envelope, independent of the
shell pairing and its Gram representation. The shell constants may be
chosen as the doubled constants for a propagator pencil. -/
@[expose] noncomputable def jetPropagatorMarkCanonicalEnvelope
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) : ℝ :=
  jetPropagatorMarkDatumEnvelope (fun i => d.degree i + 2) d.retained
    (d.inputMass K κ s (fun i => ((ρ ^ (d.degree i + 2) *
      (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)))
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) (c₁ / cΓ)

set_option backward.isDefEq.respectTransparency false in
/-- Disjoint color masses, with the exact engineering weights, before
any contraction or Gram space is chosen. -/
theorem jetPropagatorMarkCanonicalEnvelope_color_partition
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (K : Fin (r + 1) → JetKernel p) (κ ρ s : ℝ)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) :
    let c := fun i => ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ) : ℂ)
    (∑ b : JetKernelOneStepColorFiber d e.val S,
      ∏ i, (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).inputMass K κ s c i) ≤
    ∏ i, (ENNReal.ofReal (ρ ^ (d i + 2) * s ^ ((d i + 2 : ℝ) / 2 - 2)) *
      (K i).degreeNorm κ s (d i)).toReal := by
  dsimp only
  let M := fun (i : Fin (r + 1)) (n : ℕ) =>
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (K i).degreeNorm κ s n).toReal
  let c := fun (d : Fin (r + 1) → ℕ) i =>
    ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ) : ℂ)
  let mass := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (b : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).inputMass K κ s (c d)
  change (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, M i (d i)
  have hM (i : Fin (r + 1)) (n : ℕ) : 0 ≤ M i n := ENNReal.toReal_nonneg

  by_cases hEven : ∀ i, Even (d i + 2)
  · apply (jetKernelOneStepColorFiber_input_partition (by omega) d e.val S
      K κ ρ s hK hρ hs (c d)).trans_eq
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [M, c]
    rw [jetKernelOneStep_input_engineering _ (hEven i) ρ s hρ hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · haveI : IsEmpty (JetKernelOneStepColorFiber d e.val S) :=
      ⟨fun b => hEven b.property.2.2⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.prod_nonneg (fun i _ => hM i _)
/-- Canonical degree/selection/color reindexing for a nonnegative
function, independent of all analytic data. -/
theorem jetPropagatorMarkCanonical_reindex {r : ℕ} (hr : 0 < r)
    (F : JetKernelOneStepColorDatum r → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∑' a, ENNReal.ofReal (F a)) =
      ∑' d, ENNReal.ofReal (∑ e : {e // e ∈ jetKernelOneStepRetainedBox d},
        ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber d e.val S,
            F (jetKernelOneStepDatumOfFiber hr d e.val S b)) := by
  rw [← (jetKernelOneStepCanonicalEquiv hr).symm.tsum_eq]
  change (∑' z : JetKernelOneStepCanonicalIndex r,
    ENNReal.ofReal (F (jetKernelOneStepDatumOfFiber hr z.1 z.2.1.val z.2.2.1 z.2.2.2))) = _
  simp only [JetKernelOneStepCanonicalIndex, ENNReal.tsum_sigma']
  simp only [tsum_fintype]
  apply tsum_congr
  intro d
  symm
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
    Finset.sum_nonneg (fun b _ => hF _)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hF _))]
  apply Finset.sum_congr rfl
  intro S _
  exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hF _)

set_option backward.isDefEq.respectTransparency false in
/-- Summability of the actual canonical common envelope follows from
the disjoint color partition and counted reserve. -/
theorem jetPropagatorMarkCanonicalEnvelope_branching_mass_le
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (hr : 2 ≤ r + 1)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    (∑' d : JetKernelOneStepColorDatum (r + 1),
      ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ)) ≤
      ENNReal.ofReal ((4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, ((K i).normAt κ ρ s).toReal) := by
  let M := fun (i : Fin (r + 1)) (n : ℕ) =>
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (K i).degreeNorm κ s n).toReal
  have hM (i : Fin (r + 1)) (n : ℕ) : 0 ≤ M i n := ENNReal.toReal_nonneg
  have hMs (i) : Summable (M i) := ENNReal.summable_toReal (ne_of_lt (hK i))
  have hMt (i) : (∑' n, M i n) = ((K i).normAt κ ρ s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hK i)))).symm
  let c := fun (d : Fin (r + 1) → ℕ) i =>
    (((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ)
  let mass := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (b : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).inputMass K κ s (c d)
  have hpartition (d) (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, M i (d i) :=
    jetPropagatorMarkCanonicalEnvelope_color_partition d e S K κ ρ s hK hρ hs
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  have hu := jetPropagatorMarkDatumEnvelope_shifted_summable hr a τ lam
    (by dsimp [a]; positivity) (by dsimp [τ]; positivity) (by dsimp [lam]; positivity)
    hreserve M hM hMs jetKernelOneStepRetainedBox (fun _ => Finset.Subset.refl _)
    (fun d e S => JetKernelOneStepColorFiber d e.val S) mass
    (fun d e S b i => by dsimp [mass, JetKernelOneStepColorDatum.inputMass]; positivity)
    hpartition
  let u := fun (d : Fin (r + 1) → ℕ) => ∑ e, ∑ S, ∑ b,
    jetPropagatorMarkDatumEnvelope (fun i => d i + 2) e.val (mass d e S b) a τ lam
  let env := fun d : JetKernelOneStepColorDatum (r + 1) =>
    jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ
  have hn (d : JetKernelOneStepColorDatum (r + 1)) : 0 ≤ env d := by
    dsimp [env, jetPropagatorMarkCanonicalEnvelope, jetPropagatorMarkDatumEnvelope,
      JetKernelOneStepColorDatum.inputMass]
    positivity
  have he := jetPropagatorMarkCanonical_reindex (by omega : 0 < r + 1) env hn
  change (∑' z, ENNReal.ofReal (env z)) = ∑' d, ENNReal.ofReal (u d) at he
  change (∑' d, ENNReal.ofReal (env d)) ≤ _
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg hu.1 hu.2.1]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hMt, a, τ, lam] using hu.2.2

/-- The quantitative common envelope gives ordinary absolute summability. -/
theorem jetPropagatorMarkCanonicalEnvelope_branching_summable
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (hr : 2 ≤ r + 1)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    Summable (fun d : JetKernelOneStepColorDatum (r + 1) =>
      jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ) := by
  have hb := jetPropagatorMarkCanonicalEnvelope_branching_mass_le hr κ ρ s c₁ cΓ ζ
    hρ hs hc₁ hcΓ hreserve K hK
  have hh := ENNReal.summable_toReal (hb.trans_lt ENNReal.ofReal_lt_top).ne
  apply hh.congr
  intro d
  apply ENNReal.toReal_ofReal
  dsimp [jetPropagatorMarkCanonicalEnvelope, jetPropagatorMarkDatumEnvelope,
    JetKernelOneStepColorDatum.inputMass]
  positivity

set_option backward.isDefEq.respectTransparency false in
/-- Every actual selected kernel is bounded by the same envelope. The
shell record supplies only differentiated Gram and line bounds; the
contraction estimate is a conclusion. Applying this to `S.perturb T`
gives a bound uniform in theta with exactly doubled constants. -/
theorem jetPropagatorMarkCanonicalEnvelope_pretrim_bound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (g : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
        ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ) := by
  letI := S.normedGroup
  letI := S.innerSpace
  have hb := d.normalized_pretrimNorm_le g S.left S.right κ ρ s c₁ cΓ ζ
    hρ S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos hζ
    S.gram S.left_bound S.right_bound S.line_summable S.line_bound K hK
  let c := fun i => ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
  let data := d.unitData g S.left S.right κ ρ s c₁ cΓ hρ S.kappa_nonneg S.scale_pos
    S.gram_pos S.gram S.left_bound S.right_bound S.line_summable S.line_bound K hK c
  have hc : (fun i => ((ρ ^ (d.family.words i).length *
      (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ)) = c := by
    funext i
    rw [d.length]
  rw [hc] at hb
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  exact jetPropagatorMarkDatumEnvelope_bound _ _ _ _ _ _ (by positivity) (by positivity)
    (div_nonneg S.line_pos.le S.gram_pos.le) data

/-- The actual normalized selected datum as a function of the shell
pencil; all factorial and field factors are retained. -/
@[expose] noncomputable def jetPropagatorMarkNormalizedDatum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (K : Fin (r + 1) → JetKernel p)
    (ζ θ : ℂ) : JetKernel p :=
  ((JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).smul
    ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ

/-- The common envelope on the closed pencil disc, with exactly doubled
primitive constants and no assumption about the contracted output. -/
theorem jetPropagatorMarkNormalizedDatum_pretrim_bound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
    (jetPropagatorMarkNormalizedDatum a g δg K ζ θ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope a K κ ρ s (2 * c₁) (2 * cΓ) ζ) :=
  jetPropagatorMarkCanonicalEnvelope_pretrim_bound a (g.perturb δg θ)
    κ ρ s (2 * c₁) (2 * cΓ) ζ (S.perturb T hd θ hθ) hρ hζ K hK

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkCanonicalEnvelope_color_partition`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_color_partition
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (d: Fin (r + 1) → ℕ)
 (e: {e // e ∈ jetKernelOneStepRetainedBox d})
 (S: JetKernelOneStepSelections (fun i => d i + 2) e.val)
 (K: Fin (r + 1) → JetKernel p) (κ ρ s: ℝ)
 (hK: ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s):
 let c := fun i => ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2): ℝ): ℂ)
 (∑ b: JetKernelOneStepColorFiber d e.val S,
 ∏ i, (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).inputMass K κ s c i) ≤
 ∏ i, (ENNReal.ofReal (ρ ^ (d i + 2) * s ^ ((d i + 2 : ℝ) / 2 - 2)) *
 (K i).degreeNorm κ s (d i)).toReal
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonical_reindex`

```lean
theorem jetPropagatorMarkCanonical_reindex {r: ℕ} (hr: 0 < r)
 (F: JetKernelOneStepColorDatum r → ℝ) (hF: ∀ a, 0 ≤ F a):
 (∑' a, ENNReal.ofReal (F a)) =
 ∑' d, ENNReal.ofReal (∑ e: {e // e ∈ jetKernelOneStepRetainedBox d},
 ∑ S: JetKernelOneStepSelections (fun i => d i + 2) e.val,
 ∑ b: JetKernelOneStepColorFiber d e.val S,
 F (jetKernelOneStepDatumOfFiber hr d e.val S b))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonicalEnvelope_branching_mass_le`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_branching_mass_le
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (hr: 2 ≤ r + 1)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 (∑' d: JetKernelOneStepColorDatum (r + 1),
 ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ)) ≤
 ENNReal.ofReal ((4 / (((r + 1 : ℕ): ℝ) * (r + 1 - 1 : ℕ)) *
 (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
 ∏ i, ((K i).normAt κ ρ s).toReal)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonicalEnvelope_branching_summable`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_branching_summable
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (hr: 2 ≤ r + 1)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 Summable (fun d: JetKernelOneStepColorDatum (r + 1) =>
 jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonicalEnvelope_pretrim_bound`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_pretrim_bound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (d: JetKernelOneStepColorDatum (r + 1))
 (g: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (hρ : 0 < ρ) (hζ : ζ ≠ 0)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
 ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope d K κ ρ s c₁ cΓ ζ)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
