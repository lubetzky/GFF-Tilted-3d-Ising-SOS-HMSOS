-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSelfEnvelope
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf
import Mathlib.Tactic

/-! # Normal convergence of the canonical self-contraction series
 The common envelope is independent of theta;
the only scalar reserve used is the one already proved from the small
normalization disc and the branching reserve.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Transport a nonnegative three-level dependent finite sum to ENNReal. -/
theorem jetPropagatorMark_ofReal_sum3
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {L : (i : I) → J i → Type*} [∀ i j, Fintype (L i j)]
    (F : (i : I) → (j : J i) → L i j → ℝ) (hF : ∀ i j l, 0 ≤ F i j l) :
    ENNReal.ofReal (∑ i, ∑ j, ∑ l, F i j l) =
      ∑ i, ∑ j, ∑ l, ENNReal.ofReal (F i j l) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun l _ => hF i j l)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => hF i j l))]
  apply Finset.sum_congr rfl
  intro j _
  exact ENNReal.ofReal_sum_of_nonneg (fun l _ => hF i j l)

/-- Canonical self-data reindexing for any nonnegative scalar family. -/
theorem jetPropagatorMarkSelf_reindex
    (F : JetKernelOneStepCanonicalSelfIndex → ℝ) (hF : ∀ z, 0 ≤ F z) :
    (∑' z, ENNReal.ofReal (F z)) = ∑' f, ENNReal.ofReal
      (∑ c : {c // c ∈ Finset.range (f + 1)},
        ∑ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
          ∑ b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S,
            F ⟨f, c, S, b⟩) := by
  unfold JetKernelOneStepCanonicalSelfIndex
  simp only [ENNReal.tsum_sigma']
  simp only [tsum_fintype]
  apply tsum_congr
  intro f
  symm
  exact jetPropagatorMark_ofReal_sum3
    (fun c S b => F ⟨f, c, S, b⟩) (fun _ _ _ => hF _)

set_option backward.isDefEq.respectTransparency false in
/-- The common canonical one-input envelope has exactly the
linear bound and hence gives normal convergence on the perturbation disc. -/
theorem jetPropagatorMarkCanonicalEnvelope_normal_self
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (κ ρ s c₁ cΓ ε x : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx : 0 ≤ x)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope z.datum (fun _ => V)
        κ ρ s c₁ cΓ ζ)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x) := by
  have hfinite : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  let M := fun f : ℕ =>
    (ENNReal.ofReal (ρ ^ (f + 2) * s ^ ((f + 2 : ℝ) / 2 - 2)) * V.degreeNorm κ s f).toReal
  have hM f : 0 ≤ M f := ENNReal.toReal_nonneg
  have hMs : Summable M := ENNReal.summable_toReal hfinite.ne
  have hMt : (∑' f, M f) = (V.normAt κ ρ s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfinite.ne)).symm
  let c := fun f (_ : Fin 1) => ((ρ ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ) : ℂ)
  let mass := fun (f : ℕ) (c' : {c // c ∈ Finset.range (f + 1)})
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val))
    (b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S) =>
      (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c'.val) S b).inputMass
        (fun _ => V) κ s (c f) 0
  have hp f (c' : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val)) :
      (∑ b, mass f c' S b) ≤ M f := by
    have hh := jetPropagatorMarkCanonicalEnvelope_color_partition (r := 0) (fun _ : Fin 1 => f)
      ⟨(fun _ => f - c'.val), by
        simp [jetKernelOneStepRetainedBox, Fintype.mem_piFinset]; omega⟩
      S (fun _ => V) κ ρ s (fun _ => hfinite) hρ hs
    simpa [mass, M, c] using hh
  let env := fun z : JetKernelOneStepCanonicalSelfIndex =>
    jetPropagatorMarkCanonicalEnvelope z.datum (fun _ => V) κ ρ s c₁ cΓ ζ
  have hn z : 0 ≤ env z := by
    dsimp [env, jetPropagatorMarkCanonicalEnvelope, jetPropagatorMarkDatumEnvelope,
      JetKernelOneStepColorDatum.inputMass]
    positivity
  have hh := jetPropagatorMarkDatumEnvelope_self_family_le
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) (c₁ / cΓ)
    (by positivity) (by positivity) (div_nonneg hc₁ hcΓ.le)
    (jetKernelOneStep_history_self_reserve_of_branching ζ ε _ hε hζ hreserve)
    M hM hMs (fun f => Finset.range (f + 1)) (fun _ => Finset.Subset.refl _)
    (fun f c' S => JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S)
    mass (fun f c' S b => by dsimp [mass, JetKernelOneStepColorDatum.inputMass]; positivity) hp
  have he f (c' : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val))
      (b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S) :
      env ⟨f, c', S, b⟩ = jetPropagatorMarkDatumEnvelope
        (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val) (fun _ => mass f c' S b)
          (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) := by
    unfold env jetPropagatorMarkCanonicalEnvelope
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [show (∑' z, ENNReal.ofReal (env z)) = _ from jetPropagatorMarkSelf_reindex env hn]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun f => Finset.sum_nonneg (fun c' _ =>
    Finset.sum_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => by
      dsimp [jetPropagatorMarkDatumEnvelope, mass, JetKernelOneStepColorDatum.inputMass]
      positivity)))) hh.1]
  apply ENNReal.ofReal_le_ofReal
  apply hh.2.trans
  rw [hMt]
  have hreal : (V.normAt κ ρ s).toReal ≤ x :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq (ENNReal.toReal_ofReal hx)
  apply mul_le_mul_of_nonneg_left hreal
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  positivity

/-- A finite positive mass bound implies ordinary summability of
any real nonnegative envelope. -/
theorem jetPropagatorMark_summable_of_mass_bound
    {I : Type*} (u : I → ℝ) (C : ℝ) (hu : ∀ i, 0 ≤ u i)
    (hb : (∑' i, ENNReal.ofReal (u i)) ≤ ENNReal.ofReal C) : Summable u := by
  have hh := ENNReal.summable_toReal (hb.trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [ENNReal.toReal_ofReal (hu _)] using hh

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_ofReal_sum3`

```lean
theorem jetPropagatorMark_ofReal_sum3
 {I: Type*} [Fintype I] {J: I → Type*} [∀ i, Fintype (J i)]
 {L: (i: I) → J i → Type*} [∀ i j, Fintype (L i j)]
 (F: (i: I) → (j: J i) → L i j → ℝ) (hF: ∀ i j l, 0 ≤ F i j l):
 ENNReal.ofReal (∑ i, ∑ j, ∑ l, F i j l) =
 ∑ i, ∑ j, ∑ l, ENNReal.ofReal (F i j l)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkSelf_reindex`

```lean
theorem jetPropagatorMarkSelf_reindex
 (F: JetKernelOneStepCanonicalSelfIndex → ℝ) (hF: ∀ z, 0 ≤ F z):
 (∑' z, ENNReal.ofReal (F z)) = ∑' f, ENNReal.ofReal
 (∑ c: {c // c ∈ Finset.range (f + 1)},
 ∑ S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
 ∑ b: JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S,
 F ⟨f, c, S, b⟩)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonicalEnvelope_normal_self`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_normal_self
 {p: Fin 2 → ℝ × ℝ} (V: JetKernel p)
 (κ ρ s c₁ cΓ ε x: ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hx: 0 ≤ x)
 (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hV: V.normAt κ ρ s ≤ ENNReal.ofReal x):
 (∑' z: JetKernelOneStepCanonicalSelfIndex,
 ENNReal.ofReal (jetPropagatorMarkCanonicalEnvelope z.datum (fun _ => V)
 κ ρ s c₁ cΓ ζ)) ≤
 ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * x)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_summable_of_mass_bound`

```lean
theorem jetPropagatorMark_summable_of_mass_bound
 {I: Type*} (u: I → ℝ) (C: ℝ) (hu: ∀ i, 0 ≤ u i)
 (hb: (∑' i, ENNReal.ofReal (u i)) ≤ ENNReal.ofReal C): Summable u
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
