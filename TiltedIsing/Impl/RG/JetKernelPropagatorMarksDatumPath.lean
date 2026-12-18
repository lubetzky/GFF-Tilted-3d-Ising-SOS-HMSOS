-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksKernelPolynomial
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNodes
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksTrimLinearity
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCanonicalEnvelope
public import TiltedIsing.Impl.RG.JetKernelTreeCompleteChart
public import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import Mathlib.Tactic

/-!
# A normed polynomial path for every trimmed selected datum
 The path is constructed from finitely many
actual kernel values in the full Banach chart. Its identity with the
physical pencil holds everywhere, and the doubled-constant common
envelope controls its norm on the closed perturbation disc.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Field normalization is linear on the entire algebraic carrier. -/
@[expose] noncomputable def jetPropagatorMarkNormalizeLinear
    (p : Fin 2 → ℝ × ℝ) (ζ : ℂ) : JetKernel p →ₗ[ℂ] JetKernel p where
  toFun := JetKernel.normalize ζ
  map_add' K L := JetKernel.normalize_add K L ζ
  map_smul' c K := by
    apply JetKernel.ext_value
    funext n a x
    change _ * (c * K.value n a x) = c * (_ * K.value n a x)
    ring

set_option backward.isDefEq.respectTransparency false in
/-- An exact finite interpolation identity lifts to an entire path in
all finite irrelevant kernels. No finite-dimensional chart is used. -/
theorem jetPropagatorMark_lift_interpolation
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (hrel : ∀ j, (K (v j)).IsIrrelevant)
    (hfinite : ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
    (hinterp : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      Differentiable ℂ F ∧ ∀ θ, (F θ).val = K θ := by
  let node := fun j : J => (⟨K (v j), hrel j, hfinite j⟩ : JetKernelTreeFiniteSpace p Q)
  let F := fun θ => ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • node j
  refine ⟨F, Differentiable.fun_sum (fun j _ =>
    (Lagrange.basis Finset.univ v j).differentiable.smul_const (node j)), ?_⟩
  intro θ
  change (∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • node j).val = K θ
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, node]
  exact (hinterp θ).symm

set_option backward.isDefEq.respectTransparency false in
/-- Scalar factorial normalization and field normalization preserve an
exact finite interpolation identity. -/
theorem jetPropagatorMark_normalized_interpolation
    {p : Fin 2 → ℝ × ℝ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → ℂ) (K : ℂ → JetKernel p) (c ζ : ℂ)
    (hK : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∀ θ, ((K θ).smul c).normalize ζ = ∑ j : J,
      (Lagrange.basis Finset.univ v j).eval θ • ((K (v j)).smul c).normalize ζ := by
  let A : JetKernel p →ₗ[ℂ] JetKernel p := {
    toFun := fun L => (L.smul c).normalize ζ
    map_add' L M := by
      apply JetKernel.ext_value
      funext n α x
      change _ * (c * (L.value n α x + M.value n α x)) =
        _ * (c * L.value n α x) + _ * (c * M.value n α x)
      ring
    map_smul' z L := by
      apply JetKernel.ext_value
      funext n α x
      change _ * (c * (z * L.value n α x)) = z * (_ * (c * L.value n α x))
      ring }
  intro θ
  change A (K θ) = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • A (K (v j))
  rw [hK θ, map_sum]
  simp only [map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- A finite interpolation identity passes through trimming, in the
full finite-kernel chart, using proved Taylor summability. -/
theorem jetPropagatorMark_lift_trim_interpolation
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (hfinite : ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
    (D : InfraredShellData) (k : ℕ) (hk : 2 * infraredScale D k ≤ 1)
    (htrimfinite : ∀ j, ((K (v j)).trim D k).FiniteAt Q.κ Q.ρ Q.s)
    (hinterp : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      Differentiable ℂ F ∧ ∀ θ, (F θ).val = (K θ).trim D k := by
  have hi (θ : ℂ) : (K θ).trim D k = ∑ j : J,
      (Lagrange.basis Finset.univ v j).eval θ • (K (v j)).trim D k := by
    rw [hinterp θ]
    have hh := jetPropagatorMark_trim_sum Finset.univ
      (fun j => (Lagrange.basis Finset.univ v j).eval θ • K (v j))
      Q.κ Q.ρ Q.s hκ Q.rho_pos Q.scale_pos
      (fun j _ => (hfinite j).smul ((Lagrange.basis Finset.univ v j).eval θ)) D k hk
    rw [hh]
    apply Finset.sum_congr rfl
    intro j _
    exact jetPropagatorMark_trim_smul _ _ D k
  exact jetPropagatorMark_lift_interpolation Q v (fun θ => (K θ).trim D k)
    (fun _ => JetKernel.trim_isIrrelevant _ D k) htrimfinite hi

set_option backward.isDefEq.respectTransparency false in
/-- The normalized selected datum satisfies the same exact polynomial
interpolation identity as its signed contraction. -/
theorem jetPropagatorMarkNormalizedDatum_interpolation
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g δg : JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hρ : 0 < ρ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    let v := jetPropagatorMarkNodes d a.pairs
    ∀ θ, jetPropagatorMarkNormalizedDatum a g δg K ζ θ =
      ∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ •
        jetPropagatorMarkNormalizedDatum a g δg K ζ (v j) := by
  dsimp only
  intro θ
  let v := jetPropagatorMarkNodes d a.pairs
  have hraw := jetPropagatorMark_colorContraction_interpolation a g δg κ ρ s c₁ cΓ d S T hd hρ
    K hK v (jetPropagatorMarkNodes_injective d a.pairs hd)
      (jetPropagatorMarkNodes_norm_le d a.pairs hd) θ
  apply JetKernel.ext_value
  funext n α x
  let ev : JetKernel p →ₗ[ℂ] ℂ := {
    toFun := fun L => L.value n α x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change _ = ev (∑ j : Fin (a.pairs + 1),
    (Lagrange.basis Finset.univ v j).eval θ • jetPropagatorMarkNormalizedDatum a g δg K ζ (v j))
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change ζ⁻¹ ^ (n / 2) * ((Nat.factorial (r + 1) : ℂ)⁻¹ *
      (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).value n α x) =
    ∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ *
      (ζ⁻¹ ^ (n / 2) * ((Nat.factorial (r + 1) : ℂ)⁻¹ *
        (JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K).value n α x))
  have hh := congrArg ev hraw
  rw [map_sum] at hh
  simp only [map_smul, smul_eq_mul] at hh
  change (JetKernel.oneStepColorContraction (g.perturb δg θ) (r + 1) a K).value n α x =
    ∑ j : Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ *
      (JetKernel.oneStepColorContraction (g.perturb δg (v j)) (r + 1) a K).value n α x at hh
  rw [hh, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A common pretrim envelope bounds the lifted polynomial path. -/
theorem jetPropagatorMark_lift_trim_bounded
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (R U CR : ℝ) (hU : 0 ≤ U) (hCR : 0 ≤ CR)
    (hv : ∀ j, ‖v j‖ ≤ R)
    (hb : ∀ θ, ‖θ‖ ≤ R → (K θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U)
    (D : InfraredShellData) (k : ℕ) (hk : 2 * infraredScale D k ≤ 1)
    (ht : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s))
    (hi : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q, Differentiable ℂ F ∧
      (∀ θ, (F θ).val = (K θ).trim D k) ∧ (∀ θ, ‖θ‖ ≤ R → ‖F θ‖ ≤ CR * U) := by
  have hn (j : J) : (K (v j)).FiniteAt Q.κ Q.ρ Q.s := by
    have hh := JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le
      (by positivity [Q.scale_pos] : 0 ≤ 2 * Q.s)
      ((hb (v j) (hv j)).trans_lt ENNReal.ofReal_lt_top)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  obtain ⟨F, hF, he⟩ := jetPropagatorMark_lift_trim_interpolation Q hκ v K hn D k hk
    (fun j => (ht _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hb (v j) (hv j)).trans_lt ENNReal.ofReal_lt_top))) hi
  refine ⟨F, hF, he, ?_⟩
  intro θ hθ
  change ((F θ).val.normAt Q.κ Q.ρ Q.s).toReal ≤ _
  rw [he θ]
  have hh := (ht (K θ)).trans (mul_le_mul_right (hb θ hθ) _)
  rw [← ENNReal.ofReal_mul hCR] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCR hU))

/-- The canonical envelope is nonnegative on positive norm parameters. -/
theorem jetPropagatorMarkCanonicalEnvelope_nonneg
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → JetKernel p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) :
    0 ≤ jetPropagatorMarkCanonicalEnvelope a K κ ρ s c₁ cΓ ζ := by
  dsimp [jetPropagatorMarkCanonicalEnvelope, jetPropagatorMarkDatumEnvelope,
    JetKernelOneStepColorDatum.inputMass]
  positivity

/-- Actual selected trimmed datum: polynomiality, Banach-valued
analyticity and a theta-independent norm envelope, all from the
primitive shell records and the already proved linear trimming estimate. -/
theorem jetPropagatorMark_trimmed_datum_path
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ (2 * Q.s))
    (D : InfraredShellData) (k : ℕ) (hk : 2 * infraredScale D k ≤ 1)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (htrim : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      Differentiable ℂ F ∧
      (∀ θ, (F θ).val =
        (jetPropagatorMarkNormalizedDatum a g δg K ζ θ).trim D k) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ CR *
        jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ) := by
  let v := jetPropagatorMarkNodes d a.pairs
  let N := jetPropagatorMarkNormalizedDatum a g δg K ζ
  let U := jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
  have hU : 0 ≤ U := jetPropagatorMarkCanonicalEnvelope_nonneg a K Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos])
  have hbound (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
      (N θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U :=
    jetPropagatorMarkNormalizedDatum_pretrim_bound a g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ
      S T hd Q.rho_pos hζ K hK θ hθ
  exact jetPropagatorMark_lift_trim_bounded Q hκ v N d⁻¹ U CR hU hCR
    (jetPropagatorMarkNodes_norm_le d a.pairs hd) hbound D k hk htrim
    (jetPropagatorMarkNormalizedDatum_interpolation a g δg Q.κ Q.ρ (2 * Q.s)
      c₁ cΓ d ζ S T hd Q.rho_pos K hK)

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_lift_interpolation`

```lean
theorem jetPropagatorMark_lift_interpolation
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {J: Type*} [Fintype J] [DecidableEq J] (v: J → ℂ) (K: ℂ → JetKernel p)
 (hrel: ∀ j, (K (v j)).IsIrrelevant)
 (hfinite: ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
 (hinterp: ∀ θ, K θ = ∑ j: J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∃ F: ℂ → JetKernelTreeFiniteSpace p Q,
 Differentiable ℂ F ∧ ∀ θ, (F θ).val = K θ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_normalized_interpolation`

```lean
theorem jetPropagatorMark_normalized_interpolation
 {p: Fin 2 → ℝ × ℝ} {J: Type*} [Fintype J] [DecidableEq J]
 (v: J → ℂ) (K: ℂ → JetKernel p) (c ζ : ℂ)
 (hK: ∀ θ, K θ = ∑ j: J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∀ θ, ((K θ).smul c).normalize ζ = ∑ j: J,
 (Lagrange.basis Finset.univ v j).eval θ • ((K (v j)).smul c).normalize ζ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_lift_trim_interpolation`

```lean
theorem jetPropagatorMark_lift_trim_interpolation
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 {J: Type*} [Fintype J] [DecidableEq J] (v: J → ℂ) (K: ℂ → JetKernel p)
 (hfinite: ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
 (D: InfraredShellData) (k: ℕ) (hk: 2 * infraredScale D k ≤ 1)
 (htrimfinite: ∀ j, ((K (v j)).trim D k).FiniteAt Q.κ Q.ρ Q.s)
 (hinterp: ∀ θ, K θ = ∑ j: J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∃ F: ℂ → JetKernelTreeFiniteSpace p Q,
 Differentiable ℂ F ∧ ∀ θ, (F θ).val = (K θ).trim D k
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkNormalizedDatum_interpolation`

```lean
theorem jetPropagatorMarkNormalizedDatum_interpolation
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (g δg: JetKernelOneStepPairingData p) (κ ρ s c₁ cΓ d: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (hρ : 0 < ρ)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 let v := jetPropagatorMarkNodes d a.pairs
 ∀ θ, jetPropagatorMarkNormalizedDatum a g δg K ζ θ =
 ∑ j: Fin (a.pairs + 1), (Lagrange.basis Finset.univ v j).eval θ •
 jetPropagatorMarkNormalizedDatum a g δg K ζ (v j)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_lift_trim_bounded`

```lean
theorem jetPropagatorMark_lift_trim_bounded
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 {J: Type*} [Fintype J] [DecidableEq J] (v: J → ℂ) (K: ℂ → JetKernel p)
 (R U CR: ℝ) (hU: 0 ≤ U) (hCR: 0 ≤ CR)
 (hv: ∀ j, ‖v j‖ ≤ R)
 (hb: ∀ θ, ‖θ‖ ≤ R → (K θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U)
 (D: InfraredShellData) (k: ℕ) (hk: 2 * infraredScale D k ≤ 1)
 (ht: ∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s))
 (hi: ∀ θ, K θ = ∑ j: J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)):
 ∃ F: ℂ → JetKernelTreeFiniteSpace p Q, Differentiable ℂ F ∧
 (∀ θ, (F θ).val = (K θ).trim D k) ∧ (∀ θ, ‖θ‖ ≤ R → ‖F θ‖ ≤ CR * U)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkCanonicalEnvelope_nonneg`

```lean
theorem jetPropagatorMarkCanonicalEnvelope_nonneg
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (K: Fin (r + 1) → JetKernel p) (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ):
 0 ≤ jetPropagatorMarkCanonicalEnvelope a K κ ρ s c₁ cΓ ζ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_trimmed_datum_path`

```lean
theorem jetPropagatorMark_trimmed_datum_path
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (a: JetKernelOneStepColorDatum (r + 1))
 (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (g δg: JetKernelOneStepPairingData p) (c₁ cΓ d: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
 (hd: 0 < d) (hζ : ζ ≠ 0)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt Q.κ Q.ρ (2 * Q.s))
 (D: InfraredShellData) (k: ℕ) (hk: 2 * infraredScale D k ≤ 1)
 (CR: ℝ) (hCR: 0 ≤ CR)
 (htrim: ∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)):
 ∃ F: ℂ → JetKernelTreeFiniteSpace p Q,
 Differentiable ℂ F ∧
 (∀ θ, (F θ).val =
 (jetPropagatorMarkNormalizedDatum a g δg K ζ θ).trim D k) ∧
 (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ CR *
 jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
