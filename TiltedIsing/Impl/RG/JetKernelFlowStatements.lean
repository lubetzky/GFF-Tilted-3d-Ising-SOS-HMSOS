-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
public import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# The two upstream flow statements

Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are propositions to prove,
not proofs and not additional hypotheses of a source node. Constants are
parameters, chosen before the history, terminal scale, degree and range.
`JetFlowConstants` records the numerical order of choice.
The Fréchet statement uses an isometric presentation of the ENTIRE finite
irrelevant kernel carrier. Surjectivity prevents testing only selected
finite-dimensional directions. A normed presentation is carrier data;
none of its fields is an RG estimate.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The constants of the flow bounds, including their exact threshold inequalities.
The shell constants may already be doubled for propagator marks. -/
structure JetFlowConstants where
  (c₁ cΓ κ cS mom₁ mom₂ ρ ε₀ CL : ℝ)
  c₁_pos : 0 < c₁
  cΓ_pos : 0 < cΓ
  κ_pos : 0 < κ
  cS_pos : 0 < cS
  mom₁_pos : 0 < mom₁
  mom₂_pos : 0 < mom₂
  rho_ge_one : 1 ≤ ρ
  epsilon_pos : 0 < ε₀
  epsilon_le : ε₀ ≤ min (1 / 96) ρ⁻¹
  CL_pos : 0 < CL
  gram_reserve : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09
  self_reserve :
    4 * (6 * cS * max mom₁ mom₂) * jetKernelOneStepSelfConstant *
      (Real.sqrt cΓ / ρ) ^ 2 ≤
        ((2 : ℝ) ^ (-(7 / 8 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2
  nonlinear_reserve :
    let cR := 6 * cS * max mom₁ mom₂
    let CLoc := 6 * ρ ^ 2 + ρ ^ 4
    let C₁ := 4 * cR * (c₁ / cΓ) / (1 - (2 : ℝ) ^ (-(7 / 8 : ℝ)))
    8 * cR * (c₁ / cΓ) * (CLoc + 3 * cS + C₁ * CLoc ^ 2 * ε₀) * ε₀ ≤
      ((2 : ℝ) ^ (-(7 / 8 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2

/-- The decay factor is `2^{-alpha}` with alpha exactly 7/8. -/
@[expose] noncomputable def jetFlowDecay : ℝ := (2 : ℝ) ^ (-(7 / 8 : ℝ))

/-- The trimming constant, with no history dependence. -/
@[expose] def JetFlowConstants.cR (C : JetFlowConstants) : ℝ :=
  6 * C.cS * max C.mom₁ C.mom₂

/-- The degree-weighted local constant. -/
@[expose] def JetFlowConstants.CLoc (C : JetFlowConstants) : ℝ :=
  6 * C.ρ ^ 2 + C.ρ ^ 4

/-- The forcing constant of the flow bounds. -/
@[expose] noncomputable def JetFlowConstants.C₁ (C : JetFlowConstants) : ℝ :=
  4 * C.cR * (C.c₁ / C.cΓ) / (1 - jetFlowDecay)

/-- The two conclusions of the flow bounds for the actual canonical
flow. I_h is bounded through j+1; beta_h uses shells h through j.
The norm on the beta right side remains the actual full input norm,
including the prescribed local endpoint. ENNReal retains finiteness. -/
@[expose] noncomputable def JetFlowTheorem1Statement
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (j : ℕ) (ε δ : ℝ) : Prop :=
  let G := jetKernelCanonicalIntegration g
  (∀ h ≤ j + 1, (G.irrelevantFlow D H V₀ h).normAt C.κ C.ρ (infraredScale D h) ≤
    ENNReal.ofReal (jetFlowDecay ^ h * (3 * C.cS * δ) + C.C₁ * (C.CLoc * ε) ^ 2)) ∧
  (∀ h ≤ j,
    ENNReal.ofReal ((G.flowBeta D H V₀ h).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) *
        (ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) +
          ENNReal.ofReal (2 * (C.c₁ / C.cΓ)) *
            (G.flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h)) *
        (G.flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h))

/-- An isometric linear presentation of all finite irrelevant jet kernels.
This supplies only the normed carrier needed to TYPE Fréchet derivatives.
In particular `onto` excludes a zero or finite-degree test carrier. -/
structure JetFlowNormedChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ) where
  kernel : E → JetKernel p
  injective : Function.Injective kernel
  irrelevant : ∀ x, (kernel x).IsIrrelevant
  norm_eq : ∀ x, (kernel x).normAt κ ρ s = ENNReal.ofReal ‖x‖
  onto : ∀ K : JetKernel p, K.IsIrrelevant → K.FiniteAt κ ρ s → ∃ x, kernel x = K
  map_zero : kernel 0 = JetKernel.zero p
  map_add : ∀ x y, kernel (x + y) = (kernel x).add (kernel y)
  map_smul : ∀ (z : ℂ) x, kernel (z • x) = (kernel x).smul z

/-- Seven local coordinates, using the existing supremum norm. -/
abbrev JetFlowLocalVector := (Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ) × ℂ

/-- Decode the two masses, four slopes and one quartic coefficient. -/
@[expose] def jetFlowLocalDecode (x : JetFlowLocalVector) : JetLocalCoefficients :=
  ⟨x.1, x.2.1, x.2.2⟩

/-- Encode a readout without changing its seven coordinates. -/
@[expose] def jetFlowLocalEncode (l : JetLocalCoefficients) : JetFlowLocalVector :=
  (l.nu, l.slope, l.quartic)

/-- Start the canonical recursion at an independently variable irrelevant I₀. This avoids
inserting a second R₀ into the derivative with respect to I₀. -/
@[expose] noncomputable def jetFlowFrom
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I₀ : JetKernel p) : ℕ → JetKernel p
  | 0 => I₀
  | h + 1 => ((G.integration h ((JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).add (jetFlowFrom G D H I₀ h))).normalize
        (H.normalization h)).trim D (h + 1)

/-- The beta readout for the same independently variable I₀. -/
@[expose] noncomputable def jetFlowBetaFrom
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I₀ : JetKernel p) (h : ℕ) : JetLocalCoefficients :=
  let V := (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
    (jetFlowFrom G D H I₀ h)
  (((G.integration h V).normalize (H.normalization h)).add
    ((V.normalize (H.normalization h)).smul (-1))).localReadout (infraredScale D (h + 1))

/-- Through j, each history direction has seven local coordinates and one
normalization coordinate. The initial direction has its genuine scale-zero norm. -/
abbrev JetFlowVariables (E : Type*) (j : ℕ) :=
  E × (Fin (j + 1) → JetFlowLocalVector × ℂ)

/-- Add a finite history increment; later prescribed scales are unchanged. -/
@[expose] def jetFlowHistoryAdd (H : JetKernelPrescribedHistory) (j : ℕ)
    (x : Fin (j + 1) → JetFlowLocalVector × ℂ) : JetKernelPrescribedHistory where
  localCoefficients h := if hh : h < j + 1 then
    jetFlowLocalDecode (jetFlowLocalEncode (H.localCoefficients h) + (x ⟨h, hh⟩).1)
    else H.localCoefficients h
  normalization h := if hh : h < j + 1 then H.normalization h + (x ⟨h, hh⟩).2
    else H.normalization h

/-- A direction supported at one scale, with no initial endpoint. -/
@[expose] noncomputable def jetFlowScaleDirection {E : Type*} [Zero E]
    {j : ℕ} (k : Fin (j + 1)) (v : JetFlowLocalVector × ℂ) : JetFlowVariables E j :=
  (0, Pi.single k v)

/-- A statement on an exact normed presentation
of the kernels. The local and normalization variables both participate in
the second derivative. F and B represent the ACTUAL flow on a neighborhood,
so they cannot be arbitrary maps with merely the desired derivative bounds.
The initial-leaf differences are also identified at the zero-initial point.
C is the common short-memory constant and is chosen before the data. -/
@[expose] noncomputable def JetFlowProposition2Statement
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h)) : Prop :=
  let G := jetKernelCanonicalIntegration g
  ∃ x₀ : E 0, (chart 0).kernel x₀ = V₀.trim D 0 ∧
  ∃ (F : JetFlowVariables (E 0) j → E (j + 1))
    (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
    (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r →
      (chart (j + 1)).kernel (F x) = jetFlowFrom G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) (j + 1) ∧
      B x = jetFlowLocalEncode (jetFlowBetaFrom G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) j)) ∧
    DifferentiableAt ℂ F 0 ∧ DifferentiableAt ℂ B 0 ∧
    DifferentiableAt ℂ (fderiv ℂ F) 0 ∧
    (∀ v : E 0, ‖fderiv ℂ F 0 (v, 0)‖ ≤ jetFlowDecay ^ (j + 1) * ‖v‖) ∧
    (∀ v : E 0, ‖fderiv ℂ B 0 (v, 0)‖ ≤ CMark * jetFlowDecay ^ j * ‖v‖) ∧
    ‖F 0 - F (-x₀, 0)‖ ≤ jetFlowDecay ^ (j + 1) * (3 * C.cS * δ) ∧
    (chart (j + 1)).kernel (F (-x₀, 0)) =
      jetFlowFrom G D H (JetKernel.zero p) (j + 1) ∧
    ‖B 0 - B (-x₀, 0)‖ ≤ CMark * δ * jetFlowDecay ^ j ∧
    B (-x₀, 0) = jetFlowLocalEncode (jetFlowBetaFrom G D H (JetKernel.zero p) j) ∧
    (∀ (k : Fin (j + 1)) (M : JetFlowLocalVector),
      ENNReal.ofReal ‖fderiv ℂ F 0 (jetFlowScaleDirection k (M, 0))‖ ≤
        ENNReal.ofReal (jetFlowDecay ^ (j - k.val) * 4 * C.cR * (C.c₁ / C.cΓ)) *
          (G.flowInput D H V₀ k).normAt C.κ C.ρ (infraredScale D k) *
          (JetKernel.localize p (infraredScale D k) (jetFlowLocalDecode M)).normAt
            C.κ C.ρ (infraredScale D k)) ∧
    (∀ (k : Fin (j + 1)) (M : JetFlowLocalVector),
      ENNReal.ofReal ‖fderiv ℂ B 0 (jetFlowScaleDirection k (M, 0))‖ ≤
        ENNReal.ofReal (jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 *
          4 * (C.c₁ / C.cΓ)) *
          (G.flowInput D H V₀ k).normAt C.κ C.ρ (infraredScale D k) *
          (JetKernel.localize p (infraredScale D k) (jetFlowLocalDecode M)).normAt
            C.κ C.ρ (infraredScale D k) +
          if k.val = j then ENNReal.ofReal (CMark * ‖M‖) else 0) ∧
    (∀ (k k' : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ),
      ‖fderiv ℂ (fderiv ℂ F) 0 (jetFlowScaleDirection k v)
        (jetFlowScaleDirection k' w)‖ ≤
          CMark * jetFlowDecay ^ (j - min k.val k'.val) * ‖v‖ * ‖w‖)

/-- The open prescribed-history polydisc, with the independent initial
irrelevant input measured in its genuine norm. Physical initial data enter
this chart after R₀, whose norm is at most `3 cS E(V₀)`. -/
@[expose] noncomputable def jetFlowAnalyticPolydisc
    {E : Type*} [NormedAddCommGroup E] (C : JetFlowConstants)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ) : Set (JetFlowVariables E j) :=
  {x | ‖x.1‖ < 3 * C.cS * ε ∧ ∀ k : Fin (j + 1),
    ‖jetFlowLocalEncode (H.localCoefficients k) + (x.2 k).1‖ < ε ∧
    ‖H.normalization k + (x.2 k).2 - 1‖ < ε}

/-- On the same exact normed carrier: joint analyticity on the open history/initial polydisc,
uniform flow and beta bounds, and uniform initial-input truncation
continuity. The latter is the physical bound
`2^{-α(j+1)} 3 cS E(V₀-V₀⁽ᴺᴿ⁾)` after the linear R₀ estimate.
This is a statement to be proved, not an asserted dependency.
`F,B` represent the actual recursion everywhere on the polydisc. -/
@[expose] noncomputable def JetFlowProposition5Statement
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h)) : Prop :=
  let G := jetKernelCanonicalIntegration g
  let U := jetFlowAnalyticPolydisc (E := E 0) C H j ε
  ∃ (F : JetFlowVariables (E 0) j → E (j + 1))
    (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
    AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ B U ∧
    (∀ x ∈ U,
      (chart (j + 1)).kernel (F x) =
        jetFlowFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) (j + 1) ∧
      B x = jetFlowLocalEncode
        (jetFlowBetaFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)) ∧
    (∀ x ∈ U, ‖F x‖ ≤ jetFlowDecay ^ (j + 1) * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2) ∧
    (∀ x ∈ U,
      let V := (JetKernel.localize p (infraredScale D j)
        ((jetFlowHistoryAdd H j x.2).localCoefficients j)).add
          (jetFlowFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)
      ENNReal.ofReal ‖B x‖ ≤ ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) *
        (ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) +
          ENNReal.ofReal (2 * (C.c₁ / C.cΓ)) * V.normAt C.κ C.ρ (infraredScale D j)) *
            V.normAt C.κ C.ρ (infraredScale D j)) ∧
    (∀ x y : JetFlowVariables (E 0) j, x ∈ U → y ∈ U → x.2 = y.2 →
      ‖F x - F y‖ ≤ jetFlowDecay ^ (j + 1) * ‖x.1 - y.1‖) ∧
    (∀ (x : JetFlowVariables (E 0) j) (u : ℕ → E 0), x ∈ U →
      (∀ n, (u n, x.2) ∈ U) →
      Filter.Tendsto u Filter.atTop (nhds x.1) →
      Filter.Tendsto (fun n => F (u n, x.2)) Filter.atTop (nhds (F x)) ∧
      Filter.Tendsto (fun n => B (u n, x.2)) Filter.atTop (nhds (B x)))

/-- Independent-I₀ recursion agrees with the existing flow at its actual
initial value. This is a signed kernel identity, not a norm comparison. -/
theorem jetFlowFrom_eq_irrelevantFlow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    jetFlowFrom G D H (V₀.trim D 0) h = G.irrelevantFlow D H V₀ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change ((G.integration h ((JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).add _)).normalize _).trim D (h + 1) = _
    rw [ih]
    rfl

end TiltedIsing.Impl.RG

/-!
## Statements

### `JetFlowTheorem1Statement`

```lean
def JetFlowTheorem1Statement
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (j : ℕ) (ε δ : ℝ) : Prop :=
  let G := jetKernelCanonicalIntegration g
  (∀ h ≤ j + 1, (G.irrelevantFlow D H V₀ h).normAt C.κ C.ρ (infraredScale D h) ≤
    ENNReal.ofReal (jetFlowDecay ^ h * (3 * C.cS * δ) + C.C₁ * (C.CLoc * ε) ^ 2)) ∧
  (∀ h ≤ j,
    ENNReal.ofReal ((G.flowBeta D H V₀ h).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) *
        (ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) +
          ENNReal.ofReal (2 * (C.c₁ / C.cΓ)) *
            (G.flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h)) *
        (G.flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h))
```

Quantifiers: the displayed binders, in order.
Conclusion: the displayed proposition (or definition body).
Source clauses and scope: the declaration docstring immediately above.
This statement does not claim a source node has been proved.

### `JetFlowProposition2Statement`

```lean
def JetFlowProposition2Statement
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h)) : Prop :=
  let G := jetKernelCanonicalIntegration g
  ∃ x₀ : E 0, (chart 0).kernel x₀ = V₀.trim D 0 ∧
  ∃ (F : JetFlowVariables (E 0) j → E (j + 1))
    (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
    (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r →
      (chart (j + 1)).kernel (F x) = jetFlowFrom G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) (j + 1) ∧
      B x = jetFlowLocalEncode (jetFlowBetaFrom G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) j)) ∧
    DifferentiableAt ℂ F 0 ∧ DifferentiableAt ℂ B 0 ∧
    DifferentiableAt ℂ (fderiv ℂ F) 0 ∧
    (∀ v : E 0, ‖fderiv ℂ F 0 (v, 0)‖ ≤ jetFlowDecay ^ (j + 1) * ‖v‖) ∧
    (∀ v : E 0, ‖fderiv ℂ B 0 (v, 0)‖ ≤ CMark * jetFlowDecay ^ j * ‖v‖) ∧
    ‖F 0 - F (-x₀, 0)‖ ≤ jetFlowDecay ^ (j + 1) * (3 * C.cS * δ) ∧
    (chart (j + 1)).kernel (F (-x₀, 0)) =
      jetFlowFrom G D H (JetKernel.zero p) (j + 1) ∧
    ‖B 0 - B (-x₀, 0)‖ ≤ CMark * δ * jetFlowDecay ^ j ∧
    B (-x₀, 0) = jetFlowLocalEncode (jetFlowBetaFrom G D H (JetKernel.zero p) j) ∧
    (∀ (k : Fin (j + 1)) (M : JetFlowLocalVector),
      ENNReal.ofReal ‖fderiv ℂ F 0 (jetFlowScaleDirection k (M, 0))‖ ≤
        ENNReal.ofReal (jetFlowDecay ^ (j - k.val) * 4 * C.cR * (C.c₁ / C.cΓ)) *
          (G.flowInput D H V₀ k).normAt C.κ C.ρ (infraredScale D k) *
          (JetKernel.localize p (infraredScale D k) (jetFlowLocalDecode M)).normAt
            C.κ C.ρ (infraredScale D k)) ∧
    (∀ (k : Fin (j + 1)) (M : JetFlowLocalVector),
      ENNReal.ofReal ‖fderiv ℂ B 0 (jetFlowScaleDirection k (M, 0))‖ ≤
        ENNReal.ofReal (jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 *
          4 * (C.c₁ / C.cΓ)) *
          (G.flowInput D H V₀ k).normAt C.κ C.ρ (infraredScale D k) *
          (JetKernel.localize p (infraredScale D k) (jetFlowLocalDecode M)).normAt
            C.κ C.ρ (infraredScale D k) +
          if k.val = j then ENNReal.ofReal (CMark * ‖M‖) else 0) ∧
    (∀ (k k' : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ),
      ‖fderiv ℂ (fderiv ℂ F) 0 (jetFlowScaleDirection k v)
        (jetFlowScaleDirection k' w)‖ ≤
          CMark * jetFlowDecay ^ (j - min k.val k'.val) * ‖v‖ * ‖w‖)
```

Quantifiers: the displayed binders, in order.
Conclusion: the displayed proposition (or definition body).
Source clauses and scope: the declaration docstring immediately above.
This statement does not claim a source node has been proved.

### `jetFlowFrom_eq_irrelevantFlow`

```lean
theorem jetFlowFrom_eq_irrelevantFlow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    jetFlowFrom G D H (V₀.trim D 0) h = G.irrelevantFlow D H V₀ h
```

Quantifiers: the displayed binders, in order.
Conclusion: the displayed proposition (or definition body).
Source clauses and scope: the declaration docstring immediately above.
This statement does not claim a source node has been proved.

-/

/-!
## Statement

The statement is represented on the same independent-I₀ normed
carrier. This is a proposition definition; no proof is asserted here.

```lean
@[expose] noncomputable def JetFlowProposition5Statement
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ) (ε : ℝ)
 (E: ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
 (chart: ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h)): Prop :=
 let G := jetKernelCanonicalIntegration g
 let U := jetFlowAnalyticPolydisc (E := E 0) C H j ε
 ∃ (F: JetFlowVariables (E 0) j → E (j + 1))
 (B: JetFlowVariables (E 0) j → JetFlowLocalVector),
 AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ B U ∧
 (∀ x ∈ U,
 (chart (j + 1)).kernel (F x) =
 jetFlowFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) (j + 1) ∧
 B x = jetFlowLocalEncode
 (jetFlowBetaFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)) ∧
 (∀ x ∈ U, ‖F x‖ ≤ jetFlowDecay ^ (j + 1) * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2) ∧
 (∀ x ∈ U,
 let V := (JetKernel.localize p (infraredScale D j)
 ((jetFlowHistoryAdd H j x.2).localCoefficients j)).add
 (jetFlowFrom G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)
 ENNReal.ofReal ‖B x‖ ≤ ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) *
 (ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) +
 ENNReal.ofReal (2 * (C.c₁ / C.cΓ)) * V.normAt C.κ C.ρ (infraredScale D j)) *
 V.normAt C.κ C.ρ (infraredScale D j)) ∧
 (∀ x y: JetFlowVariables (E 0) j, x ∈ U → y ∈ U → x.2 = y.2 →
 ‖F x - F y‖ ≤ jetFlowDecay ^ (j + 1) * ‖x.1 - y.1‖) ∧
 (∀ (x: JetFlowVariables (E 0) j) (u: ℕ → E 0), x ∈ U →
 (∀ n, (u n, x.2) ∈ U) →
 Filter.Tendsto u Filter.atTop (nhds x.1) →
 Filter.Tendsto (fun n => F (u n, x.2)) Filter.atTop (nhds (F x)) ∧
 Filter.Tendsto (fun n => B (u n, x.2)) Filter.atTop (nhds (B x)))
```

* Constants and quantifier scope: C, shells, history, horizon and epsilon are
 the displayed parameters; the bounds have no degree or range dependence.
* Domain: `jetFlowAnalyticPolydisc` gives the strict prescribed-history disc
 and the independent irrelevant-input radius `3*cS*epsilon`.
* Initial physical input: the linear R₀ estimate sends E(V₀)<epsilon into
 this chart domain.
* Analyticity: `AnalyticOnNhd` for both actual recursion models F and B.
* Identification: the first quantified clause identifies F and B everywhere
 in the polydisc with `jetFlowFrom` and `jetFlowBetaFrom`.
* Uniform bounds: the next two clauses are the flow bounds at those
 same independent initial inputs and histories.
* Truncation error: the same-history Lipschitz clause supplies
 `2^{-alpha*(j+1)}*3*cS*E(V₀-V₀^(N,R))` after the linear R₀ estimate.
* Truncation limit: the final clause handles every convergent initial-input
 approximation inside the disc, hence degree/range truncations. Analytic
 derivative-limit arguments use the displayed joint analyticity and bounds.
* Assumption scope: this predicate is not proved, and no declaration of this release takes it as a
 premise; the sampled form `JetFlowProposition5StatementWithSampling` is in
 `JetKernelFlowSamplingStatements.lean`.
-/
