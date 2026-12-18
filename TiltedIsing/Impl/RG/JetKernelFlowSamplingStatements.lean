-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-! # The flow bounds for the sampled recursion

The statements use the same coefficients, charts and derivative bounds
as the circular flow statements. The Taylor sampling kernel is a parameter.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The two conclusions of the flow bounds for the actual canonical
flow. I_h is bounded through j+1; beta_h uses shells h through j.
The norm on the beta right side remains the actual full input norm,
including the prescribed local endpoint. ENNReal retains finiteness. -/
@[expose] noncomputable def JetFlowTheorem1StatementWithSampling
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

/-- Start the canonical recursion at an independently variable irrelevant I₀. This avoids
inserting a second R₀ into the derivative with respect to I₀. -/
@[expose] noncomputable def jetFlowFromWithSampling
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I₀ : JetKernel p) : ℕ → JetKernel p
  | 0 => I₀
  | h + 1 => ((G.integration h ((JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).add (jetFlowFromWithSampling G D H I₀ h))).normalize
        (H.normalization h)).trim D (h + 1)

/-- The beta readout for the same independently variable I₀. -/
@[expose] noncomputable def jetFlowBetaFromWithSampling
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I₀ : JetKernel p) (h : ℕ) : JetLocalCoefficients :=
  let V := (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
    (jetFlowFromWithSampling G D H I₀ h)
  (((G.integration h V).normalize (H.normalization h)).add
    ((V.normalize (H.normalization h)).smul (-1))).localReadout (infraredScale D (h + 1))

/-- A statement on an exact normed presentation
of the kernels. The local and normalization variables both participate in
the second derivative. F and B represent the ACTUAL flow on a neighborhood,
so they cannot be arbitrary maps with merely the desired derivative bounds.
The initial-leaf differences are also identified at the zero-initial point.
C is the common short-memory constant and is chosen before the data. -/
@[expose] noncomputable def JetFlowProposition2StatementWithSampling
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
      (chart (j + 1)).kernel (F x) = jetFlowFromWithSampling G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) (j + 1) ∧
      B x = jetFlowLocalEncode (jetFlowBetaFromWithSampling G D (jetFlowHistoryAdd H j x.2)
        ((chart 0).kernel (x₀ + x.1)) j)) ∧
    DifferentiableAt ℂ F 0 ∧ DifferentiableAt ℂ B 0 ∧
    DifferentiableAt ℂ (fderiv ℂ F) 0 ∧
    (∀ v : E 0, ‖fderiv ℂ F 0 (v, 0)‖ ≤ jetFlowDecay ^ (j + 1) * ‖v‖) ∧
    (∀ v : E 0, ‖fderiv ℂ B 0 (v, 0)‖ ≤ CMark * jetFlowDecay ^ j * ‖v‖) ∧
    ‖F 0 - F (-x₀, 0)‖ ≤ jetFlowDecay ^ (j + 1) * (3 * C.cS * δ) ∧
    (chart (j + 1)).kernel (F (-x₀, 0)) =
      jetFlowFromWithSampling G D H (JetKernel.zero p) (j + 1) ∧
    ‖B 0 - B (-x₀, 0)‖ ≤ CMark * δ * jetFlowDecay ^ j ∧
    B (-x₀, 0) = jetFlowLocalEncode (jetFlowBetaFromWithSampling G D H (JetKernel.zero p) j) ∧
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

/-- On the same exact normed carrier: joint analyticity on the open history/initial polydisc,
uniform flow and beta bounds, and uniform initial-input truncation
continuity. The latter is the physical bound
`2^{-α(j+1)} 3 cS E(V₀-V₀⁽ᴺᴿ⁾)` after the linear R₀ estimate.
This is a statement to be proved, not an asserted dependency.
`F,B` represent the actual recursion everywhere on the polydisc. -/
@[expose] noncomputable def JetFlowProposition5StatementWithSampling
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
        jetFlowFromWithSampling G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) (j + 1) ∧
      B x = jetFlowLocalEncode
        (jetFlowBetaFromWithSampling G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)) ∧
    (∀ x ∈ U, ‖F x‖ ≤ jetFlowDecay ^ (j + 1) * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2) ∧
    (∀ x ∈ U,
      let V := (JetKernel.localize p (infraredScale D j)
        ((jetFlowHistoryAdd H j x.2).localCoefficients j)).add
          (jetFlowFromWithSampling G D (jetFlowHistoryAdd H j x.2) ((chart 0).kernel x.1) j)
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
theorem jetFlowFrom_eq_irrelevantFlowWithSampling
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    jetFlowFromWithSampling G D H (V₀.trim D 0) h = G.irrelevantFlow D H V₀ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change ((G.integration h ((JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).add _)).normalize _).trim D (h + 1) = _
    rw [ih]
    rfl

end TiltedIsing.Impl.RG
