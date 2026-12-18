-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceValueStep
import Mathlib.Tactic

/-! # Weighted coefficient envelopes for the physical source recursion -/

public section

namespace TiltedIsing.Impl.RG

/-- A coefficient of the raw source field, with its complete degree. -/
abbrev HmsosSampledSourceCoefficient :=
  Σ n : ℕ, (Fin n → JetLeg) × (Fin n → ℤ × ℤ)

/-- Absolute coefficient majorants on the source disc. The weight is
evaluated at the same output degree, labels and positions as the coefficient. -/
@[expose] def HmsosSampledSourceValueEnvelope
    (G : ℂ → SourceRGRawKernel) (R : ℝ) (w : HmsosSampledSourceCoefficient → ℝ) : Prop :=
  ∃ A : HmsosSampledSourceCoefficient → ℝ,
    (∀ i, 0 ≤ A i) ∧ Summable (fun i => w i * A i) ∧
    ∀ i t, t ∈ Metric.ball (0 : ℂ) R → ‖G t i.1 i.2.1 i.2.2‖ ≤ A i * ‖t‖

/-- Each signed contracted series on the disc has a derivative majorant.
The anchored successor weight counts those masses. The ordinary base
value is summed separately at each output coefficient. -/
structure HmsosSampledSourceWeightedDiscMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (G U : ℂ → SourceRGRawKernel) (R : ℝ) (ζ : ℂ)
    (w : HmsosSampledSourceCoefficient → ℝ) where
  self (i : HmsosSampledSourceCoefficient) :
    HmsosSampledSourceDiscMass R
      (fun z : JetKernelOneStepCanonicalSelfIndex => fun t =>
        sourceRGRawColorContraction g 1 z.datum (fun _ => G t) i.1 i.2.1 i.2.2)
      (fun z t => sourceRGRawColorContraction g 1 z.datum (fun _ => U t) i.1 i.2.1 i.2.2)
  branch (i : HmsosSampledSourceCoefficient) :
    HmsosSampledSourceDiscMass R
      (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => fun t =>
        (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
          sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => G t) i.1 i.2.1 i.2.2)
      (fun z t => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ l : Fin (z.1 + 2),
        sourceRGRawColorContraction g (z.1 + 2) z.2
          (Function.update (fun _ => G t) l (U t)) i.1 i.2.1 i.2.2)
  summable : Summable fun i =>
    (w i * ‖ζ⁻¹‖ ^ (i.1 / 2)) * ((∑' l, (self i).mass l) + ∑' l, (branch i).mass l)

/-- The coefficient envelope propagates through the actual normalized
recursion. The carry charges the incoming envelope and each signed
contraction charges its normalized outgoing mass. This keeps all
positions and field degrees in the summability statement
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceValueEnvelope_succ_of_weightedDiscMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {R : ℝ} (hR : 0 < R) (w w' : HmsosSampledSourceCoefficient → ℝ)
    (hw' : ∀ i, 0 ≤ w' i)
    {C : ℝ} (hC : 0 ≤ C)
    (hcarry : ∀ i, w' i * ‖(H.normalization j)⁻¹‖ ^ (i.1 / 2) ≤ C * w i) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ (t • a))
    let U (t : ℂ) : SourceRGRawKernel := fun m b y => deriv (fun z => G z m b y) t
    HmsosSampledSourceValueEnvelope (fun t => δ (t • a)) R w →
    HmsosSampledSourceWeightedDiscMass (sourceRGPairing D shells j) G U R (H.normalization j) w' →
    HmsosSampledSourceValueEnvelope
      (fun t => sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) (t • a)) R w' := by
  intro δ V G U hValues B
  obtain ⟨A, hA, hSum, hvalue⟩ := hValues
  let Z (i : HmsosSampledSourceCoefficient) := ‖(H.normalization j)⁻¹‖ ^ (i.1 / 2)
  let S (i : HmsosSampledSourceCoefficient) := (∑' l, (B.self i).mass l) + ∑' l, (B.branch i).mass l
  have hS (i : HmsosSampledSourceCoefficient) : 0 ≤ S i :=
    add_nonneg
      (tsum_nonneg ((B.self i).mass_nonneg hR))
      (tsum_nonneg ((B.branch i).mass_nonneg hR))
  have hZ i : 0 ≤ Z i := pow_nonneg (norm_nonneg _) _
  have hCarrySum : Summable (fun i => (w' i * Z i) * A i) :=
    (hSum.mul_left C).of_nonneg_of_le
      (fun i => mul_nonneg (mul_nonneg (hw' i) (hZ i)) (hA i))
      (fun i => (mul_le_mul_of_nonneg_right (hcarry i) (hA i)).trans_eq (mul_assoc _ _ _))
  refine ⟨fun i => Z i * (A i + S i), fun i => mul_nonneg (hZ i) (add_nonneg (hA i) (hS i)), ?_, ?_⟩
  · exact (hCarrySum.add B.summable).congr fun i => by dsimp only [S, Z]; ring
  · intro i t ht
    exact coefficientRgPhysicalSourceFieldDifference_succ_value_le_of_signedDiscMass
      D shells H V₀ δ₀ a j i.1 i.2.1 i.2.2 h₀ hR (hvalue i) (B.self i) (B.branch i) t ht

/-- The same disc masses used to propagate weighted values justify
the marked derivative of the actual contracted step at zero
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceContractedDerivative_of_weightedDiscMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {R : ℝ} (hR : 0 < R) (w : HmsosSampledSourceCoefficient → ℝ) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ (t • a))
    let U (t : ℂ) : SourceRGRawKernel := fun m b y => deriv (fun z => G z m b y) t
    HmsosSampledSourceWeightedDiscMass (sourceRGPairing D shells j) G U R (H.normalization j) w →
    CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j := by
  intro δ V G U B
  apply coefficientRgPhysicalSourceContractedDerivative_of_discMass D shells H V₀ δ₀ a j h₀
  intro n α x
  exact ⟨R, hR, ⟨⟨B.self ⟨n, α, x⟩⟩, ⟨B.branch ⟨n, α, x⟩⟩⟩⟩

end TiltedIsing.Impl.RG
