-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeUnaryRows
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
public import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
import Mathlib.Tactic

/-! # Summing the signed unary subset rows at fixed square-chart weights -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The plateau certificate required by the square-chart connected reconstruction. -/
@[expose] def Packet7R1PlateauCapAt (G : AdaptedInfraredCutoffData) (j : ℕ) (δ : ℝ) : Prop :=
  jetEnlargedSamplingRadius G (j+1) ≤ δ

private theorem unary_tsum_sigma_le {I : Type*} {J : I → Type*} [∀ i, Fintype (J i)]
    (a : (i : I) → J i → ℝ≥0∞) (C : ℝ≥0∞) (b : I → ℝ≥0∞)
    (h : ∀ i, (∑ k, a i k) ≤ C * b i) :
    (∑' p : Σ i, J i, a p.1 p.2) ≤ C * ∑' i, b i := by
  rw [ENNReal.tsum_sigma, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => (tsum_fintype _).trans_le (h i)

/-- Sum the pretrim unary rows over all incoming labels. The degree weight
and spatial exponent are fixed. The two inputs use the same contraction
densities and retained projections. -/
theorem nativeJetLatticeUnaryFamily_pretrim_le_of_density
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (T κ ρ r Γ : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 0 < ρ) (hΓ : 0 ≤ Γ) (ζ : ℂ)
    (hζ : ‖ζ‖ ≤ 17/16) (hGram : Γ ≤ (ρ/4)^2)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (d : ∀ i (K : NativeUnarySubset (f i)), Fin K.val.card → List (Fin 2))
    (keep : ∀ i (K : NativeUnarySubset (f i)), Fin K.val.card → Fin (f i))
    (lost : ∀ i, NativeUnarySubset (f i) → ℕ)
    (hlost : ∀ i K, ordinaryJetOrder (d i K) + lost i K = ordinaryJetOrder (dirs i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ∀ i, NativeUnarySubset (f i) → ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hU : ∀ i K, (U i).Integrable (D i K))
    (hD : ∀ i K x, ‖D i K x‖ₑ ≤ ENNReal.ofReal
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f i-K.val.card)) : ℝ) *
        Γ^((f i-K.val.card)/2) * r^((f i-K.val.card)/2 + lost i K))) :
    (∑' p : Σ i, NativeUnarySubset (f i), nativeJetMass T κ ρ (r/2) r (d p.1 p.2)
      (nativeJetLatticeUnaryRow p.2 (keep p.1 p.2) ζ (U p.1) (D p.1 p.2))) ≤
      ENNReal.ofReal (64*Γ/ρ^2) * nativeJetFamilyMass f T κ ρ r r dirs U := by
  classical
  have hReserve : ρ * Real.sqrt (‖ζ‖/2) + ρ/4 ≤ ρ := by
    have hs : Real.sqrt (‖ζ‖/2) ≤ 3/4 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hs hρ.le]
  refine unary_tsum_sigma_le
    (fun i K => nativeJetMass T κ ρ (r/2) r (d i K)
      (nativeJetLatticeUnaryRow K (keep i K) ζ (U i) (D i K)))
    (ENNReal.ofReal (64*Γ/ρ^2)) (fun i => nativeJetMass T κ ρ r r (dirs i) (U i)) ?_
  intro i
  letI := hSlots i
  exact nativeJetLatticeUnaryRows_pretrim_le_of_density (hf i) T κ ρ r Γ hκ hr hρ hΓ ζ
    hReserve hGram (dirs i) (d i) (keep i) (lost i) (hlost i) (U i) (D i) (hU i)
    (fun K => Filter.Eventually.of_forall (hD i K))

/-- The unary operation takes the signed difference before taking variation. -/
theorem nativeJetLatticeUnaryRow_sub {f m : ℕ} (K : NativeUnarySubset f)
    (keep : Fin K.val.card → Fin f) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hU : U.Integrable D) (hV : V.Integrable D) :
    nativeJetLatticeUnaryRow K keep ζ (U-V) D =
      nativeJetLatticeUnaryRow K keep ζ U D - nativeJetLatticeUnaryRow K keep ζ V D := by
  unfold nativeJetLatticeUnaryRow
  split_ifs
  · simp
  · rw [nativeJetRetainedContraction_sub keep U V D hU hV, smul_sub]

end TiltedIsing.Impl.Reference.Packet7R1
