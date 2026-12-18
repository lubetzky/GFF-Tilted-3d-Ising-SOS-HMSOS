-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredEvenCutoff
public import TiltedIsing.Impl.RG.FirstIntegrationExternalKernels
public import TiltedIsing.Impl.RG.SelectedPatchMatrix
import Mathlib.Tactic

/-! # Reality of the actual first-integration kernels and matrices

See the proof of Proposition 5.16 [`prop:infrared-input`]. Reflection-conjugation of the Fourier symbols implies
reality of their inverse transforms; the finite transformation uses the
real weighted Kasteleyn blocks and the real identity complement.
-/

public section
open Classical MeasureTheory
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

theorem firstIntegration_symbol_conj (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    kasteleynSymbol w (-k) = conj (kasteleynSymbol w k) := by
  simp only [kasteleynSymbol,Prod.fst_neg,Prod.snd_neg,map_add,map_mul,
    Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,map_neg]
  congr 2 <;> congr 1 <;> push_cast <;> ring

/-- Reality from the actual Fourier integral, including its real normalization. -/
theorem firstIntegrationInverse_real {f : ℝ × ℝ → ℂ}
    (hf : ∀ k, f (-k) = conj (f k)) (x : ℝ × ℝ) :
    conj (shellInverseFourierInterpolation f x) = shellInverseFourierInterpolation f x := by
  let F : ℝ × ℝ → ℂ := fun k =>
    f k*Complex.exp (Complex.I*(momentumPairing k x : ℂ))
  have he (k : ℝ × ℝ) : conj (F k) = F (-k) := by
    dsimp [F]
    rw [map_mul,← hf,← Complex.exp_conj]
    congr 2
    simp [momentumPairing]
    ring
  change conj (((((2*Real.pi)^2 : ℝ)⁻¹)) • ∫ k, F k ∂(volume.prod volume)) =
    (((2*Real.pi)^2 : ℝ)⁻¹) • ∫ k, F k ∂(volume.prod volume)
  rw [RCLike.conj_smul,← integral_conj]
  simp_rw [he]
  rw [integral_neg_eq_self]

theorem firstIntegrationNormalizedInverse_real {f : ℝ × ℝ → ℂ}
    (hf : ∀ k, f (-k) = conj (f k)) (x : ℤ × ℤ) :
    conj (normalizedFourierInverse f x) = normalizedFourierInverse f x := by
  have hs (k : ℝ × ℝ) : -k ∈ momentumSquare ↔ k ∈ momentumSquare := by
    simp only [momentumSquare,Set.mem_prod,Set.mem_Icc,Prod.fst_neg,Prod.snd_neg]
    constructor <;> intro h <;> constructor <;> constructor <;> linarith [h.1.1,h.1.2,h.2.1,h.2.2]
  have hr := firstIntegrationInverse_real
    (f := momentumSquare.indicator f) (fun k => by
      by_cases hk : k ∈ momentumSquare <;> simp [Set.indicator,hk,hs,hf])
    ((x.1 : ℝ),(x.2 : ℝ))
  convert hr using 1 <;>
    simp [normalizedFourierInverse,shellInverseFourierInterpolation,momentumPairing,
      Set.indicator,mul_ite,ite_mul]

theorem firstIntegrationEvenFastKernel_real (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    conj (firstIntegrationFastKernel (firstIntegrationEvenCutoff D) x) =
      firstIntegrationFastKernel (firstIntegrationEvenCutoff D) x := by
  apply firstIntegrationNormalizedInverse_real
  intro k
  simp [firstIntegrationFastMultiplier,firstIntegrationEvenCutoff,
    firstIntegration_symbol_conj,firstIntegrationEvenProfile_even]

theorem firstIntegrationExternalCutoffSymbol_conj (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ∀ q, ζ (-q) = conj (ζ q)) (d : ℝ) (k : ℝ × ℝ) :
    firstIntegrationExternalCutoffSymbol w ζ d (-k) =
      conj (firstIntegrationExternalCutoffSymbol w ζ d k) := by
  have hp : liquidRootMinus w = -liquidRootPlus w := by
    ext <;> simp [liquidRootPlus,liquidRootMinus]
  have h₁ : d⁻¹ • (-k-liquidRootPlus w) = -(d⁻¹ • (k-liquidRootMinus w)) := by
    rw [hp]; module
  have h₂ : d⁻¹ • (-k-liquidRootMinus w) = -(d⁻¹ • (k-liquidRootPlus w)) := by
    rw [hp]; module
  simp [firstIntegrationExternalCutoffSymbol,firstIntegrationRescaledSymbol,h₁,h₂,hζ,add_comm]

theorem firstIntegrationExternalKernel_real (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ∀ q, ζ (-q) = conj (ζ q))
    (d : ℝ) (j : Fin 2) (x : ℤ × ℤ) :
    conj (firstIntegrationExternalKernel w ζ d j x) =
      firstIntegrationExternalKernel w ζ d j x := by
  apply firstIntegrationInverse_real
  intro k
  rw [firstIntegration_symbol_conj,firstIntegrationExternalCutoffSymbol_conj w hζ]
  simp

/-- The actual finite Kasteleyn transformation has real coefficients. -/
theorem selectedPatchMatrix_real {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (i j : Fin n) :
    conj (selectedPatchMatrix S w i j) = selectedPatchMatrix S w i j := by
  simp only [selectedPatchMatrix]
  split_ifs <;> simp

theorem selectedPatchMatrix_det_real {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) :
    conj (selectedPatchMatrix S w).det = (selectedPatchMatrix S w).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact selectedPatchMatrix_real S w i j

end TiltedIsing.Impl.RG
