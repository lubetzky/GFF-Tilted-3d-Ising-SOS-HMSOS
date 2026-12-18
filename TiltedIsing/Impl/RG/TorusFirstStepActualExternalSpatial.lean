-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # The actual external profile on the physical torus -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- The ordinary or once differentiated external symbol evaluated
on the same modes as the actual Grassmann Fourier transform. -/
@[expose] noncomputable def torusFirstStepActualExternalSymbol {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (j : Fin 2)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℂ :=
  let p := torusFirstStepActualModeMomentum y η
  kasteleynSymbol D.cutoff.weights p ^ (j : ℕ) *
    firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) p

/-- In the gauge of a local lift the external profile on the actual
slow Fourier modes is the twisted periodization of the planar kernel.
The inverse orientation character is forced by the sign of the actual
mode momentum (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_actualExternal_eq_localImageSum {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (j : Fin 2) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    τ x * ((n : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
      torusFirstStepActualExternalSymbol D y j η * η (-(x : HexCoord ⧸ Γ))) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j) x := by
  intro Γ n τ
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j
  obtain ⟨_, a, ha, hext⟩ := torusFirstStepPlanarKernelWeightedSummability D.cutoff.weights D.cutoff
    D.profile rfl D.insideFourierBoundary D.radius_le_half
  have hf := hext j
  let symbol (p : ℝ × ℝ) := kasteleynSymbol D.cutoff.weights p ^ (j : ℕ) *
    firstIntegrationExternalCutoffSymbol D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) p
  have hf₀ : Summable (fun z => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
      apply le_mul_of_one_le_left (norm_nonneg _)
      apply Real.one_le_exp
      exact mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hfr : Summable (fun z => ‖f (-z)‖) := hf₀.comp_injective (Equiv.neg HexCoord).injective
  have hfourier (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
      (∑' z : HexCoord, f (-z) *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
      symbol (-p) := by
    rw [← (Equiv.neg HexCoord).tsum_eq (fun z : HexCoord => f (-z) *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ)))]
    simp_rw [Equiv.neg_apply, neg_neg, torusFirstStep_momentumPairing_neg_both]
    apply firstStepExternalKernel_lattice_fourier D j D.externalSupportInsideFourierBoundary hf₀
    apply Set.mem_prod.mpr
    exact ⟨Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.fst_neg, abs_neg] using hp.1)),
      Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.snd_neg, abs_neg] using hp.2))⟩
  have hcard : Fintype.card (HexCoord ⧸ Γ) = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [← torusFirstStep_reflectedImageCovariance Γ τ f x,
    infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ
      (torusFirstStepOrientationCharacter_norm y) (fun z => f (-z)) hfr
      (fun p => symbol (-p)) hfourier, hcard, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  have hw := (torusFirstStep_actualMode_planeWave (T := T) y η x).symm
  change τ x * η (-(x : HexCoord ⧸ Γ)) =
    Complex.exp (Complex.I *
      (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ)) at hw
  rw [torusFirstStepActualExternalSymbol]
  change τ x * ((n : ℂ)⁻¹ * (symbol (torusFirstStepActualModeMomentum y η) *
      η (-(x : HexCoord ⧸ Γ)))) = _
  calc
    _ = (n : ℂ)⁻¹ * (symbol (torusFirstStepActualModeMomentum y η) *
        (τ x * η (-(x : HexCoord ⧸ Γ)))) := by ring
    _ = _ := by
      rw [hw]
      simp only [torusFirstStepActualModeMomentum, Γ, τ, torusFirstStep_momentumPairing_neg_both]

end TiltedIsing.Impl.RG
