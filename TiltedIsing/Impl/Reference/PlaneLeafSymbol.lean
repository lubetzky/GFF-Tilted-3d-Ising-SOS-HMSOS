-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDerivativeFactor
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import Mathlib.Tactic

/-! # The routed integrand of a matching as a product of shell multipliers and leaf symbols

Step (b4) of the plane readout, piece 3.  For a fixed derivative labelling of all slots, the product
over the lines of the routed spectra, times the derivative factors of the retained legs, times the
readouts of the incoming blocks, is `(√Δ/s)^q` times the product over the lines of the shell
multipliers at the adapted momenta `chartInv (referenceWickAngularMomentum m_e)` times the product
over the blocks of the leaf symbol terms: the readout of the block at its slot momenta weighted by
the derivative factors of all its slots.  The leaf symbol term is the plane counterpart of the
lattice leaf symbol `JetKernel.symbol`, in which every leg carries its jet multiplier. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The leaf symbol term of an incoming block with labelled derivatives `d` at its occurrences:
the readout at the slot momenta `μ`, weighted by the derivative factor of every occurrence. -/
@[expose] noncomputable def planeLeafSymbolTerm (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    {v : Fin (r + 1)} (U : VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (d : Fin (f v) → List (Fin 2)) (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane) : ℂ :=
  (∏ l : Fin (f v), planeDerivFactor P hs (μ (.inl l)) (d l)) * planeLeafReadout P hs U μ

/-- The derivative factors of all occurrences: the black and white ends of the lines, and the
retained legs. -/
theorem prod_slot_derivFactor (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (σ : Equiv.Perm (Fin q)) (mm : Fin q → ReferenceSamplingPlane)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    (∏ v : Fin (r + 1), ∏ l : Fin (f v),
        planeDerivFactor P hs (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l)) =
      (∏ e : Fin q, planeDerivFactor P hs (mm e) (planeBlackDirs pick dirs (σ e)) *
          planeDerivFactor P hs (-mm e) (planeWhiteDirs pick dirs e)) *
        ∏ a : Fin t, planeDerivFactor P hs (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2) := by
  rw [← Fintype.prod_sigma' (fun v (l : Fin (f v)) => planeDerivFactor P hs
      (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l))]
  rw [← pick.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have heta : ∀ x, pick.symm ⟨(pick x).1, (pick x).2⟩ = x := fun x => pick.symm_apply_apply x
  simp only [planeLegMomentum, heta, Sum.elim_inl, Sum.elim_inr]
  have hb : ∏ i : Fin q, planeDerivFactor P hs (mm (σ.symm i)) (planeBlackDirs pick dirs i) =
      ∏ e : Fin q, planeDerivFactor P hs (mm e) (planeBlackDirs pick dirs (σ e)) := by
    rw [← Equiv.prod_comp σ (fun i => planeDerivFactor P hs (mm (σ.symm i))
      (planeBlackDirs pick dirs i))]
    simp
  rw [Finset.prod_mul_distrib, ← hb]
  ring

/-- The product over the lines of the routed spectra, in terms of the shell multipliers at the
adapted momenta and the derivative factors of the two ends. -/
theorem prod_planeWickSpectrum_eq (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (χ : Fin q → Bool) (dB dW : Fin q → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) :
    ∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (dB (σ e)) (dW e) (mm e) =
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (mm e)))) *
        ∏ e : Fin q, (planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (mm e) (dB (σ e)) *
          planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (-mm e) (dW e)) := by
  simp_rw [planeWickSpectrum_eq_deriv, planeSpectrumEquiv_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The plane integrand of a matching, as a product of shell multipliers and leaf symbol terms. -/
theorem routed_integrand_eq_leafSymbols (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (χ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :
    ((∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
          (planeWhiteDirs pick dirs e) (mm e)) *
      ∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v) =
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (mm e)))) *
        ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
          (planeLegMomentum pick keepSource σ mm κ v) := by
  rw [prod_planeWickSpectrum_eq]
  have h := prod_slot_derivFactor (packet7C3Parameters D) (planeHalf_pos D) pick keepSource σ mm κ dirs
  unfold planeLeafSymbolTerm
  have hsplit : (∏ v : Fin (r + 1), ((∏ l : Fin (f v), planeDerivFactor (packet7C3Parameters D)
        (planeHalf_pos D) (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l)) *
        planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v))) =
      (∏ v : Fin (r + 1), ∏ l : Fin (f v), planeDerivFactor (packet7C3Parameters D)
        (planeHalf_pos D) (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v) := Finset.prod_mul_distrib
  rw [hsplit, h]
  ring

/-- The routed readout term of a connected colour-matched matching, with the derivative factors of the
retained legs, in the form of the lattice routed integral: the constant `sign σ * s^(2n) * (√Δ/s)^q`
times the loop-momentum integral of the shell multipliers at the adapted momenta of the routed
lines and of the leaf symbol terms of the blocks. -/
theorem planeRoutedReadoutTerm_mul_retained_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e) :
    (∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        planeRoutedReadoutTerm D g j A pick root χ ψ dirs keepSource U κ σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q *
            ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
                (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
                ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k e)))) *
              ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
                (planeLegMomentum pick keepSource σ
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
              ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  unfold planeRoutedReadoutTerm
  rw [dite_eq_left hc, dite_eq_left hm]
  have hint : (∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        ∫ k, (∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) =
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q *
        ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
                (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
                ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k e)))) *
              ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
                (planeLegMomentum pick keepSource σ
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
              ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have h := routed_integrand_eq_leafSymbols D g j pick keepSource χ dirs σ
      ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
        (retainedCharge (retainedVertex pick keepSource) κ) k) κ U
    calc _ = ((∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v) := by ring
      _ = _ := h
      _ = _ := by ring
  rw [mul_left_comm _ (((Equiv.Perm.sign σ : ℤ) : ℂ)), mul_left_comm _
    ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root}), hint]

end

end TiltedIsing.Impl.Reference.Packet7R1
