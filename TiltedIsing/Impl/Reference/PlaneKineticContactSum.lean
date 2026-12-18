-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneKineticContactSymbol
import Mathlib.Tactic

/-! # Summing the native readout of the sampled quadratic contacts -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Two signed local-symbol sums on the sampled momentum axis determine the signed
sum of the undivided native kinetic contacts. The symbol difference cancels the
constant term before the normalization by the physical two-leg factor. -/
theorem planeKineticContact_hasSum_of_localSymbols
    (D : AdaptedInfraredCutoffData) (w : Fin 2) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hU : ∀ l (i k : Fin (deg l)), (U l).Integrable (fun x =>
      ((x (.inl k) - x (.inl i)).2 : ℂ)))
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l))
    (S₁ S₀ : ℂ) :
    let P := packet7C3Parameters D
    let a := jetQuadraticLabels w
    let chi := (planeColourOfLabel D (jetWhiteLabel w)).1
    let loc (p : ℝ × ℝ) (l : I) :=
      (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelLoc D deg col dirs U 2 l a (fun _ => p)
    HasSum (loc (P.chart (0, 1))) S₁ →
    HasSum (loc 0) S₀ →
    HasSum (fun l => nativePositionContactAmplitude (m := 0) (trim l)
      nativePositionTrimGeometryP (col l) 1 (U l) (nativePositionKineticLabel chi 1))
      ((S₁ - S₀) / (-(Complex.I * (P.sqrtDisc : ℂ)))) := by
  classical
  intro P a chi loc h₁ h₀
  let c : ℂ := -(Complex.I * (P.sqrtDisc : ℂ))
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'))
  have hrow (n : ℕ) (β : Fin n → Bool × Bool) (ds : Fin n → List (Fin 2))
      (V : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
      (hV : ∀ i k : Fin n, V.Integrable (fun x => ((x (.inl k) - x (.inl i)).2 : ℂ)))
      (tr : NativePositionTrim n 0 ds) :
      (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        (planeLabelLoc D (fun _ : Unit => n) (fun _ => β) (fun _ => ds) (fun _ => V)
          2 () a (fun _ => P.chart (0, 1)) -
         planeLabelLoc D (fun _ : Unit => n) (fun _ => β) (fun _ => ds) (fun _ => V)
          2 () a (fun _ => 0)) =
      c * nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β 1 V
        (nativePositionKineticLabel chi 1) := by
    by_cases hn : n = 2
    · subst n
      simpa only [Complex.ofReal_one, mul_one, c] using
        planeLabelLoc_secondSlope_eq_nativeContact D w β ds V (hV 0 1) tr 1
    · have hlab : nativePositionLocalWordLabels.degree 0 (nativePositionKineticLabel chi 1) = 2 := rfl
      simp [planeLabelLoc, nativePositionContactAmplitude, hlab, hn]
  have hterm (l : I) : loc (P.chart (0, 1)) l - loc 0 l =
      c * nativePositionContactAmplitude (m := 0) (trim l)
        nativePositionTrimGeometryP (col l) 1 (U l) (nativePositionKineticLabel chi 1) := by
    rw [show loc (P.chart (0, 1)) l - loc 0 l = _ * (_ - _) from
      (mul_sub _ _ _).symm]
    exact hrow (deg l) (col l) (dirs l) (U l) (hU l) (trim l)
  have hh := (h₁.sub h₀).mul_left c⁻¹
  rw [div_eq_mul_inv, mul_comm]
  refine hh.congr_fun fun l => ?_
  change _ = c⁻¹ * (loc (P.chart (0, 1)) l - loc 0 l)
  rw [hterm, inv_mul_cancel_left₀ hc]

end TiltedIsing.Impl.Reference.Packet7R1
