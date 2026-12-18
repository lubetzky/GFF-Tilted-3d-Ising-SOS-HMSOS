-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedMeasurePrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeSeedBridge
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Native identification of the exhausted auxiliary seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Removing the auxiliary period at each window gives compensated plane
words whose cutoff-first limit is the explicit native prepared seed.
The field division and the signed kinetic subtraction are both retained. -/
theorem finiteWindow_auxiliaryCompensatedPlaneSeed_tendsto_native_of_cutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ)
    (A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0) :
    let t := packet7InitialRadius D/2
    let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (x : Side × ℕ) : Window :=
      ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
    let Z (x : Side × ℕ) := zAt (w x) g 0
    let X (x : Side × ℕ) (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
      (lift (w x) (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map (fun y => t • y)
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
        nativeCenteredKineticPositions
    let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
      ((g : ℂ)/(Q.discriminant : ℂ)) A kin)
    (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
      (A f hf β) (B f hf β)) →
    1+z ≠ 0 → Tendsto Z l (𝓝 z) →
    ∀ p, Tendsto (fun x => VectorMeasure.etvDist
      (auxiliaryCompensatedPlaneSeed D g (Z x) (X x) p) (Y p)) l (𝓝 0) := by
  intro t Side l w Z X Q a kin Y hNative hz hZ p
  have hInv := (tendsto_const_nhds.add hZ).inv₀ hz
  rcases p with ⟨k,n,β⟩ | v
  · obtain ⟨ν,hFin,hLim,hEq⟩ :=
      finiteWindow_auxiliaryPositivePlaneLimit_of_nativeCutoffLimits
        D g z k n β (A _ (by omega) β) (B _ (by omega) β) (hNative _ _ _)
    let dil (x : Pos (2*(k+1)) 0) := t • x
    let F (u : ℂ) := auxiliaryPositiveBareWordFactor D g u k n β
    have hMap : Tendsto (fun x => VectorMeasure.etvDist (X x k n β) (ν.map dil)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => zero_le) ?_
      intro x
      exact etvDist_map_le_of_measurable dil (measurable_const_smul _) _ _
    let : IsFiniteMeasure ν.variation := hFin
    have hf : IsFiniteMeasure (ν.map dil).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have hF : Tendsto (fun x => F (Z x)) l (𝓝 (F z)) := by
      unfold F auxiliaryPositiveBareWordFactor
      exact (tendsto_const_nhds.mul (hInv.pow _)).mul tendsto_const_nhds
    have h := seed_etvDist_smul_tendsto hF hf hMap
    change Tendsto (fun x => VectorMeasure.etvDist (F (Z x) • X x k n β)
      (Y (.inl ⟨k,n,β⟩))) l (𝓝 0)
    have hh : Y (.inl ⟨k,n,β⟩) = F z • ν.map dil := by
      change ((1+z)⁻¹ ^ ((2*(k+1))/2) * ((g : ℂ)/(Q.discriminant : ℂ))^(n+1)) •
        A (2*(k+1)) (by omega) β (n+1) = _
      rw [show (2*(k+1))/2 = k+1 by omega]
      exact hEq
    rw [hh]
    exact h
  · let K (u : ℂ) := (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 u v q))).map
          nativeCenteredKineticPositions
    let b (u : ℂ) := (-(1+u)⁻¹)*u
    have hFin : IsFiniteMeasure (K 1).variation :=
      (tendsto_nativeCenteredC3KineticCoefficient_variation Q t 0 1 a v).1
    have hCoeff : K z = z • K 1 := by
      have h1 := (tendsto_nativeCenteredC3KineticCoefficient_variation Q t 0 1 a v).2
      have hz' := (tendsto_nativeCenteredC3KineticCoefficient_variation Q t 0 z a v).2
      have hS := seed_etvDist_smul_tendsto (tendsto_const_nhds (x := z)) hFin
        (show Tendsto (fun T : ℝ => VectorMeasure.etvDist
          (nativeCenteredC3KineticCoefficient Q t T 0 1 a v) (K 1)) atTop (𝓝 0) from h1)
      have hS' : Tendsto (fun T : ℝ => VectorMeasure.etvDist
          (nativeCenteredC3KineticCoefficient Q t T 0 z a v) (z • K 1)) atTop (𝓝 0) := by
        simp only [centeredC3KineticCoefficient_linear Q t _ 0 z a v]
        exact hS
      have hBoth := hz'.add hS'
      rw [zero_add] at hBoth
      apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
      refine le_antisymm (ge_of_tendsto hBoth (.of_forall fun T => ?_)) zero_le
      exact (VectorMeasure.etvDist_triangle (K z)
        (nativeCenteredC3KineticCoefficient Q t T 0 z a v) (z • K 1)).trans_eq
          (congrArg (· + _) (VectorMeasure.etvDist_comm _ _))
    have hb : Tendsto (fun x => b (Z x)) l (𝓝 (b z)) := hInv.neg.mul hZ
    have hConst : Tendsto (fun _ : Side × ℕ => VectorMeasure.etvDist (K 1) (K 1)) l (𝓝 0) := by
      rw [VectorMeasure.etvDist_self]
      exact tendsto_const_nhds
    change Tendsto (fun x => VectorMeasure.etvDist (b (Z x) • K 1) ((-(1+z)⁻¹) • K z))
      l (𝓝 0)
    rw [hCoeff,smul_smul]
    exact seed_etvDist_smul_tendsto hb hFin hConst

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
