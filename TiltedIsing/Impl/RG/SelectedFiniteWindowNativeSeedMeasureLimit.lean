-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCompensatedMeasure
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Native measure limits of the compensated auxiliary seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- Removing the cutoff and physical period from an auxiliary seed word
at fixed evaluation period gives the native bare plane coefficient and
the native kinetic subtraction at that evaluation period. -/
theorem finiteWindow_auxiliaryCompensatedMeasure_tendsto_native_of_seedCutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (hζ : 1 + z ≠ 0)
    (U V : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0) :
    let t := packet7InitialRadius D/2
    let S := {L : ℝ // max 1 t⁻¹ ≤ L}
    let l := (atTop : Filter S).curry (atTop : Filter ℕ)
    let w (x : S × ℕ) : Window :=
      ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D)
      f hf β (U f hf β) (V f hf β)) →
    Tendsto (fun x => zAt (w x) g 0) l (𝓝 z) →
    ∀ T p, Tendsto (fun x => VectorMeasure.etvDist
        (auxiliaryCompensatedMeasure (w x) g T (zAt (w x) g 0) p)
        (cast (congrArg (fun f => VM f 0)
          (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv p))
          (nativeCenteredZeroMeasure z ((g : ℂ)/(Q.discriminant : ℂ)) U
            (nativeCenteredC3KineticCoefficient Q t T 0 z a)
            (auxiliaryCompensatedWordNativeEquiv p)))) l (𝓝 0) := by
  classical
  intro t S l w Q a hNative hZ
  choose ν hFin hLim _ using fun (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) =>
    finiteWindow_auxiliaryPositivePlaneLimit_of_nativeCutoffLimits D g z k n β
      (U (2*(k+1)) (by omega) β) (V (2*(k+1)) (by omega) β) (hNative _ _ _)
  intro T p
  rw [auxiliaryCompensatedLimitMeasure_eq_native_of_seedCutoffLimits D g z ν U V
    hLim hNative T p]
  have hInv := (tendsto_const_nhds.add hZ).inv₀ hζ
  cases p with
  | inl p =>
    obtain ⟨k,n,β⟩ := p
    let F (u : ℂ) := auxiliaryPositiveBareWordFactor D g u k n β
    have hF : Tendsto (fun x => F (zAt (w x) g 0)) l (𝓝 (F z)) := by
      unfold F auxiliaryPositiveBareWordFactor
      exact (tendsto_const_nhds.mul (hInv.pow _)).mul tendsto_const_nhds
    let o : Slots (2*(k+1)) 0 := .inl ⟨0, by omega⟩
    let M (x : S × ℕ) := (lift (w x) (n+1) Fin.elim0 β o).plane
    let dil (x : Pos (2*(k+1)) 0) := t • x
    have hD : Tendsto (fun x => VectorMeasure.etvDist ((M x).map dil)
        ((ν k n β).map dil)) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim k n β)
        (fun _ => bot_le) (fun _ => etvDist_map_le_of_measurable _ (measurable_const_smul _) _ _)
    let := hFin k n β
    let : IsFiniteMeasure ((ν k n β).map dil).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    change Tendsto (fun x => VectorMeasure.etvDist
      (F (zAt (w x) g 0) • (M x).map dil) (F z • (ν k n β).map dil)) l (𝓝 0)
    simpa only [lintegral_one, VectorMeasure.etvDist] using
      seedSpatial_smul_tendsto (fun _ => 1) _ _ (fun x => (M x).map dil) ((ν k n β).map dil) hF
        (by simpa only [lintegral_one] using measure_lt_top ((ν k n β).map dil).variation univ)
        (by simpa only [lintegral_one, VectorMeasure.etvDist] using hD)
  | inr v =>
    let K := nativeCenteredC3KineticCoefficient Q t T 0 1 a v
    let b (u : ℂ) := (-(1+u)⁻¹)*u
    have hb : Tendsto (fun x => b (zAt (w x) g 0)) l (𝓝 (b z)) := hInv.neg.mul hZ
    have hK : IsFiniteMeasure K.variation := pinnedKineticCoefficient_finite _ _ _
    let := hK
    have h := seedSpatial_smul_tendsto (fun _ => 1) _ _ (fun _ => K) K hb
      (by simpa only [lintegral_one] using measure_lt_top K.variation univ)
      (by simp only [sub_self, VectorMeasure.variation_zero, lintegral_zero_measure, tendsto_const_nhds])
    have hScale (u : ℂ) : (-(1+u)⁻¹) • nativeCenteredC3KineticCoefficient Q t T 0 u a v =
        b u • K := by
      rw [centeredC3KineticCoefficient_linear Q t T 0 u a v, smul_smul]
    change Tendsto (fun x => VectorMeasure.etvDist
      ((-(1+zAt (w x) g 0)⁻¹) • nativeCenteredC3KineticCoefficient Q t T 0
        (zAt (w x) g 0) a v)
      ((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q t T 0 z a v)) l (𝓝 0)
    simp only [hScale]
    simpa only [lintegral_one, VectorMeasure.etvDist] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
