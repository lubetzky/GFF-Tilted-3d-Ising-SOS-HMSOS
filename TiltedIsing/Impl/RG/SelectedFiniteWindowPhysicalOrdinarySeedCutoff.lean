-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages

/-! # Removing the cutoff from ordinary words at the physical period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At the fixed physical period, the actual compensated ordinary words
converge in signed variation. The limiting kinetic row remains at that
period and uses the cutoff limit of the actual incoming ratio. -/
theorem finiteWindow_auxiliaryCompensatedMeasure_physicalCutoff_of_ratio
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D/2)*L) (g : ℝ)
    (z : ℂ) (hζ : 1+z ≠ 0)
    (hZ : Tendsto (fun N : ℕ => zAt ⟨D,L,zero_lt_one.trans_le hL,N⟩ g 0) atTop (𝓝 z)) :
    ∃ V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0,
      ∀ p : AuxiliaryCompensatedWord,
        let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
        let T := (packet7InitialRadius D/2)*L
        Tendsto (fun N => VectorMeasure.etvDist
          (auxiliaryCompensatedMeasure (w N) g T (zAt (w N) g 0) p)
          (auxiliaryCompensatedLimitMeasure D g T z V p)) atTop (𝓝 0) := by
  obtain ⟨κ,hκ,V,H⟩ := finiteWindow_auxiliarySeedSpatialPassages_of_cutoffRatio D hL hSize g z hζ hZ
  refine ⟨V,?_⟩
  intro p w T
  cases p with
  | inl p =>
    let : Nonempty (Slots (auxiliaryCompensatedDegree (.inl p)) 0) :=
      ⟨.inl ⟨0,by change 0 < 2*(p.1+1); omega⟩⟩
    have h := (H (.inl p)).2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun N => ?_
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ.le)
  | inr v =>
    let s := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
    let K := nativeCenteredC3KineticCoefficient Q s T 0 1 a v
    let Z (N : ℕ) := zAt (w N) g 0
    let b (r : ℂ) := (-(1+r)⁻¹)*r
    have hScale (r : ℂ) :
        (-(1+r)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 r a v = b r • K := by
      rw [centeredC3KineticCoefficient_linear Q s T 0 r a v, smul_smul]
    let : IsFiniteMeasure K.variation := pinnedKineticCoefficient_finite _ _ _
    have hb : Tendsto (fun N => b (Z N)) atTop (𝓝 (b z)) :=
      ((tendsto_const_nhds.add hZ).inv₀ hζ).neg.mul hZ
    have h := seedSpatial_smul_tendsto (fun _ => 1) (fun N => b (Z N)) (b z) (fun _ => K) K hb
      (by simp [measure_lt_top])
      (by simp only [sub_self,VectorMeasure.variation_zero,lintegral_zero_measure,tendsto_const_nhds])
    change Tendsto (fun N => VectorMeasure.etvDist
      ((-(1+Z N)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 (Z N) a v)
      ((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 z a v)) atTop (𝓝 0)
    simp only [hScale]
    simpa only [lintegral_one, VectorMeasure.etvDist] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
