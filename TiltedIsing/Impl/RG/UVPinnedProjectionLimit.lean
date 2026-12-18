-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeProjectionReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Fixed-period cutoff convergence of the signed pinned UV projection -/

public section

open Filter MeasureTheory Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters

/-- Every positive even retained Fourier coefficient has a fixed-period
cutoff limit independent of the upper dilation. This is the bounded
test of the restored native measure, transported to coordinates. -/
theorem packet9UV_projectionV2_nativePinned_tendsto
    {f m r : ℕ} [Nonempty (Fin (r+m))] (hf : 2 ≤ f) (heven : Even f)
    {L T w : ℝ} (hL : 0 < L) (hT : 0 < T) [Fact (0 < T)]
    (hT₁ : 1 ≤ T) (hw : 0 < w)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (n : Fin f → ℤ × ℤ) (v : Fin m → ℤ × ℤ) :
    let q (P : ℝ) := fun i => if !(α i).2 then adaptedMode P (n i) else -adaptedMode P (n i)
    let p (P : ℝ) : Fin m → ℝ × ℝ := fun i => (2*Real.pi/P*(v i).1, 2*Real.pi/P*(v i).2)
    ∃ z : ℂ, ∀ top : NativeUVC3TopDilation,
      Tendsto (fun M : ℕ => projectionV2 L (q L) (p L)
        (packet9UVNativeCellMeasure L (L/T)
          (nativeUVC3TopCoefficient T w hT hw top 0 M r χ α
            (packet8UVNativeAnchor (by omega))))) atTop (𝓝 z) := by
  intro q p
  let j : Fin f ⊕ Fin m := packet8UVNativeAnchor (by omega)
  let K := ({w} : Set ℝ)
  have hK : IsCompact K := isCompact_singleton
  have hp : K ⊆ Set.Ioi 0 := by
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ hw
  let ws : K := ⟨w, Set.mem_singleton _⟩
  let V := nativeUVTorusPotential T w hT hw
  let k := Sum.elim (q T) (p T)
  let phase := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => Complex.exp
    (Complex.I * ((∑ i, ((k i).1 * (x i).1 + (k i).2 * (x i).2)) : ℝ))
  have hPhase : Continuous phase := by
    dsimp [phase]
    fun_prop
  have hNorm (x) : ‖phase x‖ ≤ 1 := by
    dsimp [phase]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  obtain ⟨z, hz⟩ := nativeUVC3TopFullCoefficient_pair_tendsto_on_compact (r := r) K hK hp
    ε hε hsmall ws T hT hT₁ hf χ α j phase hPhase.measurable 1 hNorm
  let A : ℂ := (f.factorial : ℂ) * (L : ℂ)^2 / ((L : ℂ)^(2*f) * (T : ℂ)^2)
  refine ⟨A*z, fun top => ((hz top).const_mul A).congr ?_⟩
  intro M
  let μ := nativeUVC3TopCoefficient T w hT hw top 0 M r χ α j
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hV : Continuous V := (hPot T hT hT₁).continuous
  let : IsFiniteMeasure μ.variation := topCoefficient_finiteVariation T hT w hw
    hV top 0 M χ α j
  have hPin := nativeUVC3TopCoefficient_pin_ae (r := r) T w hT hw hV top 0 M χ α j
  have hRead := projectionV2_nativeCellMeasure_eq_restored_pair heven (by omega : 0 < f+m)
    hL hT n (fun i => !(α i).2) v μ hPin
  have hRestore := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT w hw hV top 0 M χ α j
  change projectionV2 L (q L) (p L) (packet9UVNativeCellMeasure L (L/T) μ) =
    A * ∫ᵛ y, phase y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]
    at hRead
  rw [← hRestore] at hRead
  exact hRead.symm

end TiltedIsing.Impl.RG.Weak51
