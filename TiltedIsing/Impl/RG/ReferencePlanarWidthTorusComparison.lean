-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthPotentialBounds
public import TiltedIsing.Impl.RG.ReferencePlanarTorusFixedExponent
public import TiltedIsing.Impl.RG.ReferencePlanarLocalConvergence
import Mathlib.Tactic

/-! # Fixed-width torus comparison

The comparison constants may depend on the fixed Gaussian width. The side is
`w * T`; the lower side restrictions disappear in the infinite-volume limit.
This is an intermediate estimate toward the planar endpoint.
-/

public section
open MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- The all-order torus bounds hold uniformly in the side for every fixed
positive Gaussian width. -/
theorem referencePlanar_widthTorusComparison (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)] (hT : 0 < T),
        1 ≤ T → 1 ≤ w * T → ∀ (M : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
        (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h + (n : ℤ) ≤ M →
          let m := referenceUV_torusSteinerInputMass (w * T) (Fact.out : 0 < w * T)
            (referencePlanar_widthTorusPotential T w hT hw) M h n κ
              (referenceUV_fermionFugacity ε h)
          let ζ := referenceUV_sourceFugacity ρ h
          let τ := referenceUV_uvNormScale h
          τ * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal K ∧
          τ * referenceUV_uvJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal (K + d)) ∧
        (∀ (h : ℤ) (n p : ℕ), 0 ≤ h → h + ((n + p : ℕ) : ℤ) ≤ M →
          referenceUV_torusNormalizedCutoffDifference (w * T) (Fact.out : 0 < w * T) M h
            (n + p) n (referencePlanar_widthTorusPotential T w hT hw) κ ε ρ
              (ENNReal.ofReal γ) ≤ ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ)^n)) := by
  obtain ⟨κ, hκ, Hκ⟩ := referencePlanar_torusComparison_fixedExponent
  obtain ⟨vInf, v₁, v₂, hInf, h₁, h₂, hv⟩ :=
    referencePlanar_widthTorusPotential_bounds w κ hw hκ.le
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, hρ, C, hC, A, hA, hs, hb, H⟩ := Hκ ε hε hsmall
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, _, H⟩ := H vInf v₁ v₂ hInf h₁ h₂
  refine ⟨ρ, hρ, γ₀, hγ₀, K, hK, d, hd, ?_⟩
  intro T _ _ hT hT₁ hside M γ hγ hγ₀'
  exact H (w * T) Fact.out hside M _ (hv T hT hT₁) γ hγ hγ₀'

/-- The periodized width-dependent potential product is continuous on the
configuration space. This is the continuity input to the selection-density
comparison. -/
theorem referencePlanar_widthTorusPotentialProduct_continuous {r q : ℕ}
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) :
    Continuous (referencePlanar_barePotential (r := r) (q := q)
      (fun y => referencePlanar_widthTorusPotential T w hT hw
        (referenceUV_toSquareTorus (w * T) y))) := by
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < w * T) := ⟨mul_pos hw hT⟩
  obtain ⟨vInf, v₁, v₂, _, _, _, hv⟩ :=
    referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hq : Continuous (referenceUV_toSquareTorus (w * T)) :=
    ((AddCircle.continuous_mk' (w * T)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (w * T)).comp continuous_snd)
  have hp := (hv T hT hT₁).continuous.comp hq
  unfold referencePlanar_barePotential
  apply continuous_finsetProd
  intro i _
  exact hp.comp ((continuous_apply _).sub (continuous_apply _))

/-- At fixed configuration, the periodized interaction product converges to
the full planar width-dependent interaction product. -/
theorem referencePlanar_widthPotentialProduct_tendsto {r q : ℕ}
    (w : ℝ) (hw : 0 < w) (x : ReferenceUVBarePositions r q) :
    Tendsto (fun L : ℝ => referencePlanar_barePotential
      (referencePlanar_widthPeriodicLift w L) x) atTop
      (𝓝 (referencePlanar_barePotential (referencePlanar_widthPotential w) x)) := by
  unfold referencePlanar_barePotential
  exact tendsto_finsetProd _ fun i _ =>
    referencePlanar_widthPeriodicLift_tendsto w hw _

/-- The untruncated selected densities converge at each configuration as the
side grows. The fixed cutoff and coupling order are retained. -/
theorem referencePlanar_widthSelectedDensity_tendsto {r q f : ℕ} [Nonempty (Fin (r + q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    Tendsto (fun k => referencePlanar_barePotential
        (referencePlanar_widthPeriodicLift w (referencePlanar_side k)) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity
        (referenceUV_spatialBand (referencePlanar_side k) (referencePlanar_side_pos k)
          M h n) x) atTop
      (𝓝 (referencePlanar_widthSelectedDensity w χ s j h n x)) := by
  have hp := (referencePlanar_widthPotentialProduct_tendsto w hw x).comp
    referencePlanar_side_tendsto
  have hl := (referencePlanar_bareSelection χ s j).bandLogDensity_tendsto
    (fun k => referenceUV_spatialBand (referencePlanar_side k) (referencePlanar_side_pos k) M h n)
    (referencePlanar_spatialBand h n) x
    (fun c d => referencePlanar_spatialBand_tendsto M h n hM c d)
  exact hp.mul hl

end TiltedIsing.Impl.RG
