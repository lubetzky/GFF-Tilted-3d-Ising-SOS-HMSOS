-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureFatFields
public import TiltedIsing.Impl.RG.SosRgTemperatureLocality
public import TiltedIsing.Impl.RG.SosRgTemperatureTranslation
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import TiltedIsing.Impl.RG.HmsosRgInputThinCount
import Mathlib.Tactic

/-! # Assembling one admissible native SOS slice -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter Topology
open scoped Classical ENNReal

/-- Assemble the full admissibility record at one active inverse
temperature. The quantitative fields use the common majorant `ε` and
the compact shape constant `C`. The translation premise is the native
torus coefficient equality on the entire admitted shape collection. -/
@[expose] noncomputable def sosRgTemperatureSlice_of_nativeFields
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hβ : 0 < β) (hR : 2 ≤ historyRadius β) (cutoff : ℕ)
    (C cstar : ℝ) (hC : 1 ≤ C) (hcstar : 0 < cstar)
    (hshape : ∀ T ∈ sosRgTemperatureTori K β cutoff, rgTorusShapeNorm T ≤ C)
    (ε : ℝ → ℝ) (hε : 0 < ε β) (hεlim : Tendsto ε atTop (𝓝 0))
    (hplanar : ∀ P : RGPlanarPattern,
      let p := sosRGPlanarParts β P
      let m := (rgPlanarPatternSize P : ℝ)
      p.1.toReal = p.2.1.toReal + p.2.2.toReal ∧
      p.2.1.toReal ≤ Real.exp (-(1/4 : ℝ) * β^(2/5 : ℝ) * m) ∧
      p.2.2.toReal ≤ Real.exp (ε β * m))
    (htorus : ∀ T (hT : T ∈ sosRgTemperatureTori K β cutoff) (P : RGTorusPattern T),
      let p := sosRgTemperatureTorusParts K hK β cutoff T hT P
      let m := (rgTorusPatternSize P : ℝ)
      p.1.toReal = p.2.1.toReal + p.2.2.toReal ∧
      p.2.1.toReal ≤ Real.exp (-(1/4 : ℝ) * β^(2/5 : ℝ) * m) ∧
      p.2.2.toReal ≤ Real.exp (ε β * m))
    (hplanarGeometry : ∀ P : RGPlanarPattern, sosRgTemperaturePlanarFat β P →
      2 * Real.sqrt β ≤ (rgPlanarPatternSize P : ℝ) ∧
      IsFatSupportPattern ⟨ε β, hε⟩
        ⟨historyRadius β / 2, by linarith⟩ P.1)
    (hplanarCount : ∀ root m, ((rgPlanarRootedPatterns root m
      (sosRgTemperaturePlanarFat β)).ncard : ℝ) ≤ Real.exp (ε β * m))
    (htorusGeometry : ∀ T (hT : T ∈ sosRgTemperatureTori K β cutoff)
      (P : RGTorusPattern T), sosRgTemperatureTorusFat K hK β cutoff T hT P →
      2 * Real.sqrt β ≤ (rgTorusPatternSize P : ℝ) ∧
      rgIsFatTorusPattern T P ⟨ε β, hε⟩ ⟨historyRadius β / 2, by linarith⟩)
    (htorusCount : ∀ T (hT : T ∈ sosRgTemperatureTori K β cutoff) root m,
      ((rgTorusRootedPatterns T root m (sosRgTemperatureTorusFat K hK β cutoff T hT)).ncard : ℝ) ≤
        Real.exp ((ε β + C / (T.scale : ℝ)) * m))
    (hbulk : ∀ T (hT : T ∈ sosRgTemperatureTori K β cutoff) (P : RGTorusPattern T),
      (rgTorusPatternSize P : ℝ) < cstar * (T.scale : ℝ) →
      ∃ Q : RGPlanarPattern,
        (∀ e, e ∈ P.1 ↔ ∃ f ∈ Q.1.1, e = rgPlanarEdgeOrbit T f) ∧
        rgTorusPatternSize P = rgPlanarPatternSize Q ∧
        sosRgTemperatureTorusParts K hK β cutoff T hT P = sosRGPlanarParts β Q)
    (htranslation : ∀ T (hT : T ∈ sosRgTemperatureTori K β cutoff) (P Q : RGTorusPattern T),
      rgTorusTranslationRelated T P Q →
      (sosRgTemperatureTorusParts K hK β cutoff T hT P).1.toReal =
        (sosRgTemperatureTorusParts K hK β cutoff T hT Q).1.toReal) :
    RGAdmissible (ℝ × ℝ) := by
  let planar := sosRGPlanarParts β
  let torus := sosRgTemperatureTorusParts K hK β cutoff
  let pFat := sosRgTemperaturePlanarFat β
  let tFat := sosRgTemperatureTorusFat K hK β cutoff
  have atβ : ∀ {b : ℝ}, b ∈ ({β} : Set ℝ) → b = β := fun h => h
  refine {
    parameterRange := K
    parameterRange_compact := hK.1
    betaRange := {β}
    beta_positive := fun b hb => (atβ hb).symm ▸ hβ
    tori := sosRgTemperatureTori K β cutoff
    shapeConstant := C
    shapeConstant_pos := zero_lt_one.trans_le hC
    bounded_shape := hshape
    diagonalTori := sosRgTemperatureDiagonalTori K β cutoff
    contains_diagonal := sosRgTemperatureTori_contains_diagonal K β cutoff
    planarCoefficient := fun _ _ P => (planar P).1.toReal
    torusCoefficient := fun _ _ T hT P => (torus T hT P).1.toReal
    planar_translation_invariant := fun _ _ _ _ P Q h =>
      congrArg (fun p : ENNReal × ENNReal × ENNReal => p.1.toReal)
        (sosRgTemperaturePlanarParts_translation β hR P Q h)
    torus_translation_invariant := fun _ _ _ _ => htranslation
    torusWeight_positive := fun _ _ _ _ T hT M => sosRgTemperatureCompletion_pos K hK β cutoff T hT M.1
    c₀ := 1/4
    C₀ := 20736
    c₀_pos := by norm_num
    C₀_pos := by norm_num
    epsilon := ε
    epsilon_pos := fun _ hb => (atβ hb).symm ▸ hε
    epsilon_tendsto_zero := hεlim
    fatRadius := historyRadius
    fatRadius_pos := fun _ hb => (atβ hb).symm ▸ (by linarith : 0 < historyRadius β)
    fatRadius_tendsto_top := witnessPowerScale_atTop (by norm_num)
    fatSize := fun b => 2 * Real.sqrt b
    fatSize_lower := fun b _ => by nlinarith [Real.sqrt_nonneg b]
    planarThin := fun _ _ P => ¬ pFat P
    planarFat := fun _ _ => pFat
    planar_classified := fun _ _ _ _ P => (Classical.em (pFat P)).symm
    torusThin := fun _ _ T hT P => ¬ tFat T hT P
    torusFat := fun _ _ => tFat
    torus_classified := fun _ _ _ _ T hT P => (Classical.em (tFat T hT P)).symm
    planarThinEnvelope := fun _ _ P => (planar P).2.1.toReal
    planarFatEnvelope := fun _ _ P => (planar P).2.2.toReal
    torusThinEnvelope := fun _ _ T hT P => (torus T hT P).2.1.toReal
    torusFatEnvelope := fun _ _ T hT P => (torus T hT P).2.2.toReal
    planar_fat_envelope_support := fun _ _ _ _ _ h => h
    torus_fat_envelope_support := fun _ _ _ _ _ _ _ h => h
    planar_envelopes_nonneg := fun _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    planar_coefficient_envelope := fun _ _ _ _ P => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, (hplanar P).1]
    planar_thin_envelope := fun b hb _ _ P => (atβ hb).symm ▸ (hplanar P).2.1
    planar_fat_envelope := fun b hb _ _ P => (atβ hb).symm ▸ (hplanar P).2.2
    planar_thin_root_count := fun _ _ _ _ root m => by
      exact_mod_cast hmsosRgPlanar_all_count root m (fun P => ¬ pFat P)
    planar_fat_size := fun b hb _ _ P hf => (atβ hb).symm ▸ (hplanarGeometry P hf).1
    planar_fat_shape := ?_
    planar_fat_root_count := fun _ hb _ _ root m => (atβ hb).symm ▸ hplanarCount root m
    torus_envelopes_nonneg := fun _ _ _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    torus_coefficient_envelope := fun _ _ _ _ T hT P => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, (htorus T hT P).1]
    torus_thin_envelope := fun _ hb _ _ T hT P => (atβ hb).symm ▸ (htorus T hT P).2.1
    torus_fat_envelope := fun _ hb _ _ T hT P => (atβ hb).symm ▸ (htorus T hT P).2.2
    torus_thin_root_count := ?_
    torus_fat_size := fun _ hb _ _ T hT P hf => (atβ hb).symm ▸ (htorusGeometry T hT P hf).1
    torus_fat_shape := ?_
    torus_fat_root_count := fun _ hb _ _ T hT root m => (atβ hb).symm ▸ htorusCount T hT root m
    cstar := cstar
    cstar_pos := hcstar
    planarLift := fun T hT P hs => Classical.choose (hbulk T hT P hs)
    planarLift_projects := fun T hT P hs => (Classical.choose_spec (hbulk T hT P hs)).1
    planarLift_size := fun T hT P hs => (Classical.choose_spec (hbulk T hT P hs)).2.1
    common_bulk_coefficients := fun _ _ _ _ T hT P hs =>
      congrArg (fun p : ENNReal × ENNReal × ENNReal => p.1.toReal)
        (Classical.choose_spec (hbulk T hT P hs)).2.2 }
  · intro b hb _ _ P hf
    obtain rfl := atβ hb
    exact (hplanarGeometry P hf).2
  · intro _ _ _ _ T hT root m
    obtain ⟨n, a, b, _, _, _, _, hL⟩ := sosRgTemperatureTori_nativeScales K β cutoff T hT
    have h := hmsosRgRootedPatternCount T n a b hL root m (fun P => ¬ tFat T hT P)
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    exact h'.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  · intro b hb _ _ T hT P hf
    obtain rfl := atβ hb
    exact (htorusGeometry T hT P hf).2

end TiltedIsing.Impl.RG
