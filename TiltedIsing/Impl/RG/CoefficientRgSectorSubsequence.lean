-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
public import TiltedIsing.Impl.RG.InterfaceSectorHeightCylinders
import Mathlib.Topology.Sequences

/-! # Compactness and equal-density identification in a prescribed sector -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology MeasureTheory Lozenge Transfer
open scoped Classical

private theorem sectorSuccPNat_tendsto : Tendsto Nat.succPNat atTop atTop :=
  tendsto_atTop_atTop_of_monotone Nat.succPNat_strictMono.monotone
    fun n => ⟨n.natPred, (PNat.succPNat_natPred n).ge⟩

private theorem sectorNatPred_tendsto : Tendsto PNat.natPred atTop atTop :=
  tendsto_atTop_atTop_of_monotone PNat.natPred_strictMono.monotone
    fun n => ⟨n.succPNat, (Nat.natPred_succPNat n).ge⟩

/-- Inputs after exact conditioning on the target counts (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]).
The subsequence comparison concerns the actual canonical pressure laws
evaluated at the limiting tuned logarithmic weights. -/
structure CoefficientRgSectorSubsequenceInputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (u : ℕ+ → ℝ × ℝ) (P : ℕ+ → Measure PlaneHoneycombMatching)
    (density : Fin 3 → ℝ) : Prop where
  compact : IsCompact U
  eventualWeights : ∀ᶠ n in atTop, u n ∈ U
  counts : ∀ i : Fin 3,
    Tendsto (fun n => (P n).real {M | M.val (blackVertex (0, 0)) = i})
      atTop (𝓝 (density i))
  comparison : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v (hv : v ∈ U),
    Tendsto (fun k => u (φ k).succPNat) atTop (𝓝 v) →
      TiltedIsing.ConvergesLocally (fun k : ℕ+ => (P (φ k.natPred).succPNat).map matchingHeight)
        ((data.law v hv).measure.map matchingHeight)
  equalDensity : ∀ v w (hv : v ∈ U) (hw : w ∈ U),
    (∀ i, lozengeOrientationDensity (data.law v hv) i =
      lozengeOrientationDensity (data.law w hw) i) → data.law v hv = data.law w hw
  mixing : ∀ v (hv : v ∈ U), HmsosMixingLozengeLaw (data.law v hv)

/-- Every cluster law of the tuned weights has the limiting sector density.
One-site orientation probabilities are recovered from rooted height
cylinders (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorSubsequence_density_of_inputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP}
    {u : ℕ+ → ℝ × ℝ} {P : ℕ+ → Measure PlaneHoneycombMatching}
    {density : Fin 3 → ℝ} (h : CoefficientRgSectorSubsequenceInputs data u P density)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × ℝ} (hv : v ∈ U)
    (hu : Tendsto (fun k => u (φ k).succPNat) atTop (𝓝 v)) (i : Fin 3) :
    lozengeOrientationDensity (data.law v hv) i = density i := by
  let L := data.law v hv
  haveI : IsProbabilityMeasure L.measure := L.probability
  let E : Set ((ℤ × ℤ) → Fin 3) := {f | f (0, 0) = i}
  have hE : MeasurableSet E := by
    change MeasurableSet ((fun f : (ℤ × ℤ) → Fin 3 => f (0, 0)) ⁻¹' ({i} : Set (Fin 3)))
    exact (measurable_pi_apply (0, 0)) (measurableSet_singleton i)
  have ht := interfaceSectorOrientation_baseConvergence_of_heightCylinders
    (fun k : ℕ+ => P (φ k.natPred).succPNat) L.measure (h.comparison φ hφ v hv hu)
    {(0, 0)} (fun _ => i)
  simp only [Finset.mem_singleton, forall_eq] at ht
  change Tendsto (fun k : ℕ+ => ((P (φ k.natPred).succPNat).map
    interfaceSectorOrientationField) E) atTop
    (𝓝 ((L.measure.map interfaceSectorOrientationField) E)) at ht
  simp only [Measure.map_apply measurable_interfaceSectorOrientationField hE] at ht
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top L.measure
    (interfaceSectorOrientationField ⁻¹' E))).tendsto.comp ht
  change Tendsto
    (fun k : ℕ+ => (P (φ k.natPred).succPNat).real {M | M.val (blackVertex (0, 0)) = i})
    atTop (𝓝 (lozengeOrientationDensity L i)) at hreal
  have hidx : Tendsto (fun k : ℕ+ => (φ k.natPred).succPNat) atTop atTop :=
    sectorSuccPNat_tendsto.comp
      (hφ.tendsto_atTop.comp sectorNatPred_tendsto)
  exact tendsto_nhds_unique hreal ((h.counts i).comp hidx)

/-- All compact-weight subsequences select the same canonical law by the
equal-density clause. The full sequence converges on rooted-height
cylinders and the selected canonical law is mixing (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorLocalLimit_of_subsequenceInputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP}
    {u : ℕ+ → ℝ × ℝ} {P : ℕ+ → Measure PlaneHoneycombMatching}
    {density : Fin 3 → ℝ} (h : CoefficientRgSectorSubsequenceInputs data u P density) :
    ∃ (v : ℝ × ℝ) (hv : v ∈ U), (∀ i, lozengeOrientationDensity (data.law v hv) i = density i) ∧
      HmsosMixingLozengeLaw (data.law v hv) ∧
      TiltedIsing.ConvergesLocally (fun n => (P n).map matchingHeight)
        ((data.law v hv).measure.map matchingHeight) := by
  have hweights : ∀ᶠ k : ℕ in atTop, u k.succPNat ∈ U :=
    sectorSuccPNat_tendsto.eventually h.eventualWeights
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    h.compact.tendsto_subseq' (x := fun k => u k.succPNat) hweights.frequently
  have hd := coefficientRgSectorSubsequence_density_of_inputs h hφ hv hlim
  refine ⟨v, hv, hd, h.mixing v hv, fun A η => ?_⟩
  let E : Set (ℤ × ℤ → ℤ) := {g | ∀ x ∈ A, g x = η x}
  let f (n : ℕ+) := ((P n).map matchingHeight) E
  let z := ((data.law v hv).measure.map matchingHeight) E
  change Tendsto f atTop (𝓝 z)
  suffices hnat : Tendsto (fun k : ℕ => f k.succPNat) atTop (𝓝 z) by
    simpa only [Function.comp_def, PNat.succPNat_natPred] using
      hnat.comp sectorNatPred_tendsto
  by_contra hf
  obtain ⟨S, hS, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hf
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hψweights : ∃ᶠ k in atTop, u (ψ k).succPNat ∈ U :=
    (hψ.tendsto_atTop.eventually hweights).frequently
  obtain ⟨w, hw, χ, hχ, hχlim⟩ :=
    h.compact.tendsto_subseq' (x := fun k => u (ψ k).succPNat) hψweights
  have hψχ := hψ.comp hχ
  have hwd := coefficientRgSectorSubsequence_density_of_inputs h hψχ hw hχlim
  have he := h.equalDensity w v hw hv (fun i => (hwd i).trans (hd i).symm)
  have hlocal := h.comparison (ψ ∘ χ) hψχ w hw hχlim A η
  rw [he] at hlocal
  have ht : Tendsto (fun k : ℕ => f (ψ (χ k)).succPNat) atTop (𝓝 z) := by
    simpa only [Function.comp_def, Nat.natPred_succPNat] using
      hlocal.comp sectorSuccPNat_tendsto
  obtain ⟨k, hk⟩ := (ht.eventually hS).exists
  exact hψbad (χ k) hk

/-! ## Statement

The actual canonical pressure-law family supplies equal-density uniqueness
and mixing. The finite orientation count limit determines the density of
each cluster law through the conditional canonical subsequence comparison.
The tuned weights lie eventually in one compact set. Every subsequence
that stays outside a cylinder neighborhood has a further convergent weight
subsequence and therefore enters that neighborhood. The argument uses the
same canonical laws for comparisons from different winding sequences.
-/

end TiltedIsing.Impl.RG
