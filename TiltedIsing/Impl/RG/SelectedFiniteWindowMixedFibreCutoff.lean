-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice

/-! # The two-mark prepared word at a fixed period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The two-mark keep branch uses one field division. Convergence of these raw
cuts and a common engineering price give the cutoff-free grouped table on
the same signed word fibres. -/
theorem finiteWindowMixedFibre_cutoff_of_pricedRawCuts
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] [Countable I]
    (T κ ρ R a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R) (ha : 0 < a)
    (p : I → SectorWord 2) (hp : ∀ i, 0 < (p i).1) (heven : ∀ i, Even (p i).1)
    (ζ : α → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0)
    (ν : α → ∀ i, VM (p i).1 2) (ν₀ : ∀ i, VM (p i).1 2)
    (v : α → ∀ q : SectorWord 2, VM q.1 2) (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let lift (q : SectorWord 2) (i : p ⁻¹' {q}) : VM (p i.val).1 2 → VM q.1 2 :=
      cast (congrArg (fun y : SectorWord 2 => VM y.1 2) (show p i.val = q from i.property))
    let dirs (i : I) := selectedPlaneDirections ∘ (p i).2.1
    let row (z : ℂ) (u : ∀ i, VM (p i).1 2) (i : I) := z⁻¹^((p i).1/2) • u i
    let E (i : I) := (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e i
    (∀ᶠ t in l, ρ * Real.sqrt (‖(ζ t)⁻¹‖/2) ≤ a ∧
      ∀ i, nativeJetMass T κ a R R (dirs i) (ν t i) ≤ e i) →
    (∀ i, Tendsto (fun t => VectorMeasure.etvDist (ν t i) (ν₀ i)) l (𝓝 0)) →
    (∀ᶠ t in l, ∀ q F, MeasurableSet F →
      HasSum (fun i : p ⁻¹' {q} => lift q i (row (ζ t) (ν t) i.val) F) (v t q F)) →
    ∃ z : ∀ q : SectorWord 2, VM q.1 2,
      (∀ q F, MeasurableSet F →
        HasSum (fun i : p ⁻¹' {q} => lift q i (row ζ₀ ν₀ i.val) F) (z q F)) ∧
      (∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (z q) ≤
          ∑' i : p ⁻¹' {q}, E i.val) ∧
      (∀ᶠ t in l, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v t q) ≤
          ∑' i : p ⁻¹' {q}, E i.val) ∧
      ∀ q, 0 < q.1 → Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
        ∂(v t q - z q).variation) l (𝓝 0) := by
  intro lift dirs row E hPrice hLim hSigned
  have hFinite (i : I) : e i < ⊤ := (ENNReal.le_tsum i).trans_lt he
  have hDivPrice : ∀ᶠ t in l, ∀ i,
      nativeJetMass T κ ρ (R/2) (R/2) (dirs i) (row (ζ t) (ν t) i) ≤ E i := by
    filter_upwards [hPrice] with t ht i
    letI : IsFiniteMeasure (ν t i).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
        (hp i) (dirs i) (ν t i) ((ht.2 i).trans_lt (hFinite i))
    have hKeep : 3 ≤ (p i).1/2 + (ordinaryJetOrder (dirs i) + 2) := by
      obtain ⟨k,hk⟩ := heven i
      have hi := hp i
      omega
    exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (hp i) (heven i)
      (.keep hKeep) () T κ ρ R a hR hκ hρ.le (ζ t) ht.1 (ν t i) (e i) (ht.2 i)
  have hDivLimit (i : I) :
      Tendsto (fun t => VectorMeasure.etvDist (row (ζ t) (ν t) i) (row ζ₀ ν₀ i)) l (𝓝 0) := by
    have hMass := nativeJetMass_limit_le_of_fixedTorus_etvDist (hp i) T κ a R (dirs i)
      (fun t => ν t i) (ν₀ i) (e i) (hPrice.mono fun _ ht => ht.2 i) (hLim i)
    have hv := isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (hp i) (dirs i) (ν₀ i) (hMass.trans_lt (hFinite i))
    exact seed_etvDist_smul_tendsto ((hζ.inv₀ hζ₀).pow ((p i).1/2)) hv (hLim i)
  have hE : (∑' i, E i) < ⊤ := by
    change (∑' i, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e i) < ⊤
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he
  obtain ⟨z,hz,_,hBound,hMoving,hConverges⟩ :=
    finiteWindowPreparedFibre_cutoff_of_rowLimits T κ ρ (R/2) hκ.le hρ (half_pos hR)
      p hp (fun t => row (ζ t) (ν t)) (row ζ₀ ν₀) v E hE hSigned hDivPrice hDivLimit
  exact ⟨z,hz,hBound,hMoving,hConverges⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
