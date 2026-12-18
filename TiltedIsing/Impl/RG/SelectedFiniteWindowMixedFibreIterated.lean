-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedFibreCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass

/-! # The two-mark cutoff on the signed physical-period table -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed two-mark table used by the period comparison is the
cutoff limit on each ordered fibre. The engineering price bounds the
finite-cutoff words and that same cutoff-free table. -/
theorem finiteWindowMixedFibre_cutoff_matches_periodWords
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] [Countable I]
    (T κ ρ R a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R) (ha : 0 < a)
    (p : I → SectorWord 2) (hp : ∀ i, 0 < (p i).1) (heven : ∀ i, Even (p i).1)
    (ζ : α → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0)
    (ν : α → ∀ i, VM (p i).1 2) (ν₀ : ∀ i, VM (p i).1 2)
    (v : α → ∀ q : SectorWord 2, VM q.1 2) (V : ∀ q : SectorWord 2, VM q.1 2)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let lift (q : SectorWord 2) (i : p ⁻¹' {q}) : VM (p i.val).1 2 → VM q.1 2 :=
      cast (congrArg (fun y : SectorWord 2 => VM y.1 2) (show p i.val = q from i.property))
    let dirs (i : I) := selectedPlaneDirections ∘ (p i).2.1
    let row (z : ℂ) (u : ∀ i, VM (p i).1 2) (i : I) := z⁻¹^((p i).1/2) • u i
    let E (q : SectorWord 2) :=
      ∑' i : p ⁻¹' {q}, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e i.val
    let signed (u : ∀ i, VM (p i).1 2) (y : ∀ q : SectorWord 2, VM q.1 2) :=
      ∀ q F, MeasurableSet F → HasSum (fun i : p ⁻¹' {q} => lift q i (u i.val) F) (y q F)
    (∀ᶠ t in l, ρ * Real.sqrt (‖(ζ t)⁻¹‖/2) ≤ a ∧
      ∀ i, nativeJetMass T κ a R R (dirs i) (ν t i) ≤ e i) →
    (∀ i, Tendsto (fun t => VectorMeasure.etvDist (ν t i) (ν₀ i)) l (𝓝 0)) →
    (∀ᶠ t in l, signed (row (ζ t) (ν t)) (v t)) →
    signed (row ζ₀ ν₀) V →
    (∀ q, 0 < q.1 →
      nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (V q) ≤ E q) ∧
    (∀ᶠ t in l, ∀ q, 0 < q.1 →
      nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v t q) ≤ E q) ∧
    ∀ q, 0 < q.1 → Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
      ∂(v t q - V q).variation) l (𝓝 0) := by
  intro lift dirs row E signed hRaw hLim hv hV
  obtain ⟨z,hz,hMass,hMoving,hDiff⟩ := finiteWindowMixedFibre_cutoff_of_pricedRawCuts
    T κ ρ R a hκ hρ hR ha p hp heven ζ ζ₀ hζ hζ₀ ν ν₀ v e he hRaw hLim hv
  have hEq : z = V := by
    funext q
    ext F hF
    exact (hz q F hF).unique (hV q F hF)
  exact ⟨hEq ▸ hMass,hMoving,hEq ▸ hDiff⟩

/-- Choose both signed two-mark tables from the priced raw cuts. All
finite cutoffs on the same tail use the same ordered receiving fibres. -/
theorem finiteWindowMixedFibre_exists_cutoff_of_pricedRawCuts
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] [Countable I]
    (T κ ρ R a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R) (ha : 0 < a)
    (p : I → SectorWord 2) (hp : ∀ i, 0 < (p i).1) (heven : ∀ i, Even (p i).1)
    (ζ : α → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0)
    (ν : α → ∀ i, VM (p i).1 2) (ν₀ : ∀ i, VM (p i).1 2)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let dirs (i : I) := selectedPlaneDirections ∘ (p i).2.1
    let row (ζ : ℂ) (u : ∀ i, VM (p i).1 2) (i : I) := ζ⁻¹^((p i).1/2) • u i
    let E (q : SectorWord 2) :=
      ∑' i : p ⁻¹' {q}, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e i.val
    let signed (u : ∀ i, VM (p i).1 2) (y : ∀ q : SectorWord 2, VM q.1 2) :=
      ∀ q F, MeasurableSet F → HasSum (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 2 => VM q.1 2) i.property) (u i.val)) F) (y q F)
    (∀ᶠ t in l, ρ * Real.sqrt (‖(ζ t)⁻¹‖/2) ≤ a ∧
      ∀ i, nativeJetMass T κ a R R (dirs i) (ν t i) ≤ e i) →
    (∀ i, Tendsto (fun t => VectorMeasure.etvDist (ν t i) (ν₀ i)) l (𝓝 0)) →
    ∃ (v : α → ∀ q : SectorWord 2, VM q.1 2) (V : ∀ q : SectorWord 2, VM q.1 2),
      (∀ᶠ t in l, signed (row (ζ t) (ν t)) (v t)) ∧ signed (row ζ₀ ν₀) V ∧
      (∀ q, 0 < q.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (V q) ≤ E q) ∧
      (∀ᶠ t in l, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v t q) ≤ E q) ∧
      ∀ q, 0 < q.1 → Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
        ∂(v t q - V q).variation) l (𝓝 0) := by
  classical
  intro dirs row E signed hPrice hLim
  let C := 4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  have hC : C < ⊤ := by dsimp [C]; finiteness
  have hSigned : ∀ᶠ t in l, ∃ v, signed (row (ζ t) (ν t)) v := by
    filter_upwards [hPrice] with t ht
    have hRow (i : I) : nativeJetMass T κ ρ (R/2) (R/2) (dirs i) (row (ζ t) (ν t) i) ≤ C*e i := by
      letI : IsFiniteMeasure (ν t i).variation := isFiniteMeasure_variation_of_nativeJetMass_lt_top
        T κ a R R hκ.le ha hR (hp i) (dirs i) _ ((ht.2 i).trans_lt ((ENNReal.le_tsum i).trans_lt he))
      have hKeep : 3 ≤ (p i).1/2 + (ordinaryJetOrder (dirs i) + 2) := by
        obtain ⟨k,hk⟩ := heven i
        have hi := hp i
        omega
      exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (hp i) (heven i) (.keep hKeep) ()
        T κ ρ R a hR hκ hρ.le (ζ t) ht.1 (ν t i) (e i) (ht.2 i)
    have hMass : nativeJetFamilyMass (fun i => (p i).1) T κ ρ (R/2) (R/2) dirs (row (ζ t) (ν t)) < ⊤ :=
      (ENNReal.tsum_le_tsum hRow).trans_lt
        (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top hC he)
    obtain ⟨v,hv,_⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p hp dirs (row (ζ t) (ν t)) (fun _ => rfl) hMass
    exact ⟨v,hv⟩
  let v (t : α) := if h : ∃ v, signed (row (ζ t) (ν t)) v then h.choose else 0
  have hv : ∀ᶠ t in l, signed (row (ζ t) (ν t)) (v t) :=
    hSigned.mono fun t h => by simpa only [v,dite_eq_left h] using h.choose_spec
  obtain ⟨V,hV,hMass,hMoving,hDiff⟩ := finiteWindowMixedFibre_cutoff_of_pricedRawCuts
    T κ ρ R a hκ hρ hR ha p hp heven ζ ζ₀ hζ hζ₀ ν ν₀ v e he hPrice hLim hv
  exact ⟨v,V,hv,hV,hMass,hMoving,hDiff⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
