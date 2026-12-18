-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedFibreIterated
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutIterated
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedSuccessorFibre
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation

/-! # Two-mark prepared words through the physical cutoff -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The ordered receiver label of the positive cut with two marks. -/
@[expose] noncomputable def finiteWindowMixedPreparedCutLabel (col : Fin 2 → Fin 3)
    (p : Σ r, FiniteWindowMixedCutIndex r) : SectorWord 2 :=
  let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  ⟨K.degree,(fun k => (K.colors k,receiverJet (dirs k) (selectedPlaneDirections_length_le_two
    ((p.2.2.1 (K.pick (.inr (.inr k))).1).2 (K.pick (.inr (.inr k))).2)))),col⟩

/-- The grouped signed retained cut at a supplied incoming ratio. -/
@[expose] noncomputable def finiteWindowMixedPreparedRawAtRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) [Fact (0 < packet7InitialRadius D/2*L)] (j : ℕ)
    (z : ℂ) (col : Fin 2 → Fin 3) (A : SelectedPlaneWords) (p : Σ r, FiniteWindowMixedCutIndex r) :
    VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree 2 :=
  let σ : Fin 2 → Fin (p.1+1) := ![p.2.1.2,p.2.1.1]
  (finiteWindowGroupedCut p.2.2.1 p.2.2.2).coefficient (selectedTorusGeometryAtRatio D z j L) 0
    (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) (finiteWindowAllocationSlots σ)
    (fun k => A (p.2.2.1 k).1.val (finiteWindowAllocationDegree σ k) (p.2.2.1 k).2
      (fun v => col ((finiteWindowAllocationSlots σ).symm ⟨k,v⟩)))
    (fun _ => 1) ((p.1+1 : ℂ)⁻¹)

/-- The setwise signed sums of the divided two-mark rows on each
ordered receiving fibre. -/
@[expose] def finiteWindowMixedPreparedSignedRows (col : Fin 2 → Fin 3) (z : ℂ)
    (ν : ∀ p : Σ r, FiniteWindowMixedCutIndex r, VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree 2)
    (v : ∀ q : SectorWord 2, VM q.1 2) : Prop :=
  ∀ q F, MeasurableSet F → HasSum (fun p : finiteWindowMixedPreparedCutLabel col ⁻¹' {q} =>
    (cast (congrArg (fun q : SectorWord 2 => VM q.1 2) p.property)
      ((1+z)⁻¹^((finiteWindowMixedPreparedCutLabel col p.val).1/2) • ν p.val)) F) (v q F)

/-- The two ordered marks pass through the physical cutoff on the actual
grouped keep rows. One raw price yields setwise signed sums, engineering
mass bounds and convergence for the same prepared word fibres. -/
theorem finiteWindowMixedPreparedCutoff_of_allocatedWords
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (g : ℝ) (j : ℕ)
    (κ ρ a : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a)
    (z Z : ℂ) (hz : ‖z‖ < 1/2) (hZ : 1+Z ≠ 0)
    (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 2 → Fin 3)
    (e : (Σ r, FiniteWindowMixedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let I := Σ r, FiniteWindowMixedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
    let label := finiteWindowMixedPreparedCutLabel col
    let raw (z : ℂ) (Y : SelectedPlaneWords) := finiteWindowMixedPreparedRawAtRatio D L j z col Y
    let signed := finiteWindowMixedPreparedSignedRows col
    let E (q : SectorWord 2) := ∑' p : label ⁻¹' {q}, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e p.val
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z) →
    Tendsto (fun N => zAt (w N) g (j+1)) atTop (𝓝 Z) →
    (∀ᶠ N : ℕ in atTop, ∀ f m β χ, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U N f m β χ).variation) →
    (∀ f m β χ, Even f → 0 < f → m ≤ 2 →
      Tendsto (fun N => VectorMeasure.etvDist (U N f m β χ) (V f m β χ)) atTop (𝓝 0)) →
    (∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1+zAt (w N) g (j+1))⁻¹‖/2) ≤ a ∧
      ∀ p, nativeJetMass T κ a R R (dirs p) (raw (zAt (w N) g j) (U N) p) ≤ e p) →
    (∀ p, nativeJetMass T κ a R R (dirs p) (raw z V p) ≤ e p) ∧
    ∃ (v : ℕ → ∀ q : SectorWord 2, VM q.1 2) (Y : ∀ q : SectorWord 2, VM q.1 2),
      (∀ᶠ N : ℕ in atTop, signed (zAt (w N) g (j+1)) (raw (zAt (w N) g j) (U N)) (v N)) ∧
      signed Z (raw z V) Y ∧
      (∀ q, 0 < q.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (Y q) ≤ E q) ∧
      (∀ᶠ N : ℕ in atTop, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v N q) ≤ E q) ∧
      ∀ q, 0 < q.1 → Tendsto (fun N => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
        ∂(v N q - Y q).variation) atTop (𝓝 0) := by
  intro w T R I K dirs label raw signed E hCut hNext hFinite hLim hPrice
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hRaw (p : I) : Tendsto
      (fun N => VectorMeasure.etvDist (raw (zAt (w N) g j) (U N) p) (raw z V p)) atTop (𝓝 0) := by
    let σ : Fin 2 → Fin (p.1+1) := ![p.2.1.2,p.2.1.1]
    have hd (k : Fin (p.1+1)) : finiteWindowAllocationDegree σ k ≤ 2 := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : {i : Fin 2 // σ i = k} → Fin 2) Subtype.val_injective
    apply finiteWindowGroupedCut_cutoff_tendsto_of_allocatedWords D hL g j z hz U V col σ p.2.2 hCut
    · exact hFinite.mono fun N hN k =>
        hN _ _ _ _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2 (hd k)
    · exact fun k => hLim _ _ _ _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2 (hd k)
  refine ⟨fun p => nativeJetMass_limit_le_of_fixedTorus_etvDist (K p).degree_pos T κ a R (dirs p)
    (fun N => raw (zAt (w N) g j) (U N) p) (raw z V p) (e p)
    (hPrice.mono fun _ hN => hN.2 p) (hRaw p),?_⟩
  have hOrder (p : I) : ordinaryJetOrder (selectedPlaneDirections ∘ (label p).2.1) =
      ordinaryJetOrder (dirs p) :=
    Finset.sum_congr rfl fun k _ => (List.perm_iff_count.mpr (receiverJet_counts _ _ _)).length_eq
  exact finiteWindowMixedFibre_exists_cutoff_of_pricedRawCuts T κ ρ R a hκ hρ hR ha label
    (fun p => (K p).degree_pos) (fun p => (K p).degree_even) (fun N => 1+zAt (w N) g (j+1)) (1+Z)
    (hNext.const_add 1) hZ (fun N => raw (zAt (w N) g j) (U N)) (raw z V) e he
    (hPrice.mono fun N hN => ⟨hN.1,fun p => by
      unfold nativeJetMass
      rw [hOrder]
      exact hN.2 p⟩) hRaw

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
