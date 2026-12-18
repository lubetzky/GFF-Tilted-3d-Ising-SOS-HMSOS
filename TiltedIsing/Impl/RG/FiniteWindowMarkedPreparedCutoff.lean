-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutIterated
public import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepPeriod
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage

/-! # Prepared words of arbitrary marked order through the physical cutoff -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The ordered receiver label of the positive cut with all source slots. -/
@[expose] noncomputable def packet9MarkedPreparedCutLabel {m : ℕ} (col : Fin m → Fin 3)
    (p : Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r) : SectorWord m :=
  let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  ⟨K.degree,(fun k => (K.colors k,receiverJet (dirs k) (selectedPlaneDirections_length_le_two
    ((p.2.2.1 (K.pick (.inr (.inr k))).1).2 (K.pick (.inr (.inr k))).2)))),col⟩

/-- The grouped signed retained cut at a supplied incoming ratio. -/
@[expose] noncomputable def packet9MarkedPreparedRawAtRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) [Fact (0 < packet7InitialRadius D/2*L)] (j : ℕ)
    (z : ℂ) {m : ℕ} (col : Fin m → Fin 3) (A : SelectedPlaneWords) (p : Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r) :
    VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree m :=
  let σ := p.2.1
  (finiteWindowGroupedCut p.2.2.1 p.2.2.2).coefficient (selectedTorusGeometryAtRatio D z j L) 0
    (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) (finiteWindowAllocationSlots σ)
    (fun k => A (p.2.2.1 k).1.val (finiteWindowAllocationDegree σ k) (p.2.2.1 k).2
      (fun v => col ((finiteWindowAllocationSlots σ).symm ⟨k,v⟩)))
    (fun _ => 1) ((p.1+1 : ℂ)⁻¹)

/-- The setwise signed sums of the divided marked rows on each
ordered receiving fibre. -/
@[expose] def packet9MarkedPreparedSignedRows {m : ℕ} (col : Fin m → Fin 3) (z : ℂ)
    (ν : ∀ p : Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r, VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree m)
    (v : ∀ q : SectorWord m, VM q.1 m) : Prop :=
  ∀ q F, MeasurableSet F → HasSum (fun p : packet9MarkedPreparedCutLabel col ⁻¹' {q} =>
    (cast (congrArg (fun q : SectorWord m => VM q.1 m) p.property)
      ((1+z)⁻¹^((packet9MarkedPreparedCutLabel col p.val).1/2) • ν p.val)) F) (v q F)

/-- Any ordered source list of length at least two passes through the physical cutoff on the actual
grouped keep rows. One raw price yields setwise signed sums, engineering
mass bounds and convergence for the same prepared word fibres. -/
theorem packet9MarkedPreparedCutoff_of_allocatedWords
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (g : ℝ) (j : ℕ)
    (κ ρ a : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a)
    (z Z : ℂ) (hz : ‖z‖ < 1/2) (hZ : 1+Z ≠ 0)
    (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords) {m : ℕ} (hm : 2 ≤ m) (col : Fin m → Fin 3)
    (e : (Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let I := Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
    let label := packet9MarkedPreparedCutLabel col
    let raw (z : ℂ) (Y : SelectedPlaneWords) := packet9MarkedPreparedRawAtRatio D L j z col Y
    let signed := packet9MarkedPreparedSignedRows col
    let E (q : SectorWord m) := ∑' p : label ⁻¹' {q}, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e p.val
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z) →
    Tendsto (fun N => zAt (w N) g (j+1)) atTop (𝓝 Z) →
    (∀ᶠ N : ℕ in atTop, ∀ f n β χ, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U N f n β χ).variation) →
    (∀ f n β χ, Even f → 0 < f → n ≤ m →
      Tendsto (fun N => VectorMeasure.etvDist (U N f n β χ) (V f n β χ)) atTop (𝓝 0)) →
    (∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1+zAt (w N) g (j+1))⁻¹‖/2) ≤ a ∧
      ∀ p, nativeJetMass T κ a R R (dirs p) (raw (zAt (w N) g j) (U N) p) ≤ e p) →
    (∀ p, nativeJetMass T κ a R R (dirs p) (raw z V p) ≤ e p) ∧
    ∃ (v : ℕ → ∀ q : SectorWord m, VM q.1 m) (Y : ∀ q : SectorWord m, VM q.1 m),
      (∀ᶠ N : ℕ in atTop, signed (zAt (w N) g (j+1)) (raw (zAt (w N) g j) (U N)) (v N)) ∧
      signed Z (raw z V) Y ∧
      (∀ q, 0 < q.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (Y q) ≤ E q) ∧
      (∀ᶠ N : ℕ in atTop, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v N q) ≤ E q) ∧
      ∀ q, 0 < q.1 → Tendsto (fun N => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
        ∂(v N q - Y q).variation) atTop (𝓝 0) := by
  classical
  intro w T R I K dirs label raw signed E hCut hNext hFinite hLim hPrice
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hRaw (p : I) : Tendsto
      (fun N => VectorMeasure.etvDist (raw (zAt (w N) g j) (U N) p) (raw z V p)) atTop (𝓝 0) := by
    let σ := p.2.1
    have hd (k : Fin (p.1+1)) : finiteWindowAllocationDegree σ k ≤ m := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : {i : Fin m // σ i = k} → Fin m) Subtype.val_injective
    apply finiteWindowGroupedCut_cutoff_tendsto_of_allocatedWords D hL g j z hz U V col σ p.2.2 hCut
    · exact hFinite.mono fun N hN k =>
        hN _ _ _ _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2 (hd k)
    · exact fun k => hLim _ _ _ _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2 (hd k)
  have hRawLimit (p : I) : nativeJetMass T κ a R R (dirs p) (raw z V p) ≤ e p :=
    nativeJetMass_limit_le_of_fixedTorus_etvDist (K p).degree_pos T κ a R (dirs p)
      (fun N => raw (zAt (w N) g j) (U N) p) (raw z V p) (e p)
      (hPrice.mono fun _ hN => hN.2 p) (hRaw p)
  let A (N : ℕ) (p : I) := (1 + zAt (w N) g (j+1))⁻¹^((K p).degree/2) •
    raw (zAt (w N) g j) (U N) p
  let B (p : I) := (1 + Z)⁻¹^((K p).degree/2) • raw z V p
  let price (p : I) := (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e p
  have hPriceSum : (∑' p, price p) < ⊤ := by
    dsimp only [price]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he
  have hOrder (p : I) : ordinaryJetOrder (selectedPlaneDirections ∘ (label p).2.1) =
      ordinaryJetOrder (dirs p) :=
    Finset.sum_congr rfl fun k _ => (List.perm_iff_count.mpr (receiverJet_counts _ _ _)).length_eq
  have hRows : ∀ᶠ N in atTop, ∀ p, nativeJetMass T κ ρ (R/2) (R/2)
      (selectedPlaneDirections ∘ (label p).2.1) (A N p) ≤ price p := by
    filter_upwards [hPrice] with N hN p
    letI : IsFiniteMeasure (raw (zAt (w N) g j) (U N) p).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
        (K p).degree_pos (dirs p) _ ((hN.2 p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
    have hKeep := packet9MarkedKeep_dimension (dirs p) (K p).degree_even (K p).degree_pos hm
    simp only [nativeJetMass, hOrder]
    change nativeJetMass T κ ρ (R/2) (R/2) (dirs p) (A N p) ≤ price p
    exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K p).degree_pos (K p).degree_even
      (.keep hKeep) () T κ ρ R a hR hκ hρ.le (1 + zAt (w N) g (j+1)) hN.1
      (raw (zAt (w N) g j) (U N) p) (e p) (hN.2 p)
  have hSigned : ∀ᶠ N in atTop, ∃ v, signed (zAt (w N) g (j+1)) (raw (zAt (w N) g j) (U N)) v := by
    filter_upwards [hRows] with N hN
    have hMass : nativeJetFamilyMass (fun p => (K p).degree) T κ ρ (R/2) (R/2)
        (fun p => selectedPlaneDirections ∘ (label p).2.1) (A N) < ⊤ :=
      (ENNReal.tsum_le_tsum hN).trans_lt hPriceSum
    obtain ⟨v, hv, _⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) label (fun p => (K p).degree_pos) _ (A N) (fun _ => rfl) hMass
    exact ⟨v, hv⟩
  let v (N : ℕ) := if h : ∃ u, signed (zAt (w N) g (j+1)) (raw (zAt (w N) g j) (U N)) u
    then h.choose else 0
  have hv : ∀ᶠ N in atTop, signed (zAt (w N) g (j+1)) (raw (zAt (w N) g j) (U N)) (v N) :=
    hSigned.mono fun N h => by simpa only [v, dite_eq_left h] using h.choose_spec
  have hLimit (p : I) : Tendsto (fun N => VectorMeasure.etvDist (A N p) (B p)) atTop (𝓝 0) := by
    have hFin := isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (K p).degree_pos (dirs p) _ ((hRawLimit p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
    exact seed_etvDist_smul_tendsto (((hNext.const_add 1).inv₀ hZ).pow ((K p).degree/2)) hFin (hRaw p)
  obtain ⟨Y, hY, _, hYMass, hvMass, hDiff⟩ :=
    finiteWindowPreparedFibre_cutoff_of_rowLimits T κ ρ (R/2) hκ.le hρ (half_pos hR)
      label (fun p => (K p).degree_pos) A B v price hPriceSum hv hRows hLimit
  exact ⟨hRawLimit, v, Y, hv, hY, hYMass, hvMass, hDiff⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
