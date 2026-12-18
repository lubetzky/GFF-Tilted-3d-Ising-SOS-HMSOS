-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedRestoredShapeOrders
public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.Reference.LabelTupleInterchange
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Multilinear order transport for selected shapes -/

@[expose] public section

open MeasureTheory
open Filter
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped BigOperators
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A finite multilinear scalar readout transports independent countable order sums to the
product order family. -/
theorem hasSum_multilinearMap_pi_of_hasSum
    {n : ℕ} (A : Fin n → ℕ → ℂ) (a : Fin n → ℂ)
    (F : MultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ)
    (hA : ∀ i, HasSum (A i) (a i)) :
    HasSum (fun r : (Fin n → ℕ) => F (fun i => A i (r i))) (F a) := by
  classical
  let one : Fin n → ℂ := fun _ => 1
  let b := F one
  have hProd : HasSum (fun r : Fin n → ℕ => ∏ i, A i (r i)) (∏ i, a i) :=
    hasSum_pi_prod_of_hasSum_dep (fun _ : Fin n => ℕ) A a hA
  have hExpand (x : Fin n → ℂ) : F x = (∏ i, x i) * b := by
    have hx : x = fun i => x i • (1 : ℂ) := by
      funext i
      simp
    rw [hx, F.map_smul_univ]
    simp only [one, b, smul_eq_mul, mul_one]
  rw [hExpand a]
  exact (hProd.mul_right b).congr_fun fun r => (hExpand fun i => A i (r i)).trans
    (by ring)

/-- Applying a finite multilinear readout to the masses of the per-vertex restored orders
gives the corresponding sum over all vertex-order tuples. The vertex inputs use the ordered
source-colour pullback through `d.sourceSlots`. -/
theorem selectedP180Shape_vertexSetMass_multilinear_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (v : SelectedPlaneWords) (d : SelectedP180ScalarShape) (col : Colour)
    (hseed : RestoredSeed D g c v)
    (E : ∀ i : Fin (d.r + 1), Set (Pos (d.fields i) (d.sources i)))
    (hE : ∀ i, MeasurableSet (E i))
    (F : MultilinearMap ℂ (fun _ : Fin (d.r + 1) => ℂ) ℂ) :
    ∃ A : ∀ i : Fin (d.r + 1), ℕ → VM (d.fields i) (d.sources i),
      HasSum
        (fun r : Fin (d.r + 1) → ℕ =>
          F (fun i => A i (r i) (E i)))
        (F (fun i => v (d.fields i) (d.sources i) (d.legs i)
          (fun a => col (d.sourceSlots.symm ⟨i, a⟩)) (E i))) := by
  obtain ⟨top, A, hA⟩ := selectedP180Shape_vertexRestoredOrders D g c v d col hseed
  refine ⟨A, ?_⟩
  exact hasSum_multilinearMap_pi_of_hasSum
    (A := fun i r => A i r (E i))
    (a := fun i => v (d.fields i) (d.sources i) (d.legs i)
      (fun a => col (d.sourceSlots.symm ⟨i, a⟩)) (E i)) F
    (fun i => by
      rcases (hA i).2 (E i) (hE i) with ⟨_, hsum⟩
      exact hsum)

/-- Fixed-period total-variation convergence gives the outer setwise limit in `ViaUV`. The inner
cutoff limit is kept explicit so callers must identify it with the same fixed-period measure. -/
theorem viaUV_of_fixedPeriod_etvDist
    (D : AdaptedInfraredCutoffData) {X : Type*} [MeasurableSpace X]
    (E : Set X)
    (finite : (L : ℝ) → 0 < L → ℕ → VectorMeasure X ℂ)
    (period : ℝ → VectorMeasure X ℂ) (plane : VectorMeasure X ℂ)
    (hfixed : ∀ L hL, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (fun M => VectorMeasure.etvDist (finite L hL M) (period L))
        atTop (𝓝 0))
    (hperiod : Tendsto (fun L => VectorMeasure.etvDist (period L) plane)
      atTop (𝓝 0)) :
    ViaUV D 0 (fun L hL M => finite L hL M E) (plane E) := by
  have hSize (L : ℝ) : packet9TorusSize D L 0 =
      (packet7InitialRadius D / 2) * L := by
    unfold packet9TorusSize packet7InitialRadius
    rw [packet9_infraredScale_zero]
    ring
  have hs : 0 < packet7InitialRadius D / 2 := by
    exact packet7InitialRadius_half_pos D
  have hfixedEval (L : ℝ) (hL : 0 < L) (hsize : 8 ≤ packet9TorusSize D L 0) :
      Tendsto (fun M => finite L hL M E) atTop (𝓝 (period L E)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hfixed L hL hsize) (fun _ => zero_le)
    intro M
    change ‖finite L hL M E - period L E‖ₑ ≤ (finite L hL M - period L).variation Set.univ
    simpa only [sub_apply] using
      ((VectorMeasure.enorm_measure_le_variation (finite L hL M - period L) E).trans
        (measure_mono (Set.subset_univ E)))
  have hLarge : ∀ᶠ L : ℝ in atTop, 8 ≤ packet9TorusSize D L 0 := by
    filter_upwards [eventually_ge_atTop (8 / (packet7InitialRadius D / 2))] with L hL
    rw [hSize, mul_comm]
    exact (div_le_iff₀ hs).mp hL
  have hEval : Tendsto (fun L => (period L) E) atTop (𝓝 (plane E)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hperiod
      (fun _ => zero_le)
    intro L
    change ‖(period L) E - plane E‖ₑ ≤ (period L - plane).variation Set.univ
    simpa only [sub_apply] using
      ((VectorMeasure.enorm_measure_le_variation (period L - plane) E).trans
        (measure_mono (Set.subset_univ E)))
  unfold ViaUV
  let a (L : ℝ) := if hL : 0 < L then (fun M => finite L hL M E) else fun _ => 0
  change (∀ L, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (a L) atTop (𝓝 (limUnder atTop (a L)))) ∧
    Tendsto (fun L => limUnder atTop (a L)) atTop (𝓝 (plane E))
  constructor
  · intro L hL
    have hpos : 0 < L := by
      have h8 : 0 < packet9TorusSize D L 0 := lt_of_lt_of_le (by norm_num) hL
      rw [hSize] at h8
      exact pos_of_mul_pos_right h8 hs.le
    have hcut := hfixedEval L hpos hL
    have ha : a L = fun M => finite L hpos M E := by
      funext M
      simp [a, hpos]
    rw [ha]
    simpa only [hcut.limUnder_eq] using hcut
  · exact hEval.congr' (hLarge.mono fun L hL => by
      have hpos : 0 < L := by
        have h8 : 0 < packet9TorusSize D L 0 := lt_of_lt_of_le (by norm_num) hL
        rw [hSize] at h8
        exact pos_of_mul_pos_right h8 hs.le
      have hcut := hfixedEval L hpos hL
      have ha : a L = fun M => finite L hpos M E := by
        funext M
        simp [a, hpos]
      simpa only [ha] using hcut.limUnder_eq.symm)

/-- The actual placed history-density integral commutes with the tuple of per-vertex order
sums whenever their densities have a summable pointwise majorant. The weight in the integral is
the selected shape's `planeHistoryDensityAt`, including its occurrence factor and the chosen
reanchored output test. -/
theorem selectedPlaneHistoryDensity_integral_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out)
    (H : histories d) (anchor : Fin n ⊕ Fin m)
    (T : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (μ : Measure (PlacedBlocks d.fields d.sources ×
      (Fin H.1.val.toList.length → ℝ × ℝ)))
    (φ : Fin (d.r + 1) → ℕ →
      (PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ)) → ℂ)
    (Φ : Fin (d.r + 1) →
      (PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ)) → ℂ)
    (b : Fin (d.r + 1) → ℕ → ℝ)
    (hW : Integrable (fun p => T (referenceUV_reanchor anchor
      (placedRetained d.pick d.sourceSlots
        (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
          p.1 p.2))) *
        (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
          (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2))) μ)
    (hb : ∀ i, Summable (b i))
    (hmeas : ∀ i r, AEStronglyMeasurable (φ i r) μ)
    (hbound : ∀ p, T (referenceUV_reanchor anchor
        (placedRetained d.pick d.sourceSlots
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2))) *
        (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
          (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2)) ≠ 0 →
      ∀ i r, ‖φ i r p‖ ≤ b i r)
    (hsum : ∀ p, T (referenceUV_reanchor anchor
        (placedRetained d.pick d.sourceSlots
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2))) *
        (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
          (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2)) ≠ 0 →
      ∀ i, HasSum (fun r => φ i r p) (Φ i p)) :
    HasSum
      (fun r : Fin (d.r + 1) → ℕ =>
        ∫ p, (T (referenceUV_reanchor anchor
          (placedRetained d.pick d.sourceSlots
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
              p.1 p.2))) *
          (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
            (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
            (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
              p.1 p.2))) * ∏ i, φ i (r i) p ∂μ)
      (∫ p, (T (referenceUV_reanchor anchor
        (placedRetained d.pick d.sourceSlots
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2))) *
        (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
          (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
            p.1 p.2))) * ∏ i, Φ i p ∂μ) := by
  let W (p : PlacedBlocks d.fields d.sources ×
      (Fin H.1.val.toList.length → ℝ × ℝ)) :=
    T (referenceUV_reanchor anchor
      (placedRetained d.pick d.sourceSlots
        (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
          p.1 p.2))) *
      (selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j
        (selectedPlaneOccurrenceFamily d) d.pick (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d)
        (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
        (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
          p.1 p.2))
  simpa only [W] using
    (hasSum_integral_mul_prod_of_summable_bound W hW φ Φ b hb hmeas
      (fun p hp i r => hbound p hp i r) (fun p hp i => hsum p hp i))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
