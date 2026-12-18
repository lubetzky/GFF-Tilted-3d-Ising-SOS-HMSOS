-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJetTupleLimit
public import TiltedIsing.Impl.RG.DensityWardAnchoredTupleSumLimit
import Mathlib.Tactic

/-! # Signed anchors of a terminal order from its receiving slots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter MeasureTheory TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped ENNReal Topology

/-- At fixed terminal order the aligned slots and their summable prices
give one pair of anchored measures and the signed graph read at every
opposite-transfer sample. Both separate and joined source allocations
use the same assertion. -/
theorem selectedWardAnchoredOrder_of_groupedJetSlots_withRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r k : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := {L : ℝ // 0 < L}
      let l := comap (Subtype.val : Side → ℝ) atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      ∀ {I : Fin (k+1) → Type} (f : ∀ k, I k → ℕ) (src : Fin (k+1) → ℕ)
        (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2)),
      (∀ k a l, (dirs k a l).length ≤ 2) → (∀ k a, Even (f k a)) → (∀ k a, 0 < f k a) →
      ∀ keep : Fin 2 ≃ Σ k, Fin (src k), ∀ (U : Side → ∀ k a, VM (f k a) (src k))
        (V : ∀ k a, VM (f k a) (src k)) [∀ L k a, IsFiniteMeasure (U L k a).variation]
        [∀ k a, IsFiniteMeasure (V k a).variation],
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ cap → 0 < ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ k a, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V k a).variation) < ⊤) →
      (∀ k a, Tendsto (fun L : Side =>
        haveI : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R (dirs k a) (U L k a - V k a)) l (𝓝 0)) →
      let scale : ℝ := (r.factorial : ℝ)⁻¹ * (c/2)^2
      let row (L : Side) (a : ∀ k, I k) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        scale • p8TerminalAnchoredTuple D g j L.val (fun k => β k (a k)) (fun k => dirs k (a k))
          keep (fun k => U L k (a k))
      let p (L : Side) (n : ℤ × ℤ) := packet7C3WardPeriodicMode (T L) n
      let mode (L : Side) (n : ℤ × ℤ) : Pos 0 2 := Sum.elim Fin.elim0
        (fun b => if b = 0 then -p L n else p L n)
      ∀ (E : ∀ k, I k → ℝ≥0∞) (cost : ℝ≥0∞),
      (∀ k, (∑' a, E k a) ≠ ⊤) → cost ≠ ⊤ →
      (∀ᶠ L in l, ∀ a, (row L a).variation Set.univ ≤ cost * ∏ k, E k (a k)) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Fin (k+1) → Alg (irDim c L.val),
      let read (L : Side) (n : ℤ × ℤ) : Prop := (∀ k, parityMap _ (X L n k) = X L n k) ∧
        ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
          HasSum (fun a => (basis _).coord v (Q (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩
            (β k a) (dirs k a) (fun z => if keep.symm ⟨k,z⟩ = 0 then -n else n) (U L k a))))
            ((basis _).coord v (Q (X L n k)))
      ∃ μ : Side → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
        ν.variation Set.univ ≤ cost * ∏ k, ∑' a, E k a ∧
        (∀ L, (μ L).variation Set.univ ≤ cost * ∏ k, ∑' a, E k a) ∧
        Tendsto (fun L => (μ L).etvDist ν) l (𝓝 0) ∧
        ∀ L : Side, (∀ a, (row L a).variation Set.univ ≤ cost * ∏ k, E k (a k)) →
          ∀ n, read L n → p8IndexedFourierChildReadout (μ L) (mode L n) =
          ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j)
            r (X L n) scalarPart := by
  obtain ⟨cap, hcap, ht⟩ := p8TerminalAnchoredTuple_tendsto_plane_of_jetWordComparison P
  refine ⟨cap, hcap, ?_⟩
  intro i g j r k D c Side l T R I f src β dirs hd hf hpositive keep U V _ _ κ ρ hκ hk hρ hz
    hPlane hCmp scale row p mode E cost hE hcost hDom X read
  let v (a : ∀ k, I k) := scale • p8TerminalPlaneAnchoredTuple D g j
    (fun k => β k (a k)) (fun k => dirs k (a k)) keep (fun k => V k (a k))
  have hLimit (a : ∀ k, I k) : Tendsto (fun L => (row L a).etvDist (v a)) l (𝓝 0) := by
    have h := ht i g j hz (fun k => β k (a k)) (fun k => dirs k (a k)) (fun k => hd k (a k))
      (fun k => hf k (a k)) keep (fun k => ⟨.inl ⟨0, hpositive k (a k)⟩⟩)
      (fun k => V k (a k)) (fun L k => U L k (a k)) κ ρ hκ hk hρ
      (fun k => hPlane k (a k)) (fun k => hCmp k (a k))
    simpa only [row, v, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_zero] using
      ENNReal.Tendsto.const_mul h (a := ↑‖scale‖₊) (Or.inr (by simp))
  let graph (L : Side) (n : ℤ × ℤ) :=
    ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j) r (X L n) scalarPart
  have hRead (L : Side) (n : ℤ × ℤ) (hL : read L n) :
      HasSum (fun a => p8IndexedFourierChildReadout (row L a) (mode L n)) (graph L n) := by
    have h := p8Graph_hasSum_of_anchoredTransferTuples P i g j r hz L.property f src β dirs
      hd hf keep (U L) n (X L n) hL.1 hL.2
    refine h.congr_fun fun a => ?_
    simp only [row, p8IndexedFourierChildReadout, VectorMeasure.integral_smul_vectorMeasure,
      Complex.real_smul, scale, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_pow]
    rfl
  have hTop : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let : l.NeBot := Filter.NeBot.of_map (by rw [hTop]; infer_instance)
  let : l.IsCountablyGenerated := inferInstanceAs ((comap (Subtype.val : Side → ℝ) atTop).IsCountablyGenerated)
  obtain ⟨μ, ν, hν, _, hμ, hRead', hLim⟩ := wardAnchoredGraphOrder_tendsto_of_slotMajorants_withRead
    l row v E hE cost hcost hDom hLimit mode graph
  exact ⟨μ, ν, hν, hμ, hLim, fun L hL n hn => hRead' L hL n (hRead L n hn)⟩

/-- At fixed terminal order the aligned slots and their summable prices
give one pair of anchored measures and the signed graph read at every
opposite-transfer sample. Both separate and joined source allocations
use the same assertion. -/
theorem selectedWardAnchoredOrder_of_groupedJetSlots
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r k : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := {L : ℝ // 0 < L}
      let l := comap (Subtype.val : Side → ℝ) atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      ∀ {I : Fin (k+1) → Type} (f : ∀ k, I k → ℕ) (src : Fin (k+1) → ℕ)
        (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2)),
      (∀ k a l, (dirs k a l).length ≤ 2) → (∀ k a, Even (f k a)) → (∀ k a, 0 < f k a) →
      ∀ keep : Fin 2 ≃ Σ k, Fin (src k), ∀ (U : Side → ∀ k a, VM (f k a) (src k))
        (V : ∀ k a, VM (f k a) (src k)) [∀ L k a, IsFiniteMeasure (U L k a).variation]
        [∀ k a, IsFiniteMeasure (V k a).variation],
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ cap → 0 < ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ k a, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V k a).variation) < ⊤) →
      (∀ k a, Tendsto (fun L : Side =>
        haveI : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R (dirs k a) (U L k a - V k a)) l (𝓝 0)) →
      let scale : ℝ := (r.factorial : ℝ)⁻¹ * (c/2)^2
      let row (L : Side) (a : ∀ k, I k) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        scale • p8TerminalAnchoredTuple D g j L.val (fun k => β k (a k)) (fun k => dirs k (a k))
          keep (fun k => U L k (a k))
      let p (L : Side) (n : ℤ × ℤ) := packet7C3WardPeriodicMode (T L) n
      let mode (L : Side) (n : ℤ × ℤ) : Pos 0 2 := Sum.elim Fin.elim0
        (fun b => if b = 0 then -p L n else p L n)
      ∀ (E : ∀ k, I k → ℝ≥0∞) (cost : ℝ≥0∞),
      (∀ k, (∑' a, E k a) ≠ ⊤) → cost ≠ ⊤ →
      (∀ᶠ L in l, ∀ a, (row L a).variation Set.univ ≤ cost * ∏ k, E k (a k)) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Fin (k+1) → Alg (irDim c L.val),
      (∀ᶠ L in l, ∀ n, (∀ k, parityMap _ (X L n k) = X L n k) ∧
        ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
          HasSum (fun a => (basis _).coord v (Q (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩
            (β k a) (dirs k a) (fun z => if keep.symm ⟨k,z⟩ = 0 then -n else n) (U L k a))))
            ((basis _).coord v (Q (X L n k)))) →
      ∃ μ : Side → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
        ν.variation Set.univ ≤ cost * ∏ k, ∑' a, E k a ∧
        (∀ L, (μ L).variation Set.univ ≤ cost * ∏ k, ∑' a, E k a) ∧
        Tendsto (fun L => (μ L).etvDist ν) l (𝓝 0) ∧
        ∀ᶠ L in l, ∀ n, p8IndexedFourierChildReadout (μ L) (mode L n) =
          ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j)
            r (X L n) scalarPart := by
  obtain ⟨cap, hcap, hOrder⟩ := selectedWardAnchoredOrder_of_groupedJetSlots_withRead P
  refine ⟨cap, hcap, ?_⟩
  intro i g j r k D c Side l T R I f src β dirs hd hf hpositive keep U V _ _ κ ρ hκ hk hρ hz
    hPlane hCmp scale row p mode E cost hE hcost hDom X hX
  obtain ⟨μ, ν, hν, hμ, hLim, hRead⟩ :=
    hOrder i g j r k f src β dirs hd hf hpositive keep U V κ ρ hκ hk hρ hz
      hPlane hCmp E cost hE hcost hDom X
  refine ⟨μ, ν, hν, hμ, hLim, ?_⟩
  filter_upwards [hDom, hX] with L hL hx
  exact fun n => hRead L hL n (hx n)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
