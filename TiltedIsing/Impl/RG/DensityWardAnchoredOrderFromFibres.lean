-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredGroupedLimit
public import TiltedIsing.Impl.RG.DensityWardAnchoredJetTupleLimit

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- Anchor a signed graph order after grouping its tuples by finite
retained-subset fibres. The masked read works at every period satisfying
the common fibre prices. -/
theorem selectedWardAnchoredOrder_of_finiteTupleFibres_withRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r k : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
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
      ∀ (α : ℝ) {H : Type} {K : H → Type} [∀ h, Fintype (K h)] (e : (Σ h, K h) ≃ (∀ k, I k)),
      let scale : ℝ := α * ((r.factorial : ℝ)⁻¹ * (c/2)^2)
      let row (L : Side) (a : ∀ k, I k) :=
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        scale • p8TerminalAnchoredTuple D g j L.val (fun k => β k (a k)) (fun k => dirs k (a k))
          keep (fun k => U L k (a k))
      let p (L : Side) (n : ℤ × ℤ) := packet7C3WardPeriodicMode (T L) n
      let mode (L : Side) (n : ℤ × ℤ) : Pos 0 2 := Sum.elim Fin.elim0
        (fun b => if b = 0 then -p L n else p L n)
      ∀ B : H → ℝ≥0∞, (∑' h, B h) ≠ ⊤ →
      (∀ᶠ L in l, ∀ h, (∑ a, (row L (e ⟨h,a⟩)).variation univ) ≤ B h) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Fin (k+1) → Alg (irDim c L.val),
      let read (L : Side) (n : ℤ × ℤ) : Prop := (∀ k, parityMap _ (X L n k) = X L n k) ∧
        ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
          HasSum (fun a => (basis _).coord v (Q (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩
            (β k a) (dirs k a) (fun z => if keep.symm ⟨k,z⟩ = 0 then -n else n) (U L k a))))
            ((basis _).coord v (Q (X L n k)))
      ∃ μ : Side → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
        ν.variation univ ≤ ∑' h, B h ∧ (∀ L, (μ L).variation univ ≤ ∑' h, B h) ∧
        Tendsto (fun L => (μ L).etvDist ν) l (𝓝 0) ∧
        ∀ L : Side, (∀ h, (∑ a, (row L (e ⟨h,a⟩)).variation univ) ≤ B h) →
          ∀ n, read L n → p8IndexedFourierChildReadout (μ L) (mode L n) =
          (α : ℂ) * (((L.val : ℂ)^2)⁻¹ *
            p8Graph c L.val (nativeReceivingCovariance D g L.val j) r (X L n) scalarPart) := by
  obtain ⟨cap, hcap, ht⟩ := p8TerminalAnchoredTuple_tendsto_plane_of_jetWordComparison P
  refine ⟨cap, hcap, ?_⟩
  intro i g j r k D c Side l T R I f src β dirs hd hf hpositive keep U V hU hV κ ρ hκ hk hρ hz
    hPlane hCmp α H K hK e scale row p mode B hB hDom X read
  let v (a : ∀ k, I k) := scale • p8TerminalPlaneAnchoredTuple D g j
    (fun k => β k (a k)) (fun k => dirs k (a k)) keep (fun k => V k (a k))
  have hLimit (a : ∀ k, I k) : Tendsto (fun L => (row L a).etvDist (v a)) l (𝓝 0) := by
    let : ∀ (L : Side) k, IsFiniteMeasure (U L k (a k)).variation := fun L k => hU L k (a k)
    let : ∀ k, IsFiniteMeasure (V k (a k)).variation := fun k => hV k (a k)
    have h := ht i g j hz (fun k => β k (a k)) (fun k => dirs k (a k)) (fun k => hd k (a k))
      (fun k => hf k (a k)) keep (fun k => ⟨.inl ⟨0, hpositive k (a k)⟩⟩)
      (fun k => V k (a k)) (fun L k => U L k (a k)) κ ρ hκ hk hρ
      (fun k => hPlane k (a k)) (fun k => hCmp k (a k))
    simpa only [row, v, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_zero] using
      ENNReal.Tendsto.const_mul h (a := ↑‖scale‖₊) (Or.inr (by simp))
  let graph (L : Side) (n : ℤ × ℤ) :=
    (α : ℂ) * (((L.val : ℂ)^2)⁻¹ *
      p8Graph c L.val (nativeReceivingCovariance D g L.val j) r (X L n) scalarPart)
  have hRead (L : Side) (n : ℤ × ℤ) (hL : read L n) :
      HasSum (fun a : Σ h, K h => p8IndexedFourierChildReadout (row L (e a)) (mode L n)) (graph L n) := by
    have h := p8Graph_hasSum_of_anchoredTransferTuples P i g j r hz L.property f src β dirs
      hd hf keep (U L) n (X L n) hL.1 hL.2
    change HasSum ((fun a => p8IndexedFourierChildReadout (row L a) (mode L n)) ∘ e) (graph L n)
    refine e.hasSum_iff.mpr ?_
    refine (h.mul_left (α : ℂ)).congr_fun fun a => ?_
    simp only [row, p8IndexedFourierChildReadout, VectorMeasure.integral_smul_vectorMeasure,
      Complex.real_smul, scale, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_pow, mul_assoc]
    rfl
  have hTop : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let : l.NeBot := Filter.NeBot.of_map (by rw [hTop]; infer_instance)
  let : l.IsCountablyGenerated := inferInstanceAs ((comap (Subtype.val : Side → ℝ) atTop).IsCountablyGenerated)
  obtain ⟨μ, ν, hν, hμ, hLim, hRead'⟩ := wardAnchoredGroupedGraph_tendsto_withRead l
    (fun L h a => row L (e ⟨h,a⟩)) (fun h a => v (e ⟨h,a⟩)) B hB hDom
    (fun h a => hLimit (e ⟨h,a⟩)) mode graph
  exact ⟨μ, ν, hν, hμ, hLim, fun L hL n hn => hRead' L hL n (hRead L n hn)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
