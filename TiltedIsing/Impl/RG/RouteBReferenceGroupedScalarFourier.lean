-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarShapeFourier
import all TiltedIsing.Impl.RG.RouteBReferenceScalarShapeFourier
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit

/-! # Signed shape regrouping of the same-state scalar Fourier readout -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The signed Fourier sum can be taken over shapes, summing the
compatible histories of each shape first. It reads the same pair measure
that enters the full band comparison. -/
theorem routeB_pairRead_hasSum_shapes_of_localizedSetwise
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (j : ℕ) (col : Colour) (q : Pl) (hκ : 0 ≤ κ)
    [IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation] :
    let R l := receiverWords D g c l (V l)
    absoluteRowsTaylorLocalized D g κ R →
    (∀ E, MeasurableSet E →
      HasSum (fun o : SelectedP180ShapeHistory =>
        selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
        (V j 0 2 Fin.elim0 col E)) →
    HasSum (fun d : SelectedP180ScalarShape => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[Bmul; selectedPlaneOccurrenceRow d D g j (R j) col (.inr 1)])
      (p180Read id (p180PairPush D (V j 0 2 Fin.elim0 col)) q) := by
  classical
  intro R hRows hStep
  let rows (o : SelectedP180ShapeHistory) :=
    selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
  let T (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
  have hT : Measurable T := (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
  have hTBound (x : Pos 0 2) : ‖T x‖ ≤ 1 := (norm_forwardPhase q _).le
  have hMass : (∑' o, (rows o).variation univ) ≠ ⊤ :=
    routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j col
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hInt (o : SelectedP180ShapeHistory) : (rows o).Integrable T := by
    letI : IsFiniteMeasure (rows o).variation :=
      ⟨(ENNReal.le_tsum o).trans_lt (lt_top_iff_ne_top.mpr hMass)⟩
    exact Integrable.of_bound hT.aestronglyMeasurable 1 (ae_of_all _ hTBound)
  have hRaw := routeB_hasSum_integral_of_setwise rows _ hMass hStep T hT hTBound
  have hGroup := hRaw.sigma (fun d => hasSum_fintype (fun H : SelectedP180WickOccurrence d =>
    ∫ᵛ x, T x ∂[Bmul; rows ⟨d,H⟩]))
  rw [routeB_pairPush_read_eq_displacement]
  refine (hGroup.mul_left (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2)).congr_fun fun d => ?_
  change _ * (∫ᵛ x, T x ∂[Bmul; ∑ H : SelectedP180WickOccurrence d, rows ⟨d,H⟩]) = _
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun H _ => hInt ⟨d,H⟩)]

/-- The same-state band readout is the signed sum of the plane routed
matchings on the localized words. The selected chart's incoming Steiner
moments justify the fixed-shape integrals. -/
theorem routeB_pairRead_hasSum_routedShapes_of_selectedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ)
      (c : Fin 3 → Bool → ℂ) (V : State) (j : ℕ) (col : Colour) (q : Pl),
      0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R l := receiverWords D g c l (V l)
      let μ := V j 0 2 Fin.elim0 col
      ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1 / 2 →
      IsFiniteMeasure μ.variation →
      absoluteRowsTaylorLocalized D g κ R →
      (∀ E, MeasurableSet E →
        HasSum (fun o : SelectedP180ShapeHistory =>
          selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E) (μ E)) →
      (∀ (d : SelectedP180ScalarShape) k,
        let U := selectedPlaneVertexInput d (R j) col k
        IsFiniteMeasure U.variation ∧
          (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂U.variation) < ⊤) →
      HasSum (fun d : SelectedP180ScalarShape =>
        let A := selectedPlaneOccurrenceFamily d
        let p : Pl := (2 * Real.pi)⁻¹ • q
        let k : Fin 0 ⊕ Fin 2 → Pl := Sum.elim Fin.elim0 ![p,-p]
        ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          (selectedPlaneOccurrenceFactor d * (A.wickSign *
            ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
              (selectedPlaneWhiteColour d) (fun i l => selectedPlaneDirections (d.legs i l))
              d.sourceSlots (selectedPlaneVertexInput d (R j) col) k σ)))
        (p180Read id (p180PairPush D μ) q) := by
  obtain ⟨_, κ₀, _, hκ₀, hHistory⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g κ c V j col q hκ hcap D R μ hz hμ hRows hStep hIn
  letI : IsFiniteMeasure μ.variation := hμ
  have hSum := routeB_pairRead_hasSum_shapes_of_localizedSetwise D g κ c V j col q hκ hRows hStep
  apply hSum.congr_fun
  intro d
  letI : ∀ k, IsFiniteMeasure (selectedPlaneVertexInput d (R j) col k).variation :=
    fun k => (hIn d k).1
  obtain ⟨hb, hw⟩ := routeB_scalarShape_vertices d
  have hSlots (k : Fin (d.r + 1)) :
      Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) := ⟨.inl ⟨0, d.fields_positive k⟩⟩
  have hInt (H : SelectedP180WickOccurrence d) :=
    hHistory i (g : ℂ) j hz κ hκ hcap (selectedPlaneOccurrenceFamily d) d.pick
      (funext hb) (funext hw) H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i l => selectedPlaneDirections (d.legs i l))
      (fun i l => selectedPlaneDirections_length_le_two (d.legs i l)) hSlots
      d.sourceSlots (.inr 1) (selectedPlaneVertexInput d (R j) col)
      (selectedPlaneOccurrenceFactor d) (fun k => (hIn d k).2)
  exact congrArg (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ·)
    (routeB_scalarShapeFourier_of_historyIntegrability D g j hz d (R j) col q
      (fun H => by simpa only [one_mul] using hInt H)).symm

/-- A signed shape comparison with Item 5 supplies the full band readout
on the state whose localized rows give the scalar exit. -/
theorem routeBFullReadout_of_localizedReceiver_and_shapeFourier
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    {K : Packet3.KernelChart} (v : ℂ) (X : Packet3.Item5PrescribedExpansion K)
    (hκ : 0 ≤ κ) (hFinite : ∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation) :
    let R j := receiverWords D g c j (V j)
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory =>
        selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ j i t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun d : SelectedP180ScalarShape => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[Bmul; selectedPlaneOccurrenceRow d D g j (R j) ![i,t] (.inr 1)])
        (p180Item5Plane v X j i t k)) →
    P180FullReadout D V r (p180Item5Plane v X) := by
  intro R hRows hStep hFourier j i t p hp
  let k := packet8Refl p
  let q : Pl := WithLp.toLp 2 ![k.1,k.2]
  letI := hFinite j ![i,t]
  have hSum := routeB_pairRead_hasSum_shapes_of_localizedSetwise D g κ c V j ![i,t] q hκ
    hRows (fun E hE => hStep j E hE ![i,t])
  exact hSum.unique (hFourier j i t p hp)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
