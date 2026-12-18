-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedOccurrenceEnvelopeSum
import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import Mathlib.Tactic

/-! # Weighted history estimates on the selected scalar occurrence carrier -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem scalarOccurrence_blackVertex (d : SelectedP180ScalarShape) :
    (selectedPlaneOccurrenceFamily d).blackVertex = fun k => (d.pick (.inl k)).1 := by
  funext k
  have hOuter (l : Fin (d.q+d.q)) :
      (finSumFinEquiv (m := d.q+d.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]

private theorem scalarOccurrence_whiteVertex (d : SelectedP180ScalarShape) :
    (selectedPlaneOccurrenceFamily d).whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
  funext k
  have hIndex : k.addNat d.q = Fin.natAdd d.q k := by
    ext
    simp only [Fin.val_addNat, Fin.val_natAdd]
    omega
  have hSplit : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
    rw [hIndex]
    exact finSumFinEquiv_symm_apply_natAdd k
  have hOuter (l : Fin (d.q+d.q)) :
      (finSumFinEquiv (m := d.q+d.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  simp only [hOuter, Sum.map_inl, hSplit, Equiv.sumAssoc_apply_inl_inr]

/-- The selected torus history estimate bounds each scalar occurrence by
the common envelope when its incoming tuple obeys the weighted word bounds. -/
theorem selectedScalarOccurrence_torus_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ L : ℝ, 0 < L →
      let T := packet7InitialRadius D / 2 * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞) (o : SelectedP180ScalarOccurrence),
        let d := o.2.1
        let u := selectedPlaneVertexInput d U o.1
        ∀ [∀ k, IsFiniteMeasure (u k).variation],
        (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(u k).variation) ≤
          M (inputTuple o.1 d.r ⟨d,rfl⟩ k)) →
        (selectedP180LatticeOccurrenceTerm D g j L U o.1 (.inr 1) o.2).variation univ ≤
          occurrenceEnvelope B j M o.1 d := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ hc U M o d u _ hu
  let e : Fin 0 → GeneratorSpace 0 := Fin.elim0
  let A := selectedPlaneOccurrenceFamily d
  let dirs := fun k l => selectedPlaneDirections (d.legs k l)
  obtain ⟨row, hrow, hmass, _⟩ :=
    H i g j hz hL κ hκ hc A e ∅ d.pick (selectedPlaneBlackColour d)
      (selectedPlaneWhiteColour d) d.sourceSlots (.inr 1) dirs
      (fun k l => selectedPlaneDirections_length_le_two (d.legs k l))
      (scalarOccurrence_blackVertex d) (scalarOccurrence_whiteVertex d)
      o.2.2 d.fields_even (by decide) 0
  have hOne : (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0 e) = 1 := by
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← monomialBasis_empty]
    simp
  have eqRow :
      selectedP180LatticeOccurrenceTerm D g j L U o.1 (.inr 1) o.2 =
        selectedPlaneOccurrenceFactor d • row u := by
    rw [hrow u, hOne]
    exact nativePositionPlacedHistoryRow_factor _ _ _ _ _ _ _ _ _ _ _ _
  have hmass₀ := (hmass u).2.1
  dsimp only at hmass₀
  rw [hOne, enorm_one, one_mul] at hmass₀
  rw [eqRow, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def]
  refine mul_le_mul' le_rfl (le_trans ?_ hmass₀) |>.trans ?_
  · rw [← lintegral_one]
    exact lintegral_mono fun x =>
      referenceUV_torusSteinerWeight_one_le _ _ hκ (R • x)
  · unfold occurrenceEnvelope
    refine le_trans ?_ (mul_le_mul' (Finset.prod_le_prod fun k _ => hu k) le_rfl)
    let K := (∑ k, (dirs (d.pick (.inl k)).1 (d.pick (.inl k)).2).length) +
      ∑ k, (dirs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2).length
    let F := ‖selectedPlaneOccurrenceFactor d‖ₑ
    let Q := ∏ k, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(u k).variation
    change F * (Q * (ENNReal.ofReal (B/R)^d.r *
      ENNReal.ofReal (((384/Real.pi^2)*R)^(d.q-d.r)) * ENNReal.ofReal ((2*R)^K))) ≤
      Q * (F * ENNReal.ofReal ((B/R)^d.r * ((384/Real.pi^2)*R)^(d.q-d.r) * (2*R)^K))
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (B/R)^d.r * ((384/Real.pi^2)*R)^(d.q-d.r)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (B/R)^d.r),
      ENNReal.ofReal_pow (by positivity : 0 ≤ B/R)]
    exact le_of_eq (by ac_rfl)

/-- The plane history, on the same labels and at the same degree price,
satisfies the corresponding occurrence bound. -/
theorem selectedScalarOccurrence_plane_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (V : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞) (o : SelectedP180ScalarOccurrence),
        let d := o.2.1
        let v := selectedPlaneVertexInput d V o.1
        ∀ [∀ k, IsFiniteMeasure (v k).variation],
        (∀ p, M p ≠ ⊤) →
        (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(v k).variation) ≤
          M (inputTuple o.1 d.r ⟨d,rfl⟩ k)) →
        (selectedP180PlaneOccurrenceTerm D g j V o.1 (.inr 1) o.2).variation univ ≤
          occurrenceEnvelope B j M o.1 d := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hc V M o d v _ hM hv
  let A := selectedPlaneOccurrenceFamily d
  let dirs := fun k l => selectedPlaneDirections (d.legs k l)
  let hSlots (k : Fin (d.r+1)) : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨.inl ⟨0,d.fields_positive k⟩⟩
  have hBound := H i g j hz κ hκ hc A d.pick (scalarOccurrence_blackVertex d)
    (scalarOccurrence_whiteVertex d) o.2.2 0 (selectedPlaneBlackColour d)
    (selectedPlaneWhiteColour d) dirs
    (fun k l => selectedPlaneDirections_length_le_two (d.legs k l)) hSlots
    d.sourceSlots (.inr 1) v (selectedPlaneOccurrenceFactor d)
    (fun k => (hv k).trans_lt (lt_top_iff_ne_top.mpr (hM _)))
  refine (le_trans ?_ hBound.2).trans ?_
  · rw [← lintegral_one]
    exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)
  · unfold occurrenceEnvelope
    apply mul_le_mul' (Finset.prod_le_prod fun k _ => hv k)
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    let x (k : Fin d.q) := dirs (d.pick (.inl k)).1 (d.pick (.inl k)).2
    let y (k : Fin d.q) := dirs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2
    exact (planeHistory_line_cost_le o.2.2.2.val x y B R hB.le (by positivity)).trans_eq
      (by rw [wickSpanningTrees_toList_length o.2.2.1.val o.2.2.1.property])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
