-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstConservedExit
import all TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Grouped UV-first orders on the admitted annular reference -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 Packet3

/-- Each fixed scalar history is integrable for finite input variations.
The bound on its integral over line displacements is uniform in the
positions of the input blocks. -/
theorem routeB_scalarHistoryIntegrable_of_finiteVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1 / 2) {m : ℕ}
    (Y : SelectedPlaneWords)
    (shape : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (col : Fin (m+1) → Fin 3) :
    routeBReceiverHistoryIntegrable (packet7C3SelectedChart P i) g j Y shape col := by
  classical
  let D := packet7C3SelectedChart P i
  let R := ((2 : ℝ)^j)⁻¹
  let A := selectedPlaneOccurrenceFamily shape
  let U := selectedPlaneVertexInput shape Y col
  let τ := referenceUV_coefficientProduct U
  let dirs := fun v l => selectedPlaneDirections (shape.legs v l)
  let χ := selectedPlaneBlackColour shape
  let ψ := selectedPlaneWhiteColour shape
  let factor := selectedPlaneOccurrenceFactor shape
  let anchor : Fin 0 ⊕ Fin (m+1) := .inr ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨B, κ, _, hκ, hBound⟩ := selectedPositionPlaneHistory_section_le P
  have hOuter (l : Fin (shape.q + shape.q)) :
      (finSumFinEquiv (m := shape.q + shape.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  have hBlack : A.blackVertex = fun k => (shape.pick (.inl k)).1 := by
    funext k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]
  have hWhite : A.whiteVertex = fun k => (shape.pick (.inr (.inl k))).1 := by
    funext k
    have hIndex : k.addNat shape.q = Fin.natAdd shape.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hSplit : finSumFinEquiv.symm (k.addNat shape.q) = Sum.inr k := by
      rw [hIndex]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    simp only [hOuter, Sum.map_inl, hSplit, Equiv.sumAssoc_apply_inl_inr]
  let (v : Fin (shape.r+1)) : IsFiniteMeasure (U v).variation :=
    complexMeasure_isFiniteMeasure_variation _
  let : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite U
  intro H
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let μ := Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))
  let place (p : PlacedBlocks shape.fields shape.sources × X) :=
    nativePositionHistoryPlacement A shape.pick H 0 p.1 p.2
  let density (p : PlacedBlocks shape.fields shape.sources × X) :=
    factor * planeHistoryDensityAt D g j A shape.pick χ ψ dirs H.1.val H.2.val (place p)
  change Integrable density (τ.variation.prod μ)
  have hMeas : Measurable density :=
    (planeHistoryPlaced_measurable D g j hz A shape.pick H 0 χ ψ dirs
       shape.sourceSlots anchor factor).1
  let d (e : Fin shape.q) := dirs (shape.pick (.inl e)).1 (shape.pick (.inl e)).2
  let e (h : Fin shape.q) := dirs (shape.pick (.inr (.inl h))).1 (shape.pick (.inr (.inl h))).2
  let ks (h : Fin H.1.val.toList.length) :=
    (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
  let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
    (∑ h, (e (contractionResidualWhite H.2.val h)).length)
  let C := (∏ h : Fin H.1.val.toList.length, ENNReal.ofReal (B * R^(ks h) / R)) *
    (‖factor‖ₑ * ENNReal.ofReal (((384/Real.pi^2)*R)^(shape.q-H.1.val.toList.length) * (2*R)^kr))
  have hC : C < ⊤ := ENNReal.mul_lt_top
    (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top) ENNReal.ofReal_lt_top)
  have hSection (y : PlacedBlocks shape.fields shape.sources) :
      (∫⁻ x, ‖density (y,x)‖ₑ ∂μ) ≤ C := by
    let pos (x : X) (l : Σ v, Fin (shape.fields v)) := place (y,x) l.1 (.inl l.2)
    let u (x : X) (h : Fin shape.q) := pos x (shape.pick (.inl h))
    let v (x : X) (h : Fin shape.q) := pos x (shape.pick (.inr (.inl h)))
    have hR : 0 < R := by dsimp [R]; positivity
    have hSlots (v : Fin (shape.r+1)) : Nonempty (Fin (shape.fields v) ⊕ Fin (shape.sources v)) :=
      ⟨.inl ⟨0, shape.fields_positive v⟩⟩
    have hDisp (x : X) (h : Fin H.1.val.toList.length) :
        v x (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
          u x (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = x h :=
      (nativePositionPlanarPlacement_geometry A shape.pick hBlack hWhite H 0
        shape.sourceSlots anchor R 0 hR le_rfl hSlots y x).1 h
    have hOrder (h : Fin H.1.val.toList.length) : ks h ≤ 4 :=
      Nat.add_le_add (selectedPlaneDirections_length_le_two _) (selectedPlaneDirections_length_le_two _)
    exact hBound i g j hz 0 le_rfl hκ.le A H.1.val H.2.val χ ψ d e hOrder u v hDisp
      (fun _ => factor) ‖factor‖ₑ (fun x => by
        refine le_mul_of_one_le_right' (Finset.one_le_prod fun h _ => ?_)
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (one_le_referenceUV_steinerEdgeWeight_zero (R • x h) 0))
  refine ⟨hMeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod _ hMeas.enorm.aemeasurable]
  exact (lintegral_mono hSection).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hC (measure_lt_top _ _))

/-- The grouped positive-order comparison in the annular calibration binder. -/
theorem routeB_groupedUVFirstOrders_of_annularConservedPredecessors
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneVariationOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) {band : ℝ} :
    let D := packet7C3SelectedChart P i
    let Y j := (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
    let R j := prepared D g j (T j)
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    Packet9FourierSupportedIn band J →
    (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
    (∀ j, RouteBScalarConservedPredecessorRows (m := m) D g j (Y j) (R j) c) →
    ∀ j n : ℕ, 0 < n →
          ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
            (∑' o : {o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} //
              routeBMarkedScalarAllocation o.val.2.2.1 = key},
              routeBMarkedTestedPlaneHistory (packet7C3SelectedChart P i) g ⟨m, Nat.lt_succ_self m⟩
                (fun l ω => packet9TransportedSourceR
                  (packet9ChiralityTransport (packet7C3SelectedChart P i) c) (a l) k ω)
                j (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose o.val.val) =
            ∑' o : {o : {o : (Fin (m+1) → Fin 3) ×
                SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
                o.2.r + 1 = n} // routeBMarkedScalarAllocation o.val.2 = key},
              routeBTestedPlaneOccurrence (packet7C3SelectedChart P i) g j
                (routeBReceiverAlternated (prepared (packet7C3SelectedChart P i) g j (T j)))
                a k o.val.val := by
  intro D Y R J hJ hz hConserved j
  exact routeB_groupedUVFirstOrders_of_conservedPredecessors
    D g j (hz j) ⟨m, Nat.lt_succ_self m⟩ (Y j) (R j) c a k hJ
    (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose_spec.1
    (fun shape ω => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (Y j) shape (packet9MarkedChiralityColour ∘ ω))
    (fun shape col => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (routeBReceiverAlternated (R j)) shape col)
    (hConserved j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
