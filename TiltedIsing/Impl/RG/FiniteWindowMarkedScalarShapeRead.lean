-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedHaarRead
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import TiltedIsing.Impl.Reference.PlaneOrientation
import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileCumulant
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarProfileWick
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

public section

open MeasureTheory TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem markedShape_insertion_fastWedge
    {m : ℕ} (c L T : ℝ) (a : ℂ) (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (y : ∀ i, Pos (d.fields i) (d.sources i)) (E : Fin 2 → ℝ × ℝ) :
    let A := selectedPlaneOccurrenceFamily d
    let dir (i : Fin (d.r+1)) (l : Fin (d.fields i)) := selectedPlaneDirections (d.legs i l)
    let pos (z : JetKernelOneStepInputSlots d.fields) := y z.1 (.inl z.2)
    let b (k : Fin d.q) := d.pick (.inl k)
    let e (k : Fin d.q) := d.pick (.inr (.inl k))
    let X := GeneratorSpace (irDim c L)
    let B (h : Fin d.q) (l : Fin (irDim c L)) :=
      nativeOrdinaryOccurrenceJet c L T a (selectedPlaneBlackColour d h,true)
        ((dir (b h).1 (b h).2).map E) (pos (b h)) (phiIdx l false)
    let V (k : Fin d.q) (l : Fin (irDim c L)) :=
      nativeOrdinaryOccurrenceJet c L T a (selectedPlaneWhiteColour d k,false)
        ((dir (e k).1 (e k).2).map E) (pos (e k)) (phiIdx l true)
    let F := (firstStepGaussianLinearGeneratorMap B V).prodMap (LinearMap.id : X →ₗ[ℂ] X)
    let v := gaussianPhysicalSourceVectors (m := d.q) (q := d.q) id id (Fin.elim0 : Fin 0 → X)
    ∀ i, A.insertion (F ∘ v) i =
      ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        (nativeOrdinaryFastJet c L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)), (0 : X))) := by
  classical
  intro A dir pos b e X B V F v i
  let enum := slotEnum d.q 0
  let index := jetKernelOneStepInputEnum d.fields
  let σ := (enum.symm.trans d.pick).trans index
  have hA : A = firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d.fields) σ := rfl
  let W (p : JetKernelOneStepInputSlots d.fields) : X × X :=
    (nativeOrdinaryFastJet c L T a (d.legs p.1 p.2).1 ((dir p.1 p.2).map E) (pos p), 0)
  have hvec (p : Fin (d.q+d.q+0)) : F (v p) = W (d.pick (enum.symm p)) := by
    obtain ⟨k,rfl⟩ := enum.surjective p
    rw [enum.symm_apply_apply]
    rcases k with k | k | k
    · have hk := slotEnum_inl d.q 0 k
      change enum (.inl k) = _ at hk
      rw [hk]
      simp only [v, gaussianPhysicalSourceVectors, Fin.append_left, id]
      have hc : (d.legs (b k).1 (b k).2).1 = (selectedPlaneBlackColour d k, true) :=
        Prod.ext rfl (d.black k)
      change F (blackVector k, 0) = W (b k)
      simp [F, W, B, hc, nativeOrdinaryFastJet]
    · have hk := slotEnum_inr_inl d.q 0 k
      change enum (.inr (.inl k)) = _ at hk
      rw [hk]
      simp only [v, gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right, id]
      have hc : (d.legs (e k).1 (e k).2).1 = (selectedPlaneWhiteColour d k, false) :=
        Prod.ext rfl (d.white k)
      change F (whiteVector k, 0) = W (e k)
      simp [F, W, V, hc, nativeOrdinaryFastJet]
    · exact k.elim0
  change A.insertion (F ∘ v) i = ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l => W ⟨i,l⟩)
  rw [hA, show F ∘ v = ((W ∘ index.symm) ∘ σ) from funext fun p => by
      rw [Function.comp_apply, hvec]
      simp [σ]]
  rw [firstTreeOccurrenceRelabel_insertion]
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def, index,
      Equiv.symm_apply_apply]

/-- The scalar cumulant may use the black and white indices of the
selected occurrence shape directly. Its Wick sign is the one of
that very enumeration, before any change to a canonical role order. -/
theorem packet9MarkedScalarShape_eq_wickDensities
    (w : Window) (g : ℝ) (j : ℕ) {m : ℕ} [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) (y : ∀ i, Pos (d.fields i) (d.sources i)) :
    let A := selectedPlaneOccurrenceFamily d
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (d.r+1)) (l : Fin (d.fields i)) := selectedPlaneDirections (d.legs i l)
    let pos (z : JetKernelOneStepInputSlots d.fields) := y z.1 (.inl z.2)
    let b (k : Fin d.q) := d.pick (.inl k)
    let e (k : Fin d.q) := d.pick (.inr (.inl k))
    let M := (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) (pos ∘ b) (pos ∘ e)
      (fun k => dir (b k).1 (b k).2) (fun k => dir (e k).1 (e k).2)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        (nativeOrdinaryFastJet c w.L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)),
          (0 : GeneratorSpace (irDim c w.L))))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A M H.1.val H.2.val := by
  classical
  intro A c T a C E dir pos b e M
  let X := GeneratorSpace (irDim c w.L)
  let σ := ((slotEnum d.q 0).symm.trans d.pick).trans (jetKernelOneStepInputEnum d.fields)
  have hA : A = firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d.fields) σ := rfl
  have heven : ∀ i, Even (A.words i).length := by
    rw [hA]
    exact firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using d.fields_even i)
  have H := nativeOrdinaryLabelledCumulant_eq_signedHistories c w.L T a C A heven
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) (pos ∘ b) (pos ∘ e)
    (fun k => (dir (b k).1 (b k).2).map E) (fun k => (dir (e k).1 (e k).2).map E)
    (Fin.elim0 : Fin 0 → X)
  let wFast (i : Fin (d.r+1)) := ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
    (nativeOrdinaryFastJet c w.L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)), (0 : X)))
  have hW := funext (markedShape_insertion_fastWedge c w.L T a d y E)
  change A.insertion _ = wFast at hW
  have hCombined := H.trans (signedHistories_eq_unitDensities A M (Fin.elim0 : Fin 0 → X))
  have hPlaced := (congrArg (gaussianCovarianceJointCumulant (Matrix.diagonal C)) hW).symm.trans
    hCombined
  change scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) wFast)) = _
  rw [hPlaced, ExteriorAlgebra.ιMulti_zero_apply, map_smul, map_one, map_smul, scalarPart_one,
    smul_eq_mul, mul_one]
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity, retainedGenerator_coord_eq_one, mul_one]

/-- At a fixed compatible scalar shape, a translation-invariant product of source tests
gives the signed Haar-restored sum of that shape's placed histories. -/
theorem packet9MarkedScalarShape_read_eq_placed
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {m : ℕ} (anchor : Fin m)
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (G : ∀ i, Pos (d.fields i) (d.sources i) → ℂ)
    (hG : ∀ i, Measurable (G i)) (B : Fin (d.r+1) → ℝ) (hB : ∀ i y, ‖G i y‖ ≤ B i)
    (φ : (Fin m → ReferenceUVSquareTorus (packet7InitialRadius w.D/2*w.L)) → ℂ) (Bφ : ℝ) :
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let τ (x : Pos 0 m) := φ (fun l =>
      referenceUV_relativeTorusPositions T (.inr anchor) x (.inr l))
    let A := selectedPlaneOccurrenceFamily d
    let V := selectedPlaneVertexInput d U col
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let W i (y : Pos (d.fields i) (d.sources i)) :=
      ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
          ((selectedPlaneDirections (d.legs i l)).map E) (y (.inl l)))
    let Q i := ∑ u : Finset (Fin (4*irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T (V i)]) • basis _ u
    (∀ i, IsFiniteMeasure (V i).variation) →
    Measurable φ → (∀ x, ‖φ x‖ ≤ Bφ) →
    (∀ y : ∀ i, Pos (d.fields i) (d.sources i),
      let x : Pos 0 m := Sum.elim Fin.elim0 (fun l => y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2))
      (∏ i, G i (y i)) = τ x) →
    selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        (T : ℂ)^2 * ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
            A d.pick H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
              (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots (.inr anchor) V
              (selectedPlaneOccurrenceFactor d)] := by
  classical
  intro c s T τ A V a C E W Q hV hφ hφBound hGprod
  let (i : Fin (d.r+1)) := hV i
  let F := selectedPlaneOccurrenceFactor d
  let Y := ∀ i, Pos (d.fields i) (d.sources i)
  let Dir i l := selectedPlaneDirections (d.legs i l)
  let pos (y : Y) (p : JetKernelOneStepInputSlots d.fields) := y p.1 (.inl p.2)
  let b (k : Fin d.q) := d.pick (.inl k)
  let e (k : Fin d.q) := d.pick (.inr (.inl k))
  let χ := selectedPlaneBlackColour d
  let ψ := selectedPlaneWhiteColour d
  let cov (p : (Fin d.q → ℝ × ℝ) × (Fin d.q → ℝ × ℝ)) :=
    (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance χ ψ p.1 p.2
      (fun k => Dir (b k).1 (b k).2) (fun k => Dir (e k).1 (e k).2)
  let coords (y : Y) := (pos y ∘ b, pos y ∘ e)
  let M (y : Y) := cov (coords y)
  let x (y : Y) : Pos 0 m := Sum.elim Fin.elim0
    (fun l => y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2))
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (V i))
  let : ∀ i, IsFiniteMeasure (referenceUV_restoreCoefficient T (V i)).variation :=
    fun i => isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (V i))
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  let κ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (y : Y) :=
    τ (x y) * nativePositionHistoryDensity A (M y) H.1.val H.2.val
  have hCoords : Measurable coords := by
    exact (Measurable.of_eval fun l => (measurable_pi_apply
      (Sum.inl (b l).2 : Fin (d.fields (b l).1) ⊕ Fin (d.sources (b l).1))).comp
      (measurable_pi_apply (b l).1)).prodMk
      (Measurable.of_eval fun l => (measurable_pi_apply
        (Sum.inl (e l).2 : Fin (d.fields (e l).1) ⊕ Fin (d.sources (e l).1))).comp
        (measurable_pi_apply (e l).1))
  obtain ⟨hC,K,hK,hIn⟩ := selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L
    (zAt w g j) j χ ψ (fun k => Dir (b k).1 (b k).2) (fun k => Dir (e k).1 (e k).2)
  have hx : Measurable x := Measurable.of_eval fun l => by
    rcases l with l | l
    · exact Fin.elim0 l
    · exact (measurable_pi_apply (Sum.inr (d.sourceSlots l).2)).comp
        (measurable_pi_apply (d.sourceSlots l).1)
  have hrel : Measurable (referenceUV_relativeTorusPositions T (.inr anchor : Fin 0 ⊕ Fin m)) :=
    referenceUV_relativeTorusPositions_measurable T (Sum.inr anchor : Fin 0 ⊕ Fin m)
  have hτ : Measurable τ := by
    apply hφ.comp
    exact Measurable.of_eval fun l => (measurable_pi_apply (.inr l : Fin 0 ⊕ Fin m)).comp hrel
  have hτPin (y : Pos 0 m) : τ (referenceUV_wrapReanchor T (.inr anchor) y) = τ y := by
    unfold τ
    rw [relativeTorusPositions_wrapReanchor]
  have hInt (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) : μ.Integrable (κ H) := by
    have hcont := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
    have hi := finiteWindowHistoryDensity_integrable μ.variation (cov ∘ coords)
      (hC.measurable.comp hCoords) _ hcont K hK (fun y => hIn (coords y))
    exact hi.bdd_mul (hτ.comp hx).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hφBound _)
  have hCumulant := packet8_finiteWindow_profileCumulant_eq_integral w g j
    (fun i l => (d.legs i l).1) (fun i l => (Dir i l).map E) V G hG B hB scalarPart
  change F * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) = _
  rw [hCumulant]
  have hRead :
      (∫ᵛ y, (∏ i, G i (y i)) * scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (W i (y i)))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ y, κ H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    rw [← VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hInt H)]
    apply VectorMeasure.integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    have hw := scalarCumulant_eq_fastWedge c w.L T a (Matrix.diagonal C)
      (fun i l => (d.legs i l).1) (fun i l => (Dir i l).map E) (fun i l => y i (.inl l))
    change _ * scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (W i (y i)))))) = _
    rw [hw, packet9MarkedScalarShape_eq_wickDensities w g j d y, hGprod y]
    simp only [κ, ← Finset.mul_sum]
    rfl
  rw [hRead, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  have hPin := packet9MarkedScalarHistory_restored_eq_placed d.fields_even anchor
    w g j A d.pick H 0 χ ψ Dir d.sourceSlots V φ Bφ hφ hφBound
  change (∫ᵛ y, κ H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _ at hPin
  rw [hPin]
  let row (factor : ℂ) := nativePositionPlacedHistoryRow
    (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) A d.pick H 0 χ ψ Dir
    d.sourceSlots (.inr anchor) V factor
  let read (ν : VM 0 m) := ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
  have hScaled : read (row F) = F * read (row 1) := by
    have hr (factor : ℂ) := packet9MarkedPlacedScalar_integral anchor w g j
      A d.pick H 0 χ ψ Dir d.sourceSlots V factor τ hτ Bφ (fun _ => hφBound _) hτPin
    dsimp only [read, row]
    rw [hr F, hr 1, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by simp only [one_mul]; ring
  change F * ((T : ℂ)^2 * read (row 1)) = (T : ℂ)^2 * read (row F)
  rw [hScaled]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
