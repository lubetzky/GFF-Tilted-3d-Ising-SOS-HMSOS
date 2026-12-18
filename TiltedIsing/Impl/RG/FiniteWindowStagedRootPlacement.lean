-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedPairing
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledCoordinates
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge

/-! # Empty placement of the scalar root on mixed vertex measures -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

/-- Projecting away the external generators leaves the scalar cumulant
unchanged. The resulting ordered placement keeps every fast slot. -/
theorem stagedWedge_scalarCumulant_eq_emptyPlacement
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    {r : ℕ} (tt : Fin r → StagedTerm w) (y : ∀ i, Pos (tt i).f 0) :
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let X (i : Fin r) := stagedWedge w (tt i).β (tt i).rdirs (y i ∘ Sum.inl)
    let V (i : Fin r) := nativeOrdinaryPlacedJetWord c w.L T a (fun k => (tt k).β)
      (fun k => (tt k).rdirs) (fun _ _ => none) (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c w.L))
      i (y i)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i))))) =
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) V)) := by
  intro c T a X V
  let M : GeneratorSpace (irDim c w.L) →ₗ[ℂ] GeneratorSpace (irDim c w.L) := 0
  let B (i : Fin r) := splitAlg (substitute (X i))
  have hV (i : Fin r) :
      ExteriorAlgebra.map (LinearMap.id.prodMap M) (B i) = V i := by
    simp only [B, X, V, stagedWedge, substitute, splitAlg, nativeOrdinaryPlacedJetWord,
      ExteriorAlgebra.map_apply_ιMulti, Option.elim, Function.comp_apply]
    congr 1
    funext l
    have h := nativeOrdinary_split_shift_occurrenceJet c w.L T a ((tt i).β l)
      ((tt i).rdirs l) (y i (.inl l))
    simp only [Function.comp_apply]
    change _ = (nativeOrdinaryFastJet c w.L T a ((tt i).β l) ((tt i).rdirs l) (y i (.inl l)), 0)
    rw [show (LinearMap.prod xiGen phiGen)
        (shiftGen (stagedJet w ((tt i).β l) ((tt i).rdirs l) (y i (.inl l)))) = _ from h]
    simp only [M, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.zero_apply]
  have hNat := gaussianCovarianceJointCumulant_map_external (Matrix.diagonal C) M B
  simp only [hV] at hNat
  rw [scalarPart_phiEmbed, scalarPart_phiEmbed, hNat, SiteCluster.algebraMapInv_map]

/-- The signed regular-root coordinate is the fully contracted cumulant
against the mixed product of restored ordinary and localized direction
measures. The factorial and the coefficients of the incoming words stay
on their original slots. -/
theorem stagedCumulantTestWithCovariance_selectedVertices_scalar_eq_emptyPlacement
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) {r : ℕ}
    (tt : Fin r → StagedTerm w) (ordinary : Fin r → Bool) :
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let V (y : ∀ i, Pos (tt i).f 0) (i : Fin r) :=
      nativeOrdinaryPlacedJetWord c w.L T a (fun k => (tt k).β)
        (fun k => (tt k).rdirs) (fun _ _ => none)
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c w.L)) i (y i)
    stagedCumulantTestWithCovariance w C ∅ r
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) * ∫ᵛ y, ((r.factorial : ℂ)⁻¹) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal C) (V y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ordinary)] := by
  intro c T a V
  let X (y : ∀ i, Pos (tt i).f 0) (i : Fin r) := stagedWedge w (tt i).β (tt i).rdirs (y i ∘ Sum.inl)
  let v (y : ∀ i, Pos (tt i).f 0) (i : Fin r) : PreparedCoords w :=
    fun U => (basis _).coord U (X y i)
  have hShell (y : ∀ i, Pos (tt i).f 0) (i : Fin r) :
      packet9ShellOfCoordinates (v y i) = X y i := by
    apply (basis _).repr.injective
    apply Finsupp.ext
    intro U
    exact stagedShell_coord w (v y i) U
  have hPoint (y : ∀ i, Pos (tt i).f 0) :
      stagedCumulantTestWithCovariance w C ∅ r (v y) = ((r.factorial : ℂ)⁻¹) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal C) (V y))) := by
    rw [stagedCumulantTestWithCovariance_apply]
    simp only [hShell]
    exact congrArg (((r.factorial : ℂ)⁻¹) * ·)
      (stagedWedge_scalarCumulant_eq_emptyPlacement w C tt y)
  rw [stagedMultilinearTest_selectedVertices_eq_integral]
  congr 1
  exact congrArg (fun (F : (∀ i, Pos (tt i).f 0) → ℂ) =>
    ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (stagedVertexMeasure tt ordinary)]) (funext hPoint)

/-- The signed regular-root coordinate is the fully contracted cumulant
against the mixed product of restored ordinary and localized direction
measures. The factorial and the coefficients of the incoming words stay
on their original slots. -/
theorem stagedCumulantTest_selectedVertices_scalar_eq_emptyPlacement
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (tt : Fin r → StagedTerm w) (ordinary : Fin r → Bool) :
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let V (y : ∀ i, Pos (tt i).f 0) (i : Fin r) :=
      nativeOrdinaryPlacedJetWord c w.L T a (fun k => (tt k).β)
        (fun k => (tt k).rdirs) (fun _ _ => none)
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c w.L)) i (y i)
    stagedCumulantTest w g j ∅ r
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) * ∫ᵛ y, ((r.factorial : ℂ)⁻¹) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal (stagedStepCov w g j)) (V y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedVertexMeasure tt ordinary)] :=
  stagedCumulantTestWithCovariance_selectedVertices_scalar_eq_emptyPlacement w
    (stagedStepCov w g j) tt ordinary

/-- A scalar test with the slot image signs is bounded by its ordinary
translation integral and the product of the original variations. -/
theorem stagedVertexMeasure_scalar_le_of_ordinaryShifts
    (w : Window) {r p : ℕ} (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r)
    (F : (∀ i, Pos (tt i).f 0) → ℂ) (hF : Measurable F) (B : ℝ)
    (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ (y : ∀ i, Pos (tt i).f 0) (k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement (stagedTorus w) (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y)
    (cost : ℝ≥0∞) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let ord (i : Fin r) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (hPrice : ∀ (y : ∀ i, Pos (tt i).f 0), (∫⁻ a : Fin p → ReferenceUVSquareTorus T,
      ‖F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i))‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤ cost) →
    ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (stagedVertexMeasure tt ord)]‖ₑ ≤
      cost * ∏ i, (tt i).kernel.variation Set.univ := by
  classical
  intro T ord hPrice
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI (i : Fin r) : IsFiniteMeasure (tt i).kernel.variation := (tt i).finite_variation
  let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
  rw [stagedVertexMeasure_pair_eq_ordinaryShifts_of_imageSigns w tt o F hF B hB hImage]
  have hAt (y : ∀ i, Pos (tt i).f 0) :
      ‖∫ a : Fin p → ReferenceUVSquareTorus T,
        F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i))‖ₑ ≤ cost :=
    (enorm_integral_le_lintegral_enorm _).trans (hPrice y)
  have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hAt)
  have hMass : μ.variation Set.univ ≤ ∏ i, (tt i).kernel.variation Set.univ := by
    simpa only [Measure.pi_univ] using
      referenceUV_coefficientProduct_variation_le (fun i => (tt i).kernel) Set.univ
  exact (by simpa only [ContinuousLinearMap.opENorm_mul, mul_one] using hInt :
    _ ≤ cost * μ.variation Set.univ).trans (mul_le_mul' le_rfl hMass)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
