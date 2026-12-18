-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import Mathlib.Tactic

/-! # Signed differences of the support-free torus Taylor rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem positionQuadraticTorusTaylor_sub (T : ℝ) [Fact (0 < T)]
    (k : ℕ) (moment : ℝ × ℝ → ℝ) (hm : Measurable moment)
    (C : ℝ) (hC : ∀ v : ℝ × ℝ, ‖v‖ ≤ T/2 → ‖moment v‖ ≤ C)
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let J := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor T (.inl 0))
      (nativeSquareQuadraticDisplacement T) k moment
    J (U-V) = J U - J V := by
  intro J
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let pin := referenceUV_wrappedCoefficientReanchor (f := 2) (q := 0) T (.inl 0)
  let η := pin U
  let θ := pin V
  have : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) U)
  have : IsFiniteMeasure θ.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) V)
  let u : X → ℝ × ℝ := fun x => referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
  let m : X → ℝ := fun x => moment (u x)
  have hu : Measurable u :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hT : 0 < T := Fact.out
  have hub (x : X) : ‖u x‖ ≤ T/2 := by
    let q := referenceUV_toSquareTorus T (x (.inl 1)-x (.inl 0))
    change ‖referenceUV_squareCellLift T q‖ ≤ T/2
    rw [referenceUV_squareCellLift_norm T hT, Prod.norm_def]
    exact max_le
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.1))
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.2))
  have hbound (x : X) : ‖m x‖ ≤ C := hC _ (hub x)
  have hm' : Measurable m := hm.comp hu
  have hη : Integrable m η.variation :=
    Integrable.of_bound hm'.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hθ : Integrable m θ.variation :=
    Integrable.of_bound hm'.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  change (VectorMeasure.mapGm nativeQuadraticJetPin)
      (referencePlanar_p115_taylorJetMeasure k (pin (U-V)) u m) =
    (VectorMeasure.mapGm nativeQuadraticJetPin)
      (referencePlanar_p115_taylorJetMeasure k η u m) -
    (VectorMeasure.mapGm nativeQuadraticJetPin)
      (referencePlanar_p115_taylorJetMeasure k θ u m)
  have hpin : pin (U-V) = η-θ := map_sub pin U V
  rw [hpin, nativeLabelledTaylorJetMeasure_sub k η θ u hu m hm' hη hθ, map_sub]

private theorem positionQuadraticComponent_measurable (i : Fin 2) :
    Measurable (fun v => nativePositionQuadraticComponent v i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private theorem norm_positionQuadraticComponent_le (i : Fin 2) (v : ℝ × ℝ) :
    ‖nativePositionQuadraticComponent v i‖ ≤ ‖v‖ := by
  fin_cases i
  · exact norm_fst_le _
  · exact norm_snd_le _

private theorem positionFirstTorusTaylor_sub {f m : ℕ}
    (T κ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂V.variation) < ⊤)
    (b : Fin f × Fin 2) :
    let geom := nativePositionTrimGeometryT T r hr
    let J W := nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin W) b
    J (U-V) = J U - J V := by
  intro geom row
  obtain ⟨_, J, _, hRows, _, _, hDiff, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 T r κ hr hκ pin
  have hRow (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : J W b = row W :=
    congrFun (hRows W).2 b
  rw [← hRow (U-V), ← hRow U, ← hRow V]
  exact (hDiff U V hU hV b).1

/-- The common torus Taylor branch commutes with a signed difference of
two inputs with finite pretrim spatial mass. -/
theorem NativePositionTrim.torus_measure_sub_of_weighted {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (T κ r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)] (hr : 0 < r) (hκ : 0 < κ)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂V.variation) < ⊤)
    (b : trim.Branch) :
    let geom := nativePositionTrimGeometryT T r hr
    trim.measure geom (U-V) b = trim.measure geom U b - trim.measure geom V b := by
  intro geom
  cases trim with
  | keep => rfl
  | quadratic hf hm _ =>
    subst f m
    change nativeSquareQuadraticTrimRow T (U-V) b =
      nativeSquareQuadraticTrimRow T U b - nativeSquareQuadraticTrimRow T V b
    refine positionQuadraticTorusTaylor_sub T 1
      (fun v => nativePositionQuadraticComponent v b.1 * nativePositionQuadraticComponent v b.2)
      ((positionQuadraticComponent_measurable b.1).mul (positionQuadraticComponent_measurable b.2))
      ((T/2)*(T/2)) (fun v hv => ?_) U V
    rw [norm_mul]
    exact mul_le_mul ((norm_positionQuadraticComponent_le _ v).trans hv)
      ((norm_positionQuadraticComponent_le _ v).trans hv) (norm_nonneg _) (half_pos (Fact.out : 0 < T)).le
  | slope hf hm _ =>
    subst f m
    change nativeSquareQuadraticSlopeTrimRow T (U-V) b =
      nativeSquareQuadraticSlopeTrimRow T U b - nativeSquareQuadraticSlopeTrimRow T V b
    exact positionQuadraticTorusTaylor_sub T 0 _ (positionQuadraticComponent_measurable b)
      (T/2) (fun v hv => (norm_positionQuadraticComponent_le _ v).trans hv) U V
  | quartic hf _ _ =>
    subst f
    exact positionFirstTorusTaylor_sub T κ r hr hκ (.inl (0 : Fin 4)) U V hU hV b
  | marked _ hm _ =>
    subst m
    exact positionFirstTorusTaylor_sub T κ r hr hκ (.inr (0 : Fin 1)) U V hU hV b

/-- The torus trim charges the variation of the signed difference of
the shared pretrim families. The field divisor is common to both. -/
theorem nativePositionTrimFamily_torus_difference_mass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (hf : ∀ i, 0 < f i)
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ζ : ℂ)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂(U i).variation) < ⊤)
    (hV : ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂(V i).variation) < ⊤) :
    let geom := nativePositionTrimGeometryT T r hr
    let F := nativePositionTrimFamily trim geom ζ
    nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        T κ ρ (r/2) (r/2) (fun b => (trim b.1).directions b.2) (F U - F V) ≤
      (8 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass f T κ ρ (r/2) r dirs (fun i => (ζ⁻¹^(f i/2)) • (U i - V i)) := by
  intro geom F
  have hSub : F (U-V) = F U - F V := by
    funext b
    simp only [F, nativePositionTrimFamily, Pi.sub_apply, ← smul_sub]
    rw [(trim b.1).torus_measure_sub_of_weighted T κ r hr hκ (U b.1) (V b.1) (hU b.1) (hV b.1)]
  rw [← hSub]
  exact nativePositionTrimFamily_torus_mass_le trim hf T κ ρ r hr hκ hρ ζ (U-V)
    (fun i => isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le)

end TiltedIsing.Impl.Reference.Packet7R1
