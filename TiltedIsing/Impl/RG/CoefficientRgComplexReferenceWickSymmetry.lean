-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePositionSymmetry
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceOrientedSampling
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceRotation
import TiltedIsing.Impl.RG.AllOrderReferenceFactorTransport
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

/-! # Position-space phases of connected reference graphs -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

local notation "Plane" => ReferenceSamplingPlane

/-- The physical frequency action of a symmetry of the adapted
Euclidean coordinates. -/
@[expose] noncomputable def referenceAdaptedFrequencySymmetry
    (D : AdaptedInfraredCutoffData) (R : Plane ≃ₗᵢ[ℝ] Plane) : Plane ≃L[ℝ] Plane :=
  let A := (referencePairCoordinates.trans D.A).trans referencePairCoordinates.symm
  (A.trans R.toContinuousLinearEquiv).trans A.symm

/-- The quarter-turn in adapted coordinates. -/
@[expose] noncomputable def referenceSamplingQuarterTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  let B := Complex.orthonormalBasisOneI.repr
  (B.symm.trans (rotation ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩)).trans B

/-- The reflection in the second adapted coordinate, paired with a
flavor exchange in the Dirac covariance. -/
@[expose] noncomputable def referenceSamplingFlavorReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  let B := Complex.orthonormalBasisOneI.repr
  (B.symm.trans Complex.conjLIE).trans B

private theorem referencePairCoordinates_repr (q : ℂ) :
    referencePairCoordinates (Complex.orthonormalBasisOneI.repr q) = (q.re, q.im) := by
  exact congrArg (fun a : Fin 2 → ℝ => (a 0, a 1)) (Complex.orthonormalBasisOneI_repr_apply q)

private theorem referenceSamplingQuarterTurn_coordinates (p : Plane) :
    let q := referencePairCoordinates p
    referencePairCoordinates (referenceSamplingQuarterTurn p) = (-q.2, q.1) := by
  intro q
  obtain ⟨u, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  simp only [referenceSamplingQuarterTurn, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [show rotation (⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ : Circle) u =
    Complex.I * u from rfl]
  simp [q, referencePairCoordinates_repr, Complex.mul_re, Complex.mul_im]

private theorem referenceSamplingFlavorReflection_coordinates (p : Plane) :
    let q := referencePairCoordinates p
    referencePairCoordinates (referenceSamplingFlavorReflection p) = (q.1, -q.2) := by
  intro q
  obtain ⟨u, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  simp [referenceSamplingFlavorReflection, q, referencePairCoordinates_repr]

private theorem referenceAdaptedFrequencySymmetry_apply
    (D : AdaptedInfraredCutoffData) (R : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) :
    let T := referenceAdaptedFrequencySymmetry D R
    let q := referencePairCoordinates p
    referencePairCoordinates (T p) =
      D.A.symm (referencePairCoordinates (R (referencePairCoordinates.symm (D.A q)))) := by
  simp [referenceAdaptedFrequencySymmetry]

private theorem referenceSamplingGraphPosition_map {n : ℕ} (T : Plane ≃L[ℝ] Plane)
    (x : Fin n → Plane) (i : Option (Fin n)) :
    referenceSamplingGraphPosition (fun j => T (x j)) i = T (referenceSamplingGraphPosition x i) := by
  cases i <;> simp [referenceSamplingGraphPosition]

private theorem coefficientRgComplexReferenceWickGraphLine_amplitude_zeroJets
    (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) {n : ℕ} (tail head : Option (Fin n)) (k : ℕ) (w : Fin 2)
    (hz : ‖z k‖ < 1) (x : Fin n → Plane) :
    let f := referenceLatticeOrientedFlavor D w
    let L := coefficientRgComplexReferenceWickGraphLine (referenceLatticeOriented D)
      (coefficientRgReferenceOrientedDet_pos D) z tail head k f
      JetMultiIndex.zero JetMultiIndex.zero hz
    L.amplitude x =
      𝓕⁻ (fun p : Plane => criticalComplexShells D z true k w
        (referencePairCoordinates ((2 * Real.pi) • p)))
        (referenceSamplingGraphPosition x tail - referenceSamplingGraphPosition x head) := by
  intro f L
  dsimp only [L]
  unfold ReferenceSamplingGraphLine.amplitude
  dsimp only [coefficientRgComplexReferenceWickGraphLine]
  rw [ReferenceCutoffFactor.reverseMomentum_fourier, SchwartzMap.fourierInv_coe]
  apply congrArg (fun f : Plane → ℂ => 𝓕⁻ f
    (referenceSamplingGraphPosition x tail - referenceSamplingGraphPosition x head))
  funext p
  rw [ReferenceCutoffFactor.withMultiplier_spectrum, coefficientRgComplexReferenceSamplingFactor_spectrum]
  simp only [jetLegMultiplier_zero, one_mul, criticalComplexShells_referenceLatticeOriented,
    f, referenceLatticeOrientedFlavor_involutive]

/-- One undifferentiated line in the connected Poisson expansion has
both adapted phases, directly on its actual spatial amplitude. No
choice of independent loop frequencies is needed. The sampling chart
is oriented by relabelling, while phases are stated in the original
physical chart (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgComplexReferenceWickGraphLine_zeroJets_adaptedPhases
    (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) {n : ℕ} (tail head : Option (Fin n)) (k : ℕ) (w : Fin 2)
    (hz : ‖z k‖ < 1) (x : Fin n → Plane) :
    let D' := referenceLatticeOriented D
    let F v := coefficientRgComplexReferenceWickGraphLine D'
      (coefficientRgReferenceOrientedDet_pos D) z tail head k (referenceLatticeOrientedFlavor D v)
      JetMultiIndex.zero JetMultiIndex.zero hz
    let T := referenceAdaptedFrequencySymmetry D referenceSamplingQuarterTurn
    let S := referenceAdaptedFrequencySymmetry D referenceSamplingFlavorReflection
    (F w).amplitude (fun i => referenceDualPosition T (x i)) =
        (if w = 0 then -Complex.I else Complex.I) * (F w).amplitude x ∧
    (F (1 - w)).amplitude (fun i => referenceDualPosition S (x i)) = -(F w).amplitude x := by
  intro D' F T S
  let Z (v : Fin 2) (p : Plane) :=
    criticalComplexShells D z true k v (referencePairCoordinates ((2 * Real.pi) • p))
  let X := referenceSamplingGraphPosition x tail - referenceSamplingGraphPosition x head
  have hT : MeasurePreserving T :=
    (referenceAdapted_isometry_measurePreserving _ referenceSamplingQuarterTurn).1
  have hS : MeasurePreserving S :=
    (referenceAdapted_isometry_measurePreserving _ referenceSamplingFlavorReflection).1
  have hrot (p : Plane) :
      Z w (T p) = (if w = 0 then -Complex.I else Complex.I) * Z w p := by
    change criticalComplexShells D z true k w
      (referencePairCoordinates ((2 * Real.pi) • T p)) = _
    rw [← map_smul T, referenceAdaptedFrequencySymmetry_apply,
      referenceSamplingQuarterTurn_coordinates, ContinuousLinearEquiv.apply_symm_apply]
    simpa only [Z, ContinuousLinearEquiv.symm_apply_apply] using
      (criticalComplexReferenceShell_adaptedPhases D z k w
      (D.A (referencePairCoordinates ((2 * Real.pi) • p)))).1
  have href (p : Plane) : Z (1 - w) (S p) = (-1) * Z w p := by
    change criticalComplexShells D z true k (1 - w)
      (referencePairCoordinates ((2 * Real.pi) • S p)) = _
    rw [← map_smul S, referenceAdaptedFrequencySymmetry_apply,
      referenceSamplingFlavorReflection_coordinates, ContinuousLinearEquiv.apply_symm_apply, neg_one_mul]
    simpa only [Z, ContinuousLinearEquiv.symm_apply_apply] using
      (criticalComplexReferenceShell_adaptedPhases D z k w
      (D.A (referencePairCoordinates ((2 * Real.pi) • p)))).2
  have hF (v : Fin 2) (y : Fin n → Plane) :
      (F v).amplitude y = 𝓕⁻ (Z v)
        (referenceSamplingGraphPosition y tail - referenceSamplingGraphPosition y head) :=
    coefficientRgComplexReferenceWickGraphLine_amplitude_zeroJets D z tail head k v hz y
  simp only [hF, referenceSamplingGraphPosition_map, ← map_sub]
  exact ⟨referenceFourierInv_dualPosition_of_phase T hT (Z w) (Z w) _ hrot X,
    by simpa only [neg_one_mul] using
      referenceFourierInv_dualPosition_of_phase S hS (Z w) (Z (1 - w)) _ href X⟩

private theorem referenceWickMoment_transform {C : AdaptedCutoffConvention} {n : ℕ}
    {E : Type*} [Fintype E]
    (T : Plane ≃L[ℝ] Plane) (hT : MeasurePreserving (referenceDualPosition T))
    (F G : E → ReferenceSamplingGraphLine C n) (a : ℂ) (phase : E → ℂ)
    (jets : Fin n → List Plane)
    (hline : ∀ e (x : Fin n → Plane),
      (G e).amplitude (fun i => referenceDualPosition T (x i)) = phase e * (F e).amplitude x) :
    (∫ x : Fin n → Plane, (a * ∏ e, (G e).amplitude x) *
      ∏ i, referenceVertexJetWeight ((jets i).map T) (x i)) =
      (∏ e, phase e) * ∫ x : Fin n → Plane, (a * ∏ e, (F e).amplitude x) *
        ∏ i, referenceVertexJetWeight (jets i) (x i) := by
  let R := (referenceDualPosition T).toHomeomorph.toMeasurableEquiv
  let Q := MeasurableEquiv.piCongrRight (fun _ : Fin n => R)
  have hQ : MeasurePreserving Q := volume_preserving_pi (fun _ => hT)
  rw [← hQ.integral_comp', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (a * ∏ e, (G e).amplitude (fun i => referenceDualPosition T (x i))) *
      (∏ i, referenceVertexJetWeight ((jets i).map T) (referenceDualPosition T (x i))) = _
  simp only [hline, Finset.prod_mul_distrib, referenceVertexJetWeight_dualPosition]
  ring

open Classical in
/-- Every connected bare reference Wick graph with a plus bilinear
output has the outgoing plus phase and the flavor-reflection sign.
These identities hold for the signed lattice Taylor moments, with the
external frequency directions transformed in physical coordinates.
Here the endpoints have no momentum jets. The graph can have lines
from different shells, and the bound on the number of lines incident
to a vertex is independent of the order (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgComplexReferenceWickGraph_zeroJetMoments_adaptedPhases
    (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Option (Fin (n + 1))) (shell : E → ℕ) (w : E → Fin 2)
    (hz : ∀ e, ‖z (shell e)‖ < 1)
    (hcount : Fintype.card {e // w e ≠ 0} = Fintype.card {e // w e = 0} + 1)
    (a : ℂ) (jets : Fin (n + 1) → List Plane) :
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line (f : E → Fin 2) e := coefficientRgComplexReferenceWickGraphLine D' hdet z
      (tail e) (head e) (shell e) (referenceLatticeOrientedFlavor D (f e))
      JetMultiIndex.zero JetMultiIndex.zero (hz e)
    ReferenceSamplingGraphLine.RootedConnected (line w) →
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line w e).Incident i) ∧ S.card ≤ 4) →
    let M (f : E → Fin 2) (J : Fin (n + 1) → List Plane) :=
      ∑' x : Fin (n + 1) → Fin 2 → ℤ,
        let atSite : Option (Fin (n + 1)) → ℤ × ℤ :=
          fun i => i.elim 0 (fun j => (x j 0, x j 1))
        (a * ∏ e, jetShellMultiplierJets
          (fun v => jetShellInverseDensity 1 (criticalComplexShells D z true (shell e) v))
          JetMultiIndex.zero JetMultiIndex.zero (f e) (atSite (tail e) - atSite (head e))) *
        ∏ i, referenceVertexJetWeight (J i) (referenceLatticePoint (x i))
    let T := referenceAdaptedFrequencySymmetry D referenceSamplingQuarterTurn
    let S := referenceAdaptedFrequencySymmetry D referenceSamplingFlavorReflection
    M w (fun i => (jets i).map T) = Complex.I * M w jets ∧
    M (fun e => 1 - w e) (fun i => (jets i).map S) = -M w jets := by
  intro D' hdet line hc hd M T S
  let I (f : E → Fin 2) (J : Fin (n + 1) → List Plane) :=
    ∫ x : Fin (n + 1) → Plane, (a * ∏ e, (line f e).amplitude x) *
      ∏ i, referenceVertexJetWeight (J i) (x i)
  have hsample (f : E → Fin 2) (J : Fin (n + 1) → List Plane) : M f J = I f J := by
    let v e := referenceLatticeOrientedFlavor D (f e)
    refine (tsum_congr fun x => ?_).trans
      (coefficientRgComplexReferenceWickGraph_tsum_eq_continuum_of_connected D' hdet z tail head
        shell v (fun _ => JetMultiIndex.zero) (fun _ => JetMultiIndex.zero) hz a J
        (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet) hc hd)
    dsimp only
    congr 2
    apply Finset.prod_congr rfl
    intro e _
    rw [← coefficientRgComplexReferenceWickGraphLine_amplitude_lattice D' hdet z (tail e)
      (head e) (shell e) (v e) JetMultiIndex.zero JetMultiIndex.zero (hz e) x]
    exact (coefficientRgComplexReferenceWickGraphLine_oriented_amplitude_lattice D z
      (tail e) (head e) (shell e) (f e) JetMultiIndex.zero JetMultiIndex.zero (hz e) x).symm
  simp only [hsample]
  let r (e : E) := if w e = 0 then -Complex.I else Complex.I
  have hr : (∏ e, r e) = Complex.I := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => w e = 0) r]
    have hp : (∏ e : {e // w e = 0}, r e.val) =
        (-Complex.I) ^ Fintype.card {e // w e = 0} := by
      simp only [r, show ∀ e : {e // w e = 0}, w e.val = 0 from fun e => e.property,
        ite_true, Finset.prod_const, Finset.card_univ]
    have hm : (∏ e : {e // w e ≠ 0}, r e.val) =
        Complex.I ^ Fintype.card {e // w e ≠ 0} := by
      simp only [r, show ∀ e : {e // w e ≠ 0}, ¬ w e.val = 0 from fun e => e.property,
        ite_false, Finset.prod_const, Finset.card_univ]
    rw [hp, hm, hcount, pow_succ, ← mul_assoc, ← mul_pow,
      neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]
  have hcard := Fintype.card_subtype_compl (fun e => w e = 0)
  rw [hcount] at hcard
  have hodd : Odd (Fintype.card E) := ⟨Fintype.card {e // w e = 0}, by omega⟩
  have hpT : MeasurePreserving (referenceDualPosition T) :=
    (referenceAdapted_isometry_measurePreserving _ referenceSamplingQuarterTurn).2
  have hpS : MeasurePreserving (referenceDualPosition S) :=
    (referenceAdapted_isometry_measurePreserving _ referenceSamplingFlavorReflection).2
  constructor
  · simpa only [hr] using referenceWickMoment_transform T hpT (line w) (line w) a r jets
      (fun e x => (coefficientRgComplexReferenceWickGraphLine_zeroJets_adaptedPhases
        D z (tail e) (head e) (shell e) (w e) (hz e) x).1)
  · simpa only [Finset.prod_const, Finset.card_univ, hodd.neg_one_pow, neg_one_mul] using
      referenceWickMoment_transform S hpS (line w) (line (fun e => 1 - w e)) a
        (fun _ => -1) jets (fun e x => by
          simpa only [neg_one_mul] using (coefficientRgComplexReferenceWickGraphLine_zeroJets_adaptedPhases
            D z (tail e) (head e) (shell e) (w e) (hz e) x).2)

end TiltedIsing.Impl.RG
