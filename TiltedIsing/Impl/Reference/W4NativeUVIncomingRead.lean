-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import all TiltedIsing.Impl.Reference.NativeUVCalibratedSeed
import TiltedIsing.Impl.Reference.PlaneBirthCarry
import Mathlib.Tactic

/-! # Incoming reads of the actual full marked UV family -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On the W4 marked label set the fixed-period UV interaction rows and the
calibrated bare atom reconstruct the actual incoming insertion. -/
theorem nativeW4CalibratedUVIncoming_coord_hasSum_of_nativeInteraction
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hdiv : nativeDivisor D g 0 ≠ 0)
    (H : Alg (irDim (packet7InitialRadius D) L))
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
      g (packet7InitialRadius D) L w H)
    (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hFinite : ∀ l, IsFiniteMeasure (μ l).variation) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
    let labels := markedUVPositionLabels D w
    let rows : ∀ l : MarkedUVPositionIndex 1,
        VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ
      | .inl u => selectedMarkedUVPositionSeed D g w 1 (.inl u)
      | .inr l => z • μ l
    (∀ u, HasSum (fun l => (basis _).coord u
      (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l))) ((basis _).coord u H)) →
    ∀ u, HasSum (fun l => (basis _).coord u
      (nativeSuccessorPairedJetWord c L T a (labels.colors 1 l) (labels.directions 1 l) (rows l)))
      ((basis _).coord u (nativeCalibratedInsertion D g w L 0)) := by
  intro c T a z labels rows hCoordinates u
  let b := (basis (irDim c L)).coord u
  let q : ℂ := (((c/2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹
  let A := nativeSourceUnitAtomAmplitude D g 0
  let ζ := nativeDivisor D g 0
  let free := ζ⁻¹ • nativeSourceUnit D g w L 0
  have hq : ζ⁻¹ * A = q := by
    rw [nativeSourceUnitAtomAmplitude_divisor_cancel D g 0 hdiv]
    have hC : 0 < c / 2 := half_pos (packet7InitialRadius_pos D)
    have hS := (packet7C3Parameters D).sqrtDisc_pos
    push_cast
    dsimp only [q]
    push_cast
    field_simp
    simp only [c, mul_comm]
  have hFree : ((packet7C3Parameters D).Z : ℂ)⁻¹ •
      localQuadratic c L (fun k => if k = w then 1 else 0) (fun _ => (0, 0)) = free := by
    simp only [packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, free,
      nativeSourceUnit, c, ζ, smul_smul, inv_mul_cancel₀ hdiv]
  have hTarget : nativeCalibratedInsertion D g w L 0 = z • free + z • H := by
    unfold nativeCalibratedInsertion
    rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _
      (packet7InitialRadius_pos D) hL w hUV, hFree, smul_add]
  let F := fun l => b (nativeSuccessorPairedJetWord c L T a
    (labels.colors 1 l) (labels.directions 1 l) (rows l))
  have hLeft : HasSum (F ∘ Sum.inl) (b (z • free)) := by
    have hAtom : F (Sum.inl ()) = b (z • free) := by
      change b (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
        (fun _ => []) (selectedMarkedUVPositionSeed D g w 1 (.inl ()))) = _
      rw [selectedMarkedUVPositionSeed_contact]
      change b (nativeSuccessorPairedJetWord c L T a _ (fun _ => [])
        (VectorMeasure.dirac 0 (z * q))) = _
      rw [← hq, ← vectorMeasure_smul_dirac, ← vectorMeasure_smul_dirac]
      let μ₀ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ := VectorMeasure.dirac 0 A
      change b (nativeSuccessorPairedJetWord c L T a _ (fun _ => []) (z • (ζ⁻¹ • μ₀))) = _
      have : IsFiniteMeasure μ₀.variation := by
        constructor
        simp [μ₀, VectorMeasure.variation_dirac, Measure.smul_apply, enorm_lt_top]
      have : IsFiniteMeasure (ζ⁻¹ • μ₀).variation := by rw [VectorMeasure.variation_smul]; infer_instance
      rw [markedWord_smul even_two, markedWord_smul even_two]
      rw [nativeSourceUnitAtomWord_eq D g w hL 0]
    rw [← hAtom]
    exact hasSum_single () fun _ h => absurd (Subsingleton.elim _ _) h
  have hRight : HasSum (F ∘ Sum.inr) (b (z • H)) := by
    rw [map_smul, smul_eq_mul]
    refine ((hCoordinates u).mul_left z).congr_fun fun l => ?_
    have := hFinite l
    change b (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (z • μ l)) =
      z * b (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l))
    rw [markedWord_smul l.1.property.2, map_smul, smul_eq_mul]
  rw [hTarget, map_add]
  exact hLeft.sum hRight

end TiltedIsing.Impl.Reference.Packet7R1
