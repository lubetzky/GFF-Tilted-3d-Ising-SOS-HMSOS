-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedSubsetInversion
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedTrimInversion
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.PlaneShellDilationMoments
import Mathlib.Tactic

/-! # Occurrence phases after plane Taylor trimming and field division -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem trim_jetOrder_le {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (b : trim.Branch) :
    ordinaryJetOrder dirs ≤ ordinaryJetOrder (trim.directions b) := by
  cases trim with
  | keep => exact le_rfl
  | quadratic _ _ h => simp [h]
  | slope hf hm h =>
      have hout := (NativePositionTrim.slope hf hm h).irrelevant b
      omega
  | quartic _ _ h => simp [h]
  | marked _ _ h => simp [h]

private theorem inversionSign_product {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) :
    (∏ l, nativePositionInversionSign (β l) (dirs l)) =
      ((-1 : ℝ) ^ (ordinaryJetOrder dirs + ∑ l, if (β l).2 then 1 else 0) : ℝ) := by
  simp only [nativePositionInversionSign, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    ordinaryJetOrder, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- A weighted signed plane row keeps the occurrence inversion phase
of its outgoing labels, including after the complex field division. -/
theorem NativePositionTrim.measure_plane_normalized_inversion_of_weighted
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hf : 0 < f) (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hMass : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (hInv : U.map Neg.neg = (∏ l, nativePositionInversionSign (β l) (dirs l)) • U)
    (b : trim.Branch) (c : ℂ) :
    let V := c • trim.measure nativePositionTrimGeometryP U b
    V.map Neg.neg = (∏ l, nativePositionInversionSign (β l) (trim.directions b l)) • V := by
  intro V
  obtain ⟨hFinite, hLin, hQuad⟩ := planeTrimCoordinateMoments_of_scaledSteinerMass U hf κ R hκ hR hMass
  let : IsFiniteMeasure U.variation := hFinite
  let a : ℕ := ∑ l, if (β l).2 then 1 else 0
  let n := ordinaryJetOrder dirs
  let n' := ordinaryJetOrder (trim.directions b)
  rw [inversionSign_product, Complex.coe_smul] at hInv
  have hTrim := trim.measure_plane_inversion_of_phase U hLin hQuad b hInv
  have hExp : n + a + (n' - n) = n' + a := by
    have hle : n ≤ n' := trim_jetOrder_le trim b
    omega
  change _ = ((-1 : ℝ)^(n+a) * (-1 : ℝ)^(n'-n)) • _ at hTrim
  rw [← pow_add, hExp] at hTrim
  dsimp only [V]
  rw [VectorMeasure.map_smul, hTrim, inversionSign_product, Complex.coe_smul, smul_comm]

/-- The normalized Wick branch of a retained subset obeys the outgoing
occurrence phase under the incoming inversion and weighted row bounds. -/
theorem NativePositionRetainedSubset.trimmedCoefficient_inversion_of_weighted
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ)
    (orderFactor ζ : ℂ) (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (b : (K.trim (m := 0) dirs (by decide)).Branch) :
    let G := nativePositionShellGeometryPAtRatio D j z
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let μ := K.coefficient G root dirs (src := fun _ => 0) Fin.elim0 U inputScale orderFactor
    let V := K.trimmedCoefficient G nativePositionTrimGeometryP root dirs
      (src := fun _ => 0) Fin.elim0 (by decide) U inputScale orderFactor ζ b
    (∀ i, (U i).map Neg.neg =
      (∏ l, nativePositionInversionSign (β i l) (dirs i l)) • U i) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAtRatio D z j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2))
        ((referenceUV_coefficientProduct U).variation.prod volume)) →
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation) < ⊤ →
    V.map Neg.neg = (∏ l, nativePositionInversionSign (K.colors l)
      ((K.trim (m := 0) dirs (by decide)).directions b l)) • V := by
  intro G χ ψ μ V hInv hInt hMass
  exact (K.trim dirs (by decide)).measure_plane_normalized_inversion_of_weighted K.colors μ
    K.degree_pos κ R hκ hR hMass
    (K.coefficient_map_inversion_atRatio_of_input D z j hz root dirs U inputScale orderFactor
      hInv hInt) b (ζ⁻¹ ^ (K.degree / 2))

/-- The actual carried ordinary branch retains the outgoing occurrence
phase at any supplied field divisor. -/
theorem nativePositionShellCoefficients_carry_inversion_of_weighted
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (d ζ : ℂ) (U : NativePositionWords labels)
    (localRows : NativePositionWords contacts) (i : I 0)
    (b : (nativePositionCarryTrim labels i).Branch)
    (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hMass : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 i).variation) < ⊤)
    (hInv : (U 0 i).map Neg.neg =
      (∏ l, nativePositionInversionSign (labels.colors 0 i l) (labels.directions 0 i l)) • U 0 i) :
    let new := nativePositionShellWordLabels labels contacts
    let k : NativePositionShellLabel labels (C := C) 0 := .carry i b
    let V := nativePositionShellCoefficients labels contacts G nativePositionTrimGeometryP
      d ζ U localRows 0 k
    V.map Neg.neg = (∏ l, nativePositionInversionSign (new.colors 0 k l) (new.directions 0 k l)) • V := by
  intro new k V
  have hV : V = ζ⁻¹ ^ (labels.degree 0 i / 2) •
      (nativePositionCarryTrim labels i).measure nativePositionTrimGeometryP (U 0 i) b := by
    change ζ⁻¹ ^ (labels.degree 0 i / 2) •
      (nativePositionCarryTrim labels i).measure nativePositionTrimGeometryP
        ((1 : ℂ) ^ (labels.degree 0 i / 2) • U 0 i) b = _
    rw [one_pow, one_smul]
  rw [hV]
  exact (nativePositionCarryTrim labels i).measure_plane_normalized_inversion_of_weighted
    (labels.colors 0 i) (U 0 i) (labels.positive 0 i) κ R hκ hR hMass hInv b _

/-- Restoration at coincident positions preserves the occurrence
phase whenever the signed amplitude has that phase. -/
theorem nativePositionContactAtoms_inversion_of_amplitude
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (a : ∀ m, C m → ℂ) (m : Fin 2) (l : C m)
    (h : (∏ k, nativePositionInversionSign (labels.colors m l k) (labels.directions m l k)) *
      a m l = a m l) :
    (nativePositionContactAtoms labels a m l).map Neg.neg =
      (∏ k, nativePositionInversionSign (labels.colors m l k) (labels.directions m l k)) •
        nativePositionContactAtoms labels a m l := by
  classical
  change (VectorMeasure.dirac (0 : (Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) (a m l)).map
    Neg.neg = _ • VectorMeasure.dirac 0 (a m l)
  ext s hs
  rw [VectorMeasure.map_apply _ measurable_neg hs, smul_apply]
  by_cases h₀ : (0 : (Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (measurable_neg hs) (by simpa using h₀),
      VectorMeasure.dirac_apply_of_mem hs h₀, smul_eq_mul, h]
  · rw [VectorMeasure.dirac_apply_of_notMem (by simpa using h₀),
      VectorMeasure.dirac_apply_of_notMem h₀, smul_zero]

/-- A setwise sum over one prepared word fibre preserves the common
inversion phase of its Taylor branches and contact atoms. -/
theorem nativePositionInversion_of_setwise_hasSum
    {I X : Type*} [MeasurableSpace X] [Neg X] (hNeg : Measurable (Neg.neg : X → X))
    (V : VectorMeasure X ℂ) (row : I → VectorMeasure X ℂ) (c : ℂ)
    (hSum : ∀ s, MeasurableSet s → HasSum (fun i => row i s) (V s))
    (hRow : ∀ i, (row i).map Neg.neg = c • row i) :
    V.map Neg.neg = c • V := by
  ext s hs
  rw [VectorMeasure.map_apply _ hNeg hs, smul_apply, smul_eq_mul]
  apply (hSum _ (hNeg hs)).unique
  refine ((hSum s hs).mul_left c).congr_fun ?_
  intro i
  have hi := congrArg (fun ν : VectorMeasure X ℂ => ν s) (hRow i)
  simpa only [VectorMeasure.map_apply _ hNeg hs, smul_apply, smul_eq_mul] using hi

end TiltedIsing.Impl.Reference.Packet7R1
