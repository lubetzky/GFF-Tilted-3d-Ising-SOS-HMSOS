-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusContactReadout
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Receiving-mask readout of the common torus trim, in every Taylor case

For each case of `NativePositionTrim` the torus Taylor branches of a raw
positive row read out on a translation-neutral receiving coordinate to the
raw row minus one explicit finite contact amplitude. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The finite local amplitude removed by the torus trim of one raw row,
read on a fixed coordinate. The irrelevant case removes nothing. The
quadratic and slope cases remove the signed torus constant and slope
moments; the quartic and marked cases remove the image-signed zeroth
moment at the pin of their Taylor rows. -/
@[expose] noncomputable def NativePositionTrim.contactReadT {f m : ℕ}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (β : Fin f → Bool × Bool) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℂ :=
  match trim with
  | .keep _ => 0
  | .quadratic hf hm _ => by
      subst f m
      exact (T : ℂ)^2 * ∫ᵛ x,
        (nativeOrdinaryLabelledRetainedRead c L T a read β ![[], []] ![0,0] +
          nativeOrdinaryLabelledRetainedRead c L T a read β
            ![[], [nativeSquareQuadraticDisplacement T x]] ![0,0])
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) U]
  | .slope hf hm _ => by
      subst f m
      exact (T : ℂ)^2 * ∫ᵛ _, nativeOrdinaryLabelledRetainedRead c L T a read β
          (fun i => ((![dirs 0, dirs 1] : Fin 2 → List (Fin 2)) i).map ![(1,0),(0,1)]) ![0,0]
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) U]
  | .quartic hf _ _ =>
      (T : ℂ)^2 * (nativeCenteredRetainedRead c L T a read f β 0 *
        nativePositionTrimFirstContact (nativePositionTrimGeometryT T r hr)
          (.inl (Fin.cast hf.symm 0)) U)
  | .marked _ hm _ =>
      (T : ℂ)^2 * (nativeCenteredRetainedRead c L T a read f β 0 *
        nativePositionTrimFirstContact (nativePositionTrimGeometryT T r hr)
          (.inr (Fin.cast hm.symm 0)) U)

private theorem dirs_eq_nil_of_order_zero {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (h : ordinaryJetOrder dirs = 0) : dirs = fun _ => [] := by
  funext i
  exact List.eq_nil_of_length_eq_zero
    ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _))

/-- The torus Taylor branches of the common trim restore the receiving-mask
coordinate of the raw row up to the finite contact `contactReadT`, in every
Taylor case. -/
theorem NativePositionTrim.maskedCoord_T {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (c L T r κ : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (j : ℕ) (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hRows : ∀ b, IsFiniteMeasure
      (trim.measure (nativePositionTrimGeometryT T r hr) U b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    (∀ Z, read (Q Z) = read Z) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure (nativePositionTrimGeometryT T r hr) U b)))) =
      read (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) -
        trim.contactReadT c L T r hr a β read U := by
  intro Q read hMask
  cases trim with
  | keep h =>
    simp only [hMask]
    change (∑ _b : Unit, read (nativeSuccessorPairedJetWord c L T a β dirs U)) = _ - 0
    simp
  | quadratic hf hm h =>
    cases hf
    cases hm
    obtain rfl := dirs_eq_nil_of_order_zero h
    have : ∀ k, IsFiniteMeasure (nativeSquareQuadraticTrimRow T U k).variation := hRows
    have H := nativeSquareQuadraticTrimRow_coord T κ 1 r hr hκ c L β U a u hNeutral
    simp only [hMask]
    exact H
  | slope hf hm h =>
    cases hf
    cases hm
    obtain ⟨d, e, rfl⟩ : ∃ d e, dirs = ![d, e] :=
      ⟨dirs 0, dirs 1, by funext i; fin_cases i <;> rfl⟩
    have : ∀ k, IsFiniteMeasure (nativeSquareQuadraticSlopeTrimRow T U k).variation := hRows
    have H := nativeSquareQuadraticSlopeTrimRow_coord T κ 1 r hr hκ c L β d e U a u hNeutral
    simp only [hMask]
    exact H
  | quartic hf hm h =>
    obtain rfl := dirs_eq_nil_of_order_zero h
    exact nativePositionTorusFirstTrim_maskedCoord_of_weighted c L T r κ hr hκ j a β u hNeutral
      (.inl (Fin.cast hf.symm 0)) U hU hMask
  | marked hf hm h =>
    obtain rfl := dirs_eq_nil_of_order_zero h
    exact nativePositionTorusFirstTrim_maskedCoord_of_weighted c L T r κ hr hκ j a β u hNeutral
      (.inr (Fin.cast hm.symm 0)) U hU hMask

private theorem pair_complex_smul {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (hF : μ.Integrable F) (z : ℂ) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; z • μ]) =
      z * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A := B ∘L B z
  have hscaled : (z • μ).Integrable F := by
    change Integrable F (z • μ).variation
    rw [VectorMeasure.variation_smul]
    exact hF.smul_measure (by simp)
  have htrans : (z • μ).transpose B = μ.transpose A := by
    ext S hS x
    simp only [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply,
      VectorMeasure.smul_apply, A, B, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  calc
    _ = ∫ᵛ x, F x ∂[A; μ] := by
      rw [VectorMeasure.integral_eq_setToFun_transpose hscaled,
        VectorMeasure.integral_eq_setToFun_transpose hF]
      have hCongr (ν ν' : VectorMeasure X (ℂ →L[ℝ] ℂ)) (h : ν = ν')
          (hν : DominatedFinMeasAdditive ν.variation ν 1)
          (hν' : DominatedFinMeasAdditive ν'.variation ν' 1) :
          setToFun ν.variation ν hν F = setToFun ν'.variation ν' hν' F := by
        subst ν'
        rfl
      exact hCongr _ _ htrans _ _
    _ = ∫ᵛ x, (z * F x) ∂[B; μ] := (VectorMeasure.integral_continuousLinearMap_comp hF).symm
    _ = _ := referenceUV_pair_const_mul μ F hF z

/-- On a translation-neutral coordinate the restored exterior word of a
finite row is linear under complex scalars. -/
theorem nativeSuccessorPairedJetWord_coord_smul {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation] (z : ℂ) :
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs (z • V)) =
      z * (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs V) := by
  have hs := fun y v => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
    hNeutral f β (fun i => (dirs i).map ![(1,0),(0,1)]) y v
  have : IsFiniteMeasure (z • V).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  rw [coord_nativeSuccessorPairedJetWord, coord_nativeSuccessorPairedJetWord,
    nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs (z • V) hs,
    nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs V hs]
  obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
  have hF : Measurable (fun y : (Fin f ⊕ Fin m) → ℝ × ℝ =>
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
        (fun i => (dirs i).map ![(1,0),(0,1)]) (y ∘ Sum.inl)) :=
    hm.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m))
  have hI : V.Integrable (fun y => nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      β (fun i => (dirs i).map ![(1,0),(0,1)]) (y ∘ Sum.inl)) :=
    Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => hB _)
  rw [pair_complex_smul V _ hI z]
  ring

/-- The torus Taylor branches of a normalized Wick label restore the
outgoing field division times the receiving-mask coordinate of the
assembled subset row, minus the finite contact of that row. -/
theorem NativePositionRetainedSubset.trimmedCoefficient_maskedCoord_T
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (geometry : NativePositionShellGeometry)
    (c L T ε κ : ℝ) [Fact (0 < T)] [Fact (0 < ε*T)] [Fact (0 < (ε/2)*T)]
    (hε : 0 < ε) (hκ : 0 < κ) (j : ℕ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (hm : m ≤ 1)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ)
    [IsFiniteMeasure (K.coefficient geometry root dirs keepSource U inputScale orderFactor).variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x)
      ∂(K.coefficient geometry root dirs keepSource U inputScale orderFactor).variation) < ⊤)
    (hRows : ∀ b, IsFiniteMeasure ((K.trim dirs hm).measure (nativePositionTrimGeometryT T ε hε)
      (K.coefficient geometry root dirs keepSource U inputScale orderFactor) b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let C := K.coefficient geometry root dirs keepSource U inputScale orderFactor
    (∀ Z, read (Q Z) = read Z) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a K.colors ((K.trim dirs hm).directions b)
        (K.trimmedCoefficient geometry (nativePositionTrimGeometryT T ε hε) root dirs keepSource hm
          U inputScale orderFactor ζ b)))) =
      ζ⁻¹ ^ (K.degree / 2) *
        (read (Q (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) C)) -
          (K.trim dirs hm).contactReadT c L T ε hε a K.colors read C) := by
  intro Q read C hMask
  have H : (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a K.colors
        ((K.trim dirs hm).directions b)
        ((K.trim dirs hm).measure (nativePositionTrimGeometryT T ε hε) C b)))) =
      read (Q (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) C)) -
        (K.trim dirs hm).contactReadT c L T ε hε a K.colors read C :=
    NativePositionTrim.maskedCoord_T (K.trim dirs hm) c L T ε κ hε hκ j a K.colors u
      hNeutral C hU hRows hMask
  simp only [hMask] at H ⊢
  have hScale (b : (K.trim dirs hm).Branch) :
      read (nativeSuccessorPairedJetWord c L T a K.colors ((K.trim dirs hm).directions b)
        (K.trimmedCoefficient geometry (nativePositionTrimGeometryT T ε hε) root dirs keepSource hm
          U inputScale orderFactor ζ b)) =
      ζ⁻¹ ^ (K.degree / 2) * read (nativeSuccessorPairedJetWord c L T a K.colors
        ((K.trim dirs hm).directions b)
        ((K.trim dirs hm).measure (nativePositionTrimGeometryT T ε hε) C b)) := by
    have := hRows b
    exact nativeSuccessorPairedJetWord_coord_smul c L T a K.colors ((K.trim dirs hm).directions b) u
      hNeutral ((K.trim dirs hm).measure (nativePositionTrimGeometryT T ε hε) C b)
      (ζ⁻¹ ^ (K.degree / 2))
  rw [Finset.sum_congr rfl fun b _ => hScale b, ← Finset.mul_sum, H]

/-- The scaled torus trim used by the carry labels: an incoming field
conversion `t` before the trim and an outgoing field division `s` after it. -/
theorem NativePositionTrim.scaledMaskedCoord_T {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (c L T ε κ : ℝ)
    [Fact (0 < T)] [Fact (0 < ε*T)] [Fact (0 < (ε/2)*T)]
    (hε : 0 < ε) (hκ : 0 < κ) (j : ℕ) (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x) ∂U.variation) < ⊤)
    (s t : ℂ)
    (hRows : ∀ b, IsFiniteMeasure
      (trim.measure (nativePositionTrimGeometryT T ε hε) (t • U) b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    (∀ Z, read (Q Z) = read Z) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (s • trim.measure (nativePositionTrimGeometryT T ε hε) (t • U) b)))) =
      s * (t * read (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) -
        trim.contactReadT c L T ε hε a β read (t • U)) := by
  intro Q read hMask
  have : IsFiniteMeasure (t • U).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have htU : (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x) ∂(t • U).variation) < ⊤ := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hU
  have H : (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure (nativePositionTrimGeometryT T ε hε) (t • U) b)))) =
      read (Q (nativeSuccessorPairedJetWord c L T a β dirs (t • U))) -
        trim.contactReadT c L T ε hε a β read (t • U) :=
    trim.maskedCoord_T c L T ε κ hε hκ j a β u hNeutral (t • U) htU hRows hMask
  simp only [hMask] at H ⊢
  have hScale (b : trim.Branch) :
      read (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (s • trim.measure (nativePositionTrimGeometryT T ε hε) (t • U) b)) =
      s * read (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure (nativePositionTrimGeometryT T ε hε) (t • U) b)) := by
    have := hRows b
    exact nativeSuccessorPairedJetWord_coord_smul c L T a β (trim.directions b) u hNeutral _ s
  have hIn : read (nativeSuccessorPairedJetWord c L T a β dirs (t • U)) =
      t * read (nativeSuccessorPairedJetWord c L T a β dirs U) :=
    nativeSuccessorPairedJetWord_coord_smul c L T a β dirs u hNeutral U t
  rw [Finset.sum_congr rfl fun b _ => hScale b, ← Finset.mul_sum, H, hIn]

/-- The carry branches of one incoming row in the common shell rows read
out to the outgoing field division times the incoming field conversion
times the incoming coordinate, minus the finite contact of the converted row. -/
theorem nativePositionShellCoefficients_carry_maskedCoord_T
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (geometry : NativePositionShellGeometry)
    (c L T ε κ : ℝ) [Fact (0 < T)] [Fact (0 < ε*T)] [Fact (0 < (ε/2)*T)]
    (hε : 0 < ε) (hκ : 0 < κ) (j : ℕ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (markedInputDivisor ordinaryOutputDivisor : ℂ)
    (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
    (m : Fin 2) (i : I m) [IsFiniteMeasure (U m i).variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x) ∂(U m i).variation) < ⊤)
    (hRows : ∀ b, IsFiniteMeasure ((nativePositionCarryTrim labels i).measure
      (nativePositionTrimGeometryT T ε hε)
      ((if m = 0 then (1 : ℂ) else markedInputDivisor⁻¹) ^ (labels.degree m i / 2) • U m i)
        b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let dm : ℂ := if m = 0 then 1 else markedInputDivisor⁻¹
    let ζm : ℂ := if m = 0 then ordinaryOutputDivisor else 1
    (∀ Z, read (Q Z) = read Z) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a (labels.colors m i)
        ((nativePositionCarryTrim labels i).directions b)
        (nativePositionShellCoefficients labels contacts geometry
          (nativePositionTrimGeometryT T ε hε) markedInputDivisor ordinaryOutputDivisor
          U localRows m (.carry i b))))) =
      ζm⁻¹ ^ (labels.degree m i / 2) *
        (dm ^ (labels.degree m i / 2) *
            read (Q (nativeSuccessorPairedJetWord c L T a (labels.colors m i)
              (labels.directions m i) (U m i))) -
          (nativePositionCarryTrim labels i).contactReadT c L T ε hε a (labels.colors m i) read
            (dm ^ (labels.degree m i / 2) • U m i)) := by
  intro Q read dm ζm hMask
  exact (nativePositionCarryTrim labels i).scaledMaskedCoord_T c L T ε κ hε hκ j a
    (labels.colors m i) u hNeutral (U m i) hU _ _ hRows hMask

/-- The trimmed branches of one contracted Wick label in the common shell
rows read out to the outgoing field division times the receiving-mask
coordinate of the assembled subset row, minus its finite contact. The
subset row carries the ordinary reciprocal vertex count and the incoming
marked conversions. -/
theorem nativePositionShellCoefficients_wick_maskedCoord_T
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (geometry : NativePositionShellGeometry)
    (c L T ε κ : ℝ) [Fact (0 < T)] [Fact (0 < ε*T)] [Fact (0 < (ε/2)*T)]
    (hε : 0 < ε) (hκ : 0 < κ) (j : ℕ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (markedInputDivisor ordinaryOutputDivisor : ℂ)
    (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
    (m : Fin 2) (r : ℕ) (p : NativePositionShellTuple I m r)
    (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i))) (contracted : 0 < K.pairs) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let ζm : ℂ := if m = 0 then ordinaryOutputDivisor else 1
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    let scale (k : Fin (r+1)) : ℂ :=
      if nativePositionTupleSector m k = 0 then 1 else markedInputDivisor⁻¹
    let W := K.coefficient geometry 0 (fun i => labels.directions _ (p i))
      nativePositionTupleSource (fun i => U _ (p i)) scale factor
    let trim := K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)
    ∀ [IsFiniteMeasure W.variation],
    (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x) ∂W.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure (nativePositionTrimGeometryT T ε hε) W b).variation) →
    (∀ Z, read (Q Z) = read Z) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a K.colors (trim.directions b)
        (nativePositionShellCoefficients labels contacts geometry
          (nativePositionTrimGeometryT T ε hε) markedInputDivisor ordinaryOutputDivisor
          U localRows m (.wick r p K contracted b))))) =
      ζm⁻¹ ^ (K.degree / 2) *
        (read (Q (nativeSuccessorPairedJetWord c L T a K.colors
            (K.directions (fun i => labels.directions _ (p i))) W)) -
          trim.contactReadT c L T ε hε a K.colors read W) := by
  intro Q read ζm factor scale W trim _ hU hRows hMask
  exact K.trimmedCoefficient_maskedCoord_T geometry c L T ε κ hε hκ j a u hNeutral 0
    (fun i => labels.directions _ (p i)) nativePositionTupleSource (nativePositionSourceDegree_le m)
    (fun i => U _ (p i)) scale factor ζm hU hRows hMask

end TiltedIsing.Impl.Reference.Packet7R1
