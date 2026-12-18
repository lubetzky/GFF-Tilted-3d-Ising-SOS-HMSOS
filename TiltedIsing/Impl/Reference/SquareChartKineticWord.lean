-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartKineticReadout
public import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticLimit
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import Mathlib.Tactic

/-! # Kinetic mesh of the restored square-chart successor word -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

private theorem kineticProbe_pair_neutral (c L T : ℝ) (i : Fin (irDim c L)) (z : ℝ × ℝ) :
    (∏ l ∈ ({phiIdx i true, phiIdx i false} : Finset (Fin (4 * irDim c L))),
      nativeCenteredRetainedTranslation c L T z l) = 1 := by
  classical
  have hne : phiIdx i true ≠ phiIdx i false := by
    simp [phiIdx_inj]
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
  simp only [nativeCenteredRetainedTranslation_phiIdx, Bool.false_eq_true, ite_false, ite_true]
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 1
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- A same-chirality source probe on a paired quadratic word integrates the
pinned read with exactly one restored Haar area, including for marked rows. -/
theorem nativeSquareSourceProbe_pairedWord_eq_pinned
    {m : ℕ}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (μ : VectorMeasure ((Fin 2 ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let word := nativeSuccessorPairedJetWord c L T a β dirs μ
    let probe := nativeSourceProbe c L n w w
    let G (x : ((Fin 2 ⊕ Fin m) → ℝ × ℝ)) := nativeOrdinaryLabelledRetainedRead c L T a probe β
      (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
    μ.Integrable G ∧ probe word =
      (T : ℂ)^2 * (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  classical
  intro word probe G
  let B := ContinuousLinearMap.mul ℝ ℂ
  let i := irEquiv c L (⟨n, hn⟩, w)
  let u := ({phiIdx i true, phiIdx i false} : Finset (Fin (4 * irDim c L)))
  let k : ℂ := (L : ℂ)^2 * (if phiIdx i true < phiIdx i false then 1 else -1)
  let read := (basis (irDim c L)).coord u
  let labels := fun i => (dirs i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let test := nativeOrdinaryLabelledRetainedRead c L T a read β labels
  let F (x : ((Fin 2 ⊕ Fin m) → ℝ × ℝ)) := test (x ∘ Sum.inl)
  have hProbe : probe = k • read := by
    change nativeSourceProbe c L n w w = _
    rw [nativeSourceProbe, dite_eq_left hn]
  obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c L T a read β labels
  have hx : Measurable (fun x : ((Fin 2 ⊕ Fin m) → ℝ × ℝ) => x ∘ (Sum.inl : Fin 2 → Fin 2 ⊕ Fin m)) :=
    Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l)
  have hF : μ.Integrable F :=
    Integrable.of_bound (hm.comp hx).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK (x ∘ Sum.inl))
  have hG : G = fun x => k * F x := by
    funext x
    simp only [G, F, test, labels, hProbe, nativeOrdinaryLabelledRetainedRead,
      LinearMap.smul_apply, smul_eq_mul]
  refine ⟨hG.symm ▸ hF.const_mul k, ?_⟩
  have hShift (x : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) : test (fun l => x l + z) = test x :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
      (kineticProbe_pair_neutral c L T i) 2 β labels x z
  have hCoord : read word = (T : ℂ)^2 * ∫ᵛ x, F x ∂[B; μ] := by
    change (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs μ) = _
    rw [coord_nativeSuccessorPairedJetWord]
    exact nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs μ hShift
  rw [hProbe, LinearMap.smul_apply, smul_eq_mul, hCoord, hG, referenceUV_pair_const_mul μ F hF k]
  ring

/-- The signed four-mode kinetic test of the restored labelled word has
one Haar area factor. The outgoing mask retains each of the four probes. -/
theorem nativeSquareKineticPairedJetWord_eq_pinned
    (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, (1 : ℤˣ)) ∈ lowShellModes c L j)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a β dirs μ)) = (T : ℂ)^2 *
      ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) β
        (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let word := nativeSuccessorPairedJetWord c L T a β dirs μ
  rw [nativeKineticTestTwo_lowModeProjection c L j hMode]
  change nativeKineticTestTwo c L word = _
  let G (n : ℤ × ℤ) (x : Quad) := nativeOrdinaryLabelledRetainedRead c L T a
    (nativeSourceProbe c L n 1 1) β (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
  have hModes (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      μ.Integrable (G n) ∧ nativeSourceProbe c L n 1 1 word =
        (T : ℂ)^2 * (∫ᵛ x, G n x ∂[B; μ]) :=
    nativeSquareSourceProbe_pairedWord_eq_pinned c L T a n (hMode n hn).1 1 β dirs μ
  have hP₀ := hModes (0,0) (by simp)
  have hP₁ := hModes (0,-1) (by simp)
  have hP₂ := hModes (-1,0) (by simp)
  have hP₃ := hModes (-1,-1) (by simp)
  simp only [nativeOrdinaryLabelledRetainedRead, nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, hP₀.2, hP₁.2, hP₂.2, hP₃.2]
  change _ = (T : ℂ)^2 * ∫ᵛ x, ((L : ℂ) / (4 * Real.pi)) *
    (G (0,0) x - G (0,-1) x + G (-1,0) x - G (-1,-1) x) ∂[B; μ]
  have h01 := hP₀.1.sub hP₁.1
  have h012 := h01.add hP₂.1
  have hFactor := referenceUV_pair_const_mul μ _ (h012.sub hP₃.1)
    ((L : ℂ) / (4 * Real.pi))
  simp only [Pi.sub_apply, Pi.add_apply] at hFactor
  have hSub := VectorMeasure.integral_sub (B := B) h012 hP₃.1
  have hAdd := VectorMeasure.integral_add (B := B) h01 hP₂.1
  have hDiff := VectorMeasure.integral_sub (B := B) hP₀.1 hP₁.1
  simp only [Pi.sub_apply, Pi.add_apply] at hSub hAdd hDiff
  rw [hFactor, hSub, hAdd, hDiff]
  ring

/-- The four-mode test can be paired with the signed wrapped row. This
uses the same image sign as the Taylor subtraction at the first leg. -/
theorem nativeSquareKineticPairedJetWord_eq_wrapped
    (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, (1 : ℤˣ)) ∈ lowShellModes c L j)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a β dirs μ)) = (T : ℂ)^2 *
      ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) β
        (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) μ] := by
  classical
  rw [nativeSquareKineticPairedJetWord_eq_pinned c L T j a hMode]
  let labels (i : Fin 2) := (dirs i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let test := nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) β labels
  let G (x : Quad) := test (x ∘ Sum.inl)
  have hShiftMode (n : ℤ × ℤ) (hn : n ∈ irModes c L) (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :
      nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n 1 1) β labels
        (fun i => y i + z) =
        nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n 1 1) β labels y := by
    let i := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    let u := ({phiIdx i true, phiIdx i false} : Finset (Fin (4 * irDim c L)))
    have h := nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
      (kineticProbe_pair_neutral c L T i) 2 β labels y z
    unfold nativeSourceProbe
    rw [dite_eq_left hn]
    simpa only [nativeOrdinaryLabelledRetainedRead, LinearMap.smul_apply] using
      congrArg (fun q : ℂ => ((L : ℂ)^2 * (if phiIdx i true < phiIdx i false then 1 else -1)) • q) h
  have hShift (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) : test (fun i => y i + z) = test y := by
    have h₀ := hShiftMode (0,0) (hMode _ (by simp)).1 y z
    have h₁ := hShiftMode (0,-1) (hMode _ (by simp)).1 y z
    have h₂ := hShiftMode (-1,0) (hMode _ (by simp)).1 y z
    have h₃ := hShiftMode (-1,-1) (hMode _ (by simp)).1 y z
    unfold nativeOrdinaryLabelledRetainedRead at h₀ h₁ h₂ h₃
    simp only [test, nativeOrdinaryLabelledRetainedRead, nativeKineticTestTwo,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, h₀, h₁, h₂, h₃]
  obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c L T a (nativeKineticTestTwo c L) β labels
  have hG : Measurable G := hm.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin 2 ⊕ Fin 0))
  change (T : ℂ)^2 * (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    (T : ℂ)^2 * ∫ᵛ x, G x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) μ]
  rw [referenceUV_wrappedCoefficientReanchor_complexPair T (.inl 0) μ G hG K
    (fun x => hK (x ∘ Sum.inl))]
  congr 1
  apply congrArg (fun H : Quad → ℂ => ∫ᵛ x, H x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
  funext x
  have hh := nativeOrdinaryLabelledRetainedRead_eq_wrap_of_translate c L T a (nativeKineticTestTwo c L)
    β labels hShift x (.inl 0)
  change G x = referenceUV_liftSign (referenceUV_wrapImages T (.inl 0) x) *
    G (referenceUV_wrapReanchor T (.inl 0) x) at hh
  rw [hh]
  rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T (.inl 0) x) with hs | hs
  · have hx : x ∈ referenceUV_positiveWrap T (.inl 0) := hs
    simp [Set.piecewise_eq_of_mem _ _ _ hx, Function.comp_apply, hs]
  · have hx : x ∉ referenceUV_positiveWrap T (.inl 0) := by
      change ¬ referenceUV_liftSign (referenceUV_wrapImages T (.inl 0) x) = 1
      rw [hs]
      norm_num
    simp [Set.piecewise_eq_of_notMem _ _ _ hx, Function.comp_apply, hs]

/-- When the kinetic mesh modes are retained by the outgoing mask,
the native four-mode test on the restored bare quadratic row is exactly
its pinned square-chart mesh, in undivided field units. -/
theorem nativeSquareKineticPairedWord_eq_mesh
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, (1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := ((Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ)
    let good := (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
      (β 0 = (true,false) ∧ β 1 = (true,true))
    nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a β (fun _ => []) μ)) =
      if good then (packet7C3Parameters D).sqrtDisc *
        twoPointFourierMeshTwo T (μ.map fun x => x (.inl 1) - x (.inl 0)) else 0 := by
  intro c t T a good
  rw [nativeSquareKineticPairedJetWord_eq_pinned c L T j a hMode]
  simp only [List.map_nil, nativeOrdinaryLabelledRetainedRead,
    nativeOrdinaryOccurrenceJet_nil]
  exact nativeSquareKineticPinnedRead_eq_mesh D hL (fun n hn => (hMode n hn).1) β μ

/-- Sum the difference between the actual masked kinetic tests and the
signed wrapped slopes over any bare quadratic family of finite pretrim
mass. All coefficients use the same native kinetic normalization. -/
theorem nativeSquareKineticPairedFamily_error_le_pretrim
    {I : Type*} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, (1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    (β : I → Fin 2 → Bool × Bool) (μ : I → VectorMeasure Quad ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let pre := nativeJetFamilyMass (fun _ : I => 2) T κ ρ (r/2) r (fun _ _ => []) μ
    let ν i := ((referenceUV_wrappedCoefficientReanchor T (.inl 0)) (μ i)).map
      (fun x => x (.inl 1) - x (.inl 0))
    let slope i := if (β i 0 = (true,true) ∧ β i 1 = (true,false)) ∨
        (β i 0 = (true,false) ∧ β i 1 = (true,true)) then
      (Q.sqrtDisc : ℂ) * twoPointFourierFirstMomentTwo (ν i)
      else 0
    let err i := nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a (β i) (fun _ => []) (μ i))) - slope i
    pre < ⊤ →
      Summable (fun i => ‖err i‖) ∧
      ‖∑' i, err i‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc * (3 * Real.pi / (T * r * ρ^2))) * pre := by
  classical
  intro c T Q a pre ν slope err hpre
  let C := ENNReal.ofReal (Q.sqrtDisc * (3 * Real.pi / (T * r * ρ^2)))
  have hRow (i : I) :
      ‖err i‖ₑ ≤ C * ordinaryJetMass T κ ρ (r/2) r (fun _ => []) (μ i) := by
    unfold err slope
    rw [nativeSquareKineticPairedWord_eq_mesh D hL j hMode]
    split_ifs
    · rw [← mul_sub, enorm_mul]
      have hDisc : ‖(Q.sqrtDisc : ℂ)‖ₑ = ENNReal.ofReal Q.sqrtDisc := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg Q.sqrtDisc_pos.le]
      dsimp only [C]
      rw [hDisc, ENNReal.ofReal_mul Q.sqrtDisc_pos.le, mul_assoc]
      exact mul_le_mul' le_rfl (nativeSquareKineticMesh_error_le_pretrim T κ ρ r hr hκ hρ (μ i))
    · simp
  have hSum : (∑' i, ‖err i‖ₑ) ≤ C * pre := by
    unfold pre nativeJetFamilyMass
    simp only [nativeJetMass_zeroSources]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hRow
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
      (hSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpre)).ne,
    enorm_tsum_le_tsum_enorm.trans hSum⟩

end TiltedIsing.Impl.Reference.Packet7R1
