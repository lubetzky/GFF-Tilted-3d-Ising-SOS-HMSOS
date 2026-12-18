-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartQuadraticTrim
public import TiltedIsing.Impl.Reference.LabelledQuadraticBranchDifference
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import Mathlib.Tactic

/-! # Signed square-chart trim of once-differentiated quadratic rows -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- Retain the incoming derivatives and differentiate the moving field once more. -/
@[expose] def nativeSquareQuadraticSlopeDirs (d e : List (Fin 2)) (k : Fin 2) :
    Fin 2 → List (Fin 2) := ![d, k::e]

/-- A position-space branch of the first-order remainder of a once-differentiated quadratic. -/
@[expose] noncomputable def nativeSquareQuadraticSlopeTrimRow (T : ℝ) [Fact (0 < T)]
    (U : VectorMeasure Quad ℂ) (k : Fin 2) : VectorMeasure Quad ℂ :=
  nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor T (.inl 0))
    (nativeSquareQuadraticDisplacement T) 0 (fun v => nativePositionQuadraticComponent v k) U

/-- The post-trim mass of the position-space branches is bounded by the pretrim mass. -/
theorem nativeSquareQuadraticSlopeTrimRow_mass (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool) (d e : List (Fin 2))
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] :
    nativeJetFamilyMass (fun _ : Fin 2 => 2) T κ ρ (r/2) (r/2)
      (nativeSquareQuadraticSlopeDirs d e) (m := 0) (nativeSquareQuadraticSlopeTrimRow T W) ≤
      ENNReal.ofReal (2 / (κ/2)^2) * ordinaryJetMass T κ ρ (r/2) r ![d,e] W := by
  have hDisp : nativeSquareQuadraticDisplacement T =
      (fun x : Quad => referenceUV_wrapReanchor T (.inl 0) x (.inl 1)) := rfl
  simpa only [nativeJetFamilyMass, nativeJetMass_zeroSources, tsum_fintype,
    nativeSquareQuadraticSlopeDirs, nativeSquareQuadraticSlopeTrimRow, nativePositionQuadraticTaylorRow,
    hDisp, nativePositionQuadraticComponent] using
    (nativeOrdinaryPinnedPair_firstOrderPretrim c L T κ ρ r hr hκ 0 β d e W).1

/-- The same branches price the signed difference before variation. -/
theorem nativeSquareQuadraticSlopeTrimRow_difference_mass (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    [Fact (0 < (r/2)*T)] (hr : 0 < r) (hκ : 0 < κ) (d e : List (Fin 2))
    (U V : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeJetFamilyMass (fun _ : Fin 2 => 2) T κ ρ (r/2) (r/2) (nativeSquareQuadraticSlopeDirs d e)
      (m := 0) (fun k => nativeSquareQuadraticSlopeTrimRow T U k - nativeSquareQuadraticSlopeTrimRow T V k) ≤
      ENNReal.ofReal (2 / (κ/2)^2) * ordinaryJetMass T κ ρ (r/2) r ![d,e] (U-V) := by
  let pre := ordinaryJetMass T κ ρ (r/2) r ![d,e]
  let v : Quad → ℝ × ℝ := nativeSquareQuadraticDisplacement T
  have hv : Measurable v := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
    (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hBranch (k : Fin 2) :
      ordinaryJetMass T κ ρ (r/2) (r/2) (nativeSquareQuadraticSlopeDirs d e k)
        (nativeSquareQuadraticSlopeTrimRow T U k - nativeSquareQuadraticSlopeTrimRow T V k) ≤ ENNReal.ofReal (1 / (κ/2)^2) * pre (U-V) := by
    have hm : Measurable (fun x => nativePositionQuadraticComponent (v x) k) := by
      fin_cases k
      · exact hv.fst
      · exact hv.snd
    have H := nativeQuadraticWrappedBranch_difference_mass_le T κ ρ r hr hκ U V 0 1
      (fun x => nativePositionQuadraticComponent (v x) k) hm ![d,e] (nativeSquareQuadraticSlopeDirs d e k)
      (by simp [nativeSquareQuadraticSlopeDirs, ordinaryJetOrder, Fin.sum_univ_two, Nat.add_assoc])
    have hConst : (1/2 : ℝ)^1 * (((2*1 : ℕ).factorial : ℝ) / (κ/2)^(2*1 : ℕ)) =
        1 / (κ/2)^2 := by
      norm_num [Nat.factorial_succ]
      ring
    dsimp only at H
    rw [hConst] at H
    apply H
    intro x
    change ‖nativePositionQuadraticComponent (v x) k‖ ≤ ‖v x‖^1
    rw [pow_one]
    fin_cases k
    · exact norm_fst_le _
    · exact norm_snd_le _
  unfold nativeJetFamilyMass
  simp only [nativeJetMass_zeroSources, tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => hBranch k).trans_eq ?_
  rw [Fin.sum_univ_two, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- Each position-space branch is a finite signed measure under the pretrim bound. -/
theorem nativeSquareQuadraticSlopeTrimRow_finite (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool) (d e : List (Fin 2))
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation]
    (hW : ordinaryJetMass T κ ρ (r/2) r (![d,e] : Fin 2 → List (Fin 2)) W < ⊤) (k : Fin 2) :
    IsFiniteMeasure (nativeSquareQuadraticSlopeTrimRow T W k).variation := by
  have h := (ENNReal.le_tsum k).trans (nativeSquareQuadraticSlopeTrimRow_mass T κ ρ r hr hκ c L β d e W)
  have hlt := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)
  let A := ENNReal.ofReal (ρ^2 * (Real.sqrt (r/2))^2 *
    (r/2)^(ordinaryJetOrder ((nativeSquareQuadraticSlopeDirs d e) k)) / (r/2)^2)
  have hA : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hsp : (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • x)
      ∂(nativeSquareQuadraticSlopeTrimRow T W k).variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right hlt.ne hA
  constructor
  apply lt_of_le_of_lt _ hsp
  simpa only [lintegral_one] using
    lintegral_mono (μ := (nativeSquareQuadraticSlopeTrimRow T W k).variation) (fun x =>
      referenceUV_torusSteinerWeight_one_le ((r/2)*T) κ hκ.le ((r/2) • x))

/-- The position-space branches give the quadratic readout after subtracting the finite local term. -/
theorem nativeSquareQuadraticSlopeTrimRow_coord (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool) (d e : List (Fin 2))
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation]
    [∀ k, IsFiniteMeasure (nativeSquareQuadraticSlopeTrimRow T W k).variation]
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hu : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) :
    let read := (basis _).coord u
    let F := nativeOrdinaryLabelledRetainedRead c L T a read β
      (fun i => ((![d,e] : Fin 2 → List (Fin 2)) i).map ![(1,0),(0,1)])
    let localTerm := (T : ℂ)^2 * ∫ᵛ _, F ![0,0]
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) W]
    (∑ k, read (nativeSuccessorPairedJetWord c L T a β (nativeSquareQuadraticSlopeDirs d e k) (nativeSquareQuadraticSlopeTrimRow T W k))) =
      read (nativeSuccessorPairedJetWord c L T a β ![d,e] W) - localTerm := by
  intro read F localTerm
  have hs (dirs : Fin 2 → List (Fin 2)) (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hu 2 β
      (fun i => (dirs i).map ![(1,0),(0,1)]) y z
  dsimp only [read]
  simp_rw [coord_nativeSuccessorPairedJetWord]
  rw [nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β _ W (hs _)]
  have hBranch (k : Fin 2) := nativeSuccessorPairedJetCoord_eq_area_mul_pinned
    c L T a u β (nativeSquareQuadraticSlopeDirs d e k) (nativeSquareQuadraticSlopeTrimRow T W k) (hs _)
  simp_rw [hBranch, ← Finset.mul_sum]
  rw [← mul_sub]
  congr 1
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  have hm (x y : List (Fin 2)) (i : Fin 2) :
      ((![x,y] : Fin 2 → List (Fin 2)) i).map E =
        (![x.map E,y.map E] : Fin 2 → List (ℝ × ℝ)) i := by
    fin_cases i <;> rfl
  have hShift := hs ![d,e]
  simp only [← show E = ![(1,0),(0,1)] from rfl, hm] at hShift
  have H := (nativeOrdinaryPinnedPair_firstOrderPretrim c L T κ ρ r hr hκ a β d e W).2 read hShift
  dsimp only at H
  simp only [F, read, nativeSquareQuadraticSlopeDirs, ← show E = ![(1,0),(0,1)] from rfl,
    hm, List.map_cons] at H ⊢
  exact H.symm

/-- On a quadratic with one existing derivative the signed square-chart
remainder adds one derivative and subtracts the finite contact. Both inputs use the same trim and
the same outgoing sampler. The subtracted contact is the finite image-signed zeroth moment in the labelled word. -/
theorem exists_nativeJetSquareQuadraticSlopeTrim :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ), 0 < L →
        let c := packet7InitialRadius G
        let T := c/2*L
        let r := ((2 : ℝ)^j)⁻¹
        let site := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2)
          (packet7C3PositionScale_pos G) ∘ rgIntegerDisplacement
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
          (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ →
        ∀ (β : Fin 2 → Bool × Bool) (d e : List (Fin 2)) (U V : VectorMeasure Quad ℂ)
          [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
          let pre := ordinaryJetMass T κ ρ (r/2) r (![d,e] : Fin 2 → List (Fin 2))
          let post := nativeJetFamilyMass (fun _ : Fin 2 => 2)
            T κ ρ (r/2) (r/2) (nativeSquareQuadraticSlopeDirs d e) (m := 0)
          pre U < ⊤ → pre V < ⊤ →
          ∃ X Y : (Fin 2) → VectorMeasure Quad ℂ,
            (∀ k, IsFiniteMeasure (X k).variation ∧ IsFiniteMeasure (Y k).variation) ∧
            (∀ k E, MeasurableSet E →
              Disjoint E (range (fun z : (Fin 2 ⊕ Fin 0) → ℤ × ℤ => site ∘ z)) →
              X k E = 0 ∧ Y k E = 0) ∧
            post X ≤ B * ENNReal.ofReal (2 / (κ/2)^2) * pre U ∧
            post Y ≤ B * ENNReal.ofReal (2 / (κ/2)^2) * pre V ∧
            post (fun k => X k - Y k) ≤ B * ENNReal.ofReal (2 / (κ/2)^2) * pre (U - V) ∧
            ∀ (a : ℂ) (u : Finset (Fin (4*irDim c L))),
              (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
              let Q := nativeReceivingLowModeProjection c L (j+1)
              let read := (basis _).coord u
              let F := nativeOrdinaryLabelledRetainedRead c L T a read β
                (fun i => ((![d,e] : Fin 2 → List (Fin 2)) i).map ![(1,0),(0,1)])
              let localTerm (W : VectorMeasure Quad ℂ) := (T : ℂ)^2 *
                ∫ᵛ _, F ![0,0]
                  ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) W]
              (∀ Z, read (Q Z) = read Z) →
              (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β ((nativeSquareQuadraticSlopeDirs d e) k) (X k)))) =
                read (Q (nativeSuccessorPairedJetWord c L T a β (![d,e] : Fin 2 → List (Fin 2)) U)) - localTerm U ∧
              (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β ((nativeSquareQuadraticSlopeDirs d e) k) (Y k)))) =
                read (Q (nativeSuccessorPairedJetWord c L T a β (![d,e] : Fin 2 → List (Fin 2)) V)) - localTerm V := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, recon⟩ := exists_nativeJetF54TrimMaskedFamily_at_outgoingPlateau
  refine ⟨(max 1 B)^2, κ₀, ENNReal.pow_ne_top ((max_lt_iff.mpr
    ⟨ENNReal.one_lt_top, hB.lt_top⟩).ne), hκ₀, ?_⟩
  intro G j L hL c T r site _ _ _ κ ρ hκ hcap hρ β d e U V _ _ pre post hU hV
  have hr : 0 < r := by dsimp [r]; positivity
  let C := ENNReal.ofReal (2 / (κ/2)^2)
  have hm (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] :
      post (nativeSquareQuadraticSlopeTrimRow T W) ≤ C * pre W :=
    nativeSquareQuadraticSlopeTrimRow_mass T κ ρ r hr hκ c L β d e W
  have hDiff : post (fun k => nativeSquareQuadraticSlopeTrimRow T U k - nativeSquareQuadraticSlopeTrimRow T V k) ≤ C * pre (U - V) :=
    nativeSquareQuadraticSlopeTrimRow_difference_mass T κ ρ r hr hκ d e U V
  have hf (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] (hW : pre W < ⊤)
      (k : Fin 2) := nativeSquareQuadraticSlopeTrimRow_finite T κ ρ r hr hκ hρ c L β d e W hW k
  let (k : Fin 2) := hf U hU k
  let (k : Fin 2) := hf V hV k
  obtain ⟨X,Y,hFin,hSupport,hRead,hX,hY,hXY⟩ :=
    recon G j L hL (r/2) (by positivity) (by linarith) (m := 0) (N := 2)
      (fun _ : Fin 2 => 2) (fun _ => inferInstance) (fun _ => by decide)
      κ ρ (r/2) hκ.le hcap (fun _ => β) (nativeSquareQuadraticSlopeDirs d e) (nativeSquareQuadraticSlopeTrimRow T U) (nativeSquareQuadraticSlopeTrimRow T V)
  refine ⟨X,Y,hFin,hSupport, (hX.trans (mul_le_mul' le_rfl (hm U))).trans_eq (mul_assoc ..).symm,
    (hY.trans (mul_le_mul' le_rfl (hm V))).trans_eq (mul_assoc ..).symm,
    (hXY.trans (mul_le_mul' le_rfl hDiff)).trans_eq (mul_assoc ..).symm, ?_⟩
  intro a u hu Q read F localTerm hMask
  have hCoord (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] (hW : pre W < ⊤) :
      (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β ((nativeSquareQuadraticSlopeDirs d e) k)
        (nativeSquareQuadraticSlopeTrimRow T W k)))) =
        read (Q (nativeSuccessorPairedJetWord c L T a β (![d,e] : Fin 2 → List (Fin 2)) W)) - localTerm W := by
    let (k : Fin 2) := hf W hW k
    simp_rw [hMask]
    exact nativeSquareQuadraticSlopeTrimRow_coord T κ ρ r hr hκ c L β d e W a u hu
  constructor
  · refine (Finset.sum_congr rfl fun k _ => congrArg read (hRead k a).1).trans ?_
    exact hCoord U hU
  · refine (Finset.sum_congr rfl fun k _ => congrArg read (hRead k a).2).trans ?_
    exact hCoord V hV

end TiltedIsing.Impl.Reference.Packet7R1
