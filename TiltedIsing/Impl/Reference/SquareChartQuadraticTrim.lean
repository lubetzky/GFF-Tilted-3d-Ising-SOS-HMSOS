-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeTrimMaskedSeries
public import TiltedIsing.Impl.Reference.LabelledQuadraticBranchDifference
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import Mathlib.Tactic

/-! # Signed square-chart trim of bare quadratic rows -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- The two Taylor derivatives act on the moving field of the quadratic row. -/
@[expose] def nativeSquareQuadraticDirs (k : Fin 2 × Fin 2) : Fin 2 → List (Fin 2) :=
  ![[], [k.1, k.2]]

/-- Displacement from the pinned first field to the wrapped second field. -/
@[expose] noncomputable def nativeSquareQuadraticDisplacement (T : ℝ) [Fact (0 < T)]
    (x : Quad) : ℝ × ℝ :=
  referenceUV_wrapReanchor T (.inl 0) x (.inl 1)

/-- Coordinate of a displacement in the square chart. -/
@[expose] def nativePositionQuadraticComponent (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1, v.2]

/-- A quadratic Taylor branch after signed reanchoring. The first-order
branch uses power zero and one displacement component. The second-order
branch uses power one and two displacement components. -/
@[expose] noncomputable def nativePositionQuadraticTaylorRow
    (reanchor : VectorMeasure Quad ℂ →+ VectorMeasure Quad ℂ)
    (displacement : Quad → ℝ × ℝ) (power : ℕ) (moment : (ℝ × ℝ) → ℝ)
    (U : VectorMeasure Quad ℂ) : VectorMeasure Quad ℂ :=
  (referencePlanar_p115_taylorJetMeasure power (reanchor U) displacement
    (fun x => moment (displacement x))).map nativeQuadraticJetPin

/-- The plane branch uses ordinary relative coordinates at the first
fermion, with unit lift character. -/
@[expose] noncomputable def nativePositionQuadraticTaylorRowP
    (power : ℕ) (moment : (ℝ × ℝ) → ℝ) (U : VectorMeasure Quad ℂ) : VectorMeasure Quad ℂ :=
  nativePositionQuadraticTaylorRow
    (VectorMeasure.mapGm (fun x : Quad => fun i => x i - x (.inl 0)))
    (fun x => x (.inl 1)) power moment U

/-- A position-space branch of the second-order remainder of a bare quadratic. -/
@[expose] noncomputable def nativeSquareQuadraticTrimRow (T : ℝ) [Fact (0 < T)]
    (U : VectorMeasure Quad ℂ) (k : Fin 2 × Fin 2) : VectorMeasure Quad ℂ :=
  nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor T (.inl 0))
    (nativeSquareQuadraticDisplacement T) 1
    (fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2) U

/-- The post-trim mass of the position-space branches is bounded by the pretrim mass. -/
theorem nativeSquareQuadraticTrimRow_mass (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool)
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] :
    nativeJetFamilyMass (fun _ : Fin 2 × Fin 2 => 2) T κ ρ (r/2) (r/2) nativeSquareQuadraticDirs (m := 0) (nativeSquareQuadraticTrimRow T W) ≤
      ENNReal.ofReal (24 / (κ/2)^4) * ordinaryJetMass T κ ρ (r/2) r (fun _ : Fin 2 => []) W := by
  unfold nativeJetFamilyMass
  simp only [nativeJetMass_zeroSources, tsum_fintype, Fintype.sum_prod_type]
  exact (nativeOrdinaryPinnedPair_secondOrderPretrim c L T κ ρ r hr hκ 0 β W).1

/-- The same branches price the signed difference before variation. -/
theorem nativeSquareQuadraticTrimRow_difference_mass (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (U V : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeJetFamilyMass (fun _ : Fin 2 × Fin 2 => 2) T κ ρ (r/2) (r/2) nativeSquareQuadraticDirs (m := 0) (fun k => nativeSquareQuadraticTrimRow T U k - nativeSquareQuadraticTrimRow T V k) ≤
      ENNReal.ofReal (24 / (κ/2)^4) * ordinaryJetMass T κ ρ (r/2) r (fun _ : Fin 2 => []) (U-V) := by
  let pre := ordinaryJetMass T κ ρ (r/2) r (fun _ : Fin 2 => [])
  let v : Quad → ℝ × ℝ := nativeSquareQuadraticDisplacement T
  have hv : Measurable v := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
    (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hMeas (i : Fin 2) : Measurable (fun x => nativePositionQuadraticComponent (v x) i) := by
    fin_cases i
    · exact hv.fst
    · exact hv.snd
  have hNorm (x : Quad) (i : Fin 2) : ‖nativePositionQuadraticComponent (v x) i‖ ≤ ‖v x‖ := by
    fin_cases i
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hBranch (k : Fin 2 × Fin 2) :
      ordinaryJetMass T κ ρ (r/2) (r/2) (nativeSquareQuadraticDirs k)
        (nativeSquareQuadraticTrimRow T U k - nativeSquareQuadraticTrimRow T V k) ≤ ENNReal.ofReal (6 / (κ/2)^4) * pre (U-V) := by
    have H := nativeQuadraticWrappedBranch_difference_mass_le T κ ρ r hr hκ U V 1 2
      (fun x => nativePositionQuadraticComponent (v x) k.1 * nativePositionQuadraticComponent (v x) k.2)
      ((hMeas k.1).mul (hMeas k.2)) (fun _ => []) (nativeSquareQuadraticDirs k)
      (by simp [nativeSquareQuadraticDirs, ordinaryJetOrder, Fin.sum_univ_two])
    have hConst : (1/2 : ℝ)^2 * (((2*2 : ℕ).factorial : ℝ) / (κ/2)^(2*2 : ℕ)) =
        6 / (κ/2)^4 := by norm_num [Nat.factorial_succ] <;> ring
    dsimp only at H
    rw [hConst] at H
    exact H fun x => by
      rw [norm_mul, pow_two]
      exact mul_le_mul (hNorm x k.1) (hNorm x k.2) (norm_nonneg _) (norm_nonneg _)
  unfold nativeJetFamilyMass
  simp only [nativeJetMass_zeroSources, tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => hBranch k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- Each position-space branch is a finite signed measure under the pretrim bound. -/
theorem nativeSquareQuadraticTrimRow_finite (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool)
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation]
    (hW : ordinaryJetMass T κ ρ (r/2) r (fun _ : Fin 2 => []) W < ⊤) (k : Fin 2 × Fin 2) :
    IsFiniteMeasure (nativeSquareQuadraticTrimRow T W k).variation := by
  have h := (ENNReal.le_tsum k).trans (nativeSquareQuadraticTrimRow_mass T κ ρ r hr hκ c L β W)
  have hlt := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)
  let A := ENNReal.ofReal (ρ^2 * (Real.sqrt (r/2))^2 *
    (r/2)^(ordinaryJetOrder (nativeSquareQuadraticDirs k)) / (r/2)^2)
  have hA : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hsp : (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • x)
      ∂(nativeSquareQuadraticTrimRow T W k).variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right hlt.ne hA
  constructor
  apply lt_of_le_of_lt _ hsp
  simpa only [lintegral_one] using
    lintegral_mono (μ := (nativeSquareQuadraticTrimRow T W k).variation) (fun x =>
      referenceUV_torusSteinerWeight_one_le ((r/2)*T) κ hκ.le ((r/2) • x))

/-- The position-space branches give the quadratic readout after subtracting the finite local term. -/
theorem nativeSquareQuadraticTrimRow_coord (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (c L : ℝ) (β : Fin 2 → Bool × Bool)
    (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation]
    [∀ k, IsFiniteMeasure (nativeSquareQuadraticTrimRow T W k).variation]
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hu : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) :
    let read := (basis _).coord u
    let F (d : List (ℝ × ℝ)) := nativeOrdinaryLabelledRetainedRead c L T a read β ![[],d]
    let localTerm := (T : ℂ)^2 * ∫ᵛ x, (F [] ![0,0] + F [nativeSquareQuadraticDisplacement T x] ![0,0])
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) W]
    (∑ k, read (nativeSuccessorPairedJetWord c L T a β (nativeSquareQuadraticDirs k) (nativeSquareQuadraticTrimRow T W k))) =
      read (nativeSuccessorPairedJetWord c L T a β (fun _ => []) W) - localTerm := by
  intro read F localTerm
  have hs (d : Fin 2 → List (Fin 2)) (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hu 2 β
      (fun i => (d i).map ![(1,0),(0,1)]) y z
  dsimp only [read]
  simp_rw [coord_nativeSuccessorPairedJetWord]
  rw [nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β _ W (hs _)]
  have hBranch (k : Fin 2 × Fin 2) := nativeSuccessorPairedJetCoord_eq_area_mul_pinned
    c L T a u β (nativeSquareQuadraticDirs k) (nativeSquareQuadraticTrimRow T W k) (hs _)
  simp_rw [hBranch, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, ← mul_sub]
  congr 1
  have H := (nativeOrdinaryPinnedPair_secondOrderPretrim c L T κ ρ r hr hκ a β W).2
    read (by simpa only [List.map_nil, nativeOrdinaryOccurrenceJet_nil,
      nativeOrdinaryLabelledRetainedRead, nativeCenteredRetainedRead] using hs (fun _ => []))
  dsimp only at H
  have hDirs (i j : Fin 2) (l : Fin 2) :
      (nativeSquareQuadraticDirs (i,j) l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) =
        (![[], [(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i,
          (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) j]] : Fin 2 → List (ℝ × ℝ)) l := by
    fin_cases l <;> rfl
  have hDisp : nativeSquareQuadraticDisplacement T =
      (fun x : Quad => referenceUV_wrapReanchor T (.inl 0) x (.inl 1)) := rfl
  simp only [hDirs, List.map_nil, nativeOrdinaryOccurrenceJet_nil,
    nativeOrdinaryLabelledRetainedRead, nativeCenteredRetainedRead, nativeSquareQuadraticTrimRow,
    nativePositionQuadraticTaylorRow, hDisp, nativePositionQuadraticComponent, F, read] at H ⊢
  linear_combination -H

/-- On bare quadratic rows the signed square-chart Taylor remainder has
four branches with two derivatives. Both inputs use the same trim and
the same outgoing sampler. The subtracted constant and slope are the
finite signed torus moments of the original row. -/
theorem exists_nativeJetSquareQuadraticTrim :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ), 0 < L →
        let c := packet7InitialRadius G
        let T := c/2*L
        let r := ((2 : ℝ)^j)⁻¹
        let site := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2)
          (packet7C3PositionScale_pos G) ∘ rgIntegerDisplacement
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
          (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ →
        ∀ (β : Fin 2 → Bool × Bool) (U V : VectorMeasure Quad ℂ)
          [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
          let pre := ordinaryJetMass T κ ρ (r/2) r (fun _ : Fin 2 => [])
          let post := nativeJetFamilyMass (fun _ : Fin 2 × Fin 2 => 2)
            T κ ρ (r/2) (r/2) nativeSquareQuadraticDirs (m := 0)
          pre U < ⊤ → pre V < ⊤ →
          ∃ X Y : (Fin 2 × Fin 2) → VectorMeasure Quad ℂ,
            (∀ k, IsFiniteMeasure (X k).variation ∧ IsFiniteMeasure (Y k).variation) ∧
            (∀ k E, MeasurableSet E →
              Disjoint E (range (fun z : (Fin 2 ⊕ Fin 0) → ℤ × ℤ => site ∘ z)) →
              X k E = 0 ∧ Y k E = 0) ∧
            post X ≤ B * ENNReal.ofReal (24 / (κ/2)^4) * pre U ∧
            post Y ≤ B * ENNReal.ofReal (24 / (κ/2)^4) * pre V ∧
            post (fun k => X k - Y k) ≤ B * ENNReal.ofReal (24 / (κ/2)^4) * pre (U - V) ∧
            ∀ (a : ℂ) (u : Finset (Fin (4*irDim c L))),
              (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
              let Q := nativeReceivingLowModeProjection c L (j+1)
              let read := (basis _).coord u
              let F (d : List (ℝ × ℝ)) :=
                nativeOrdinaryLabelledRetainedRead c L T a read β ![[],d]
              let localTerm (W : VectorMeasure Quad ℂ) := (T : ℂ)^2 *
                ∫ᵛ x, (F [] ![0,0] + F [nativeSquareQuadraticDisplacement T x] ![0,0])
                  ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) W]
              (∀ Z, read (Q Z) = read Z) →
              (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareQuadraticDirs k) (X k)))) =
                read (Q (nativeSuccessorPairedJetWord c L T a β (fun _ => []) U)) - localTerm U ∧
              (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareQuadraticDirs k) (Y k)))) =
                read (Q (nativeSuccessorPairedJetWord c L T a β (fun _ => []) V)) - localTerm V := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, recon⟩ := exists_nativeJetF54TrimMaskedFamily_at_outgoingPlateau
  refine ⟨(max 1 B)^2, κ₀, ENNReal.pow_ne_top ((max_lt_iff.mpr
    ⟨ENNReal.one_lt_top, hB.lt_top⟩).ne), hκ₀, ?_⟩
  intro G j L hL c T r site _ _ _ κ ρ hκ hcap hρ β U V _ _ pre post hU hV
  have hr : 0 < r := by dsimp [r]; positivity
  let C := ENNReal.ofReal (24 / (κ/2)^4)
  have hm (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] :
      post (nativeSquareQuadraticTrimRow T W) ≤ C * pre W :=
    nativeSquareQuadraticTrimRow_mass T κ ρ r hr hκ c L β W
  have hDiff : post (fun k => nativeSquareQuadraticTrimRow T U k - nativeSquareQuadraticTrimRow T V k) ≤ C * pre (U - V) :=
    nativeSquareQuadraticTrimRow_difference_mass T κ ρ r hr hκ U V
  have hf (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] (hW : pre W < ⊤)
      (k : Fin 2 × Fin 2) := nativeSquareQuadraticTrimRow_finite T κ ρ r hr hκ hρ c L β W hW k
  letI (k : Fin 2 × Fin 2) := hf U hU k
  letI (k : Fin 2 × Fin 2) := hf V hV k
  obtain ⟨X,Y,hFin,hSupport,hRead,hX,hY,hXY⟩ :=
    recon G j L hL (r/2) (by positivity) (by linarith) (m := 0) (N := 2)
      (fun _ : Fin 2 × Fin 2 => 2) (fun _ => inferInstance) (fun _ => by decide)
      κ ρ (r/2) hκ.le hcap (fun _ => β) nativeSquareQuadraticDirs (nativeSquareQuadraticTrimRow T U) (nativeSquareQuadraticTrimRow T V)
  refine ⟨X,Y,hFin,hSupport, (hX.trans (mul_le_mul' le_rfl (hm U))).trans_eq (mul_assoc ..).symm,
    (hY.trans (mul_le_mul' le_rfl (hm V))).trans_eq (mul_assoc ..).symm,
    (hXY.trans (mul_le_mul' le_rfl hDiff)).trans_eq (mul_assoc ..).symm, ?_⟩
  intro a u hu Q read F localTerm hMask
  have hCoord (W : VectorMeasure Quad ℂ) [IsFiniteMeasure W.variation] (hW : pre W < ⊤) :
      (∑ k, read (Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareQuadraticDirs k)
        (nativeSquareQuadraticTrimRow T W k)))) =
        read (Q (nativeSuccessorPairedJetWord c L T a β (fun _ => []) W)) - localTerm W := by
    letI (k : Fin 2 × Fin 2) := hf W hW k
    simp_rw [hMask]
    exact nativeSquareQuadraticTrimRow_coord T κ ρ r hr hκ c L β W a u hu
  constructor
  · refine (Finset.sum_congr rfl fun k _ => congrArg read (hRead k a).1).trans ?_
    exact hCoord U hU
  · refine (Finset.sum_congr rfl fun k _ => congrArg read (hRead k a).2).trans ?_
    exact hCoord V hV

end TiltedIsing.Impl.Reference.Packet7R1
