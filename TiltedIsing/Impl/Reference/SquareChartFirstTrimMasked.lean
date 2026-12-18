-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartFirstTrim
public import TiltedIsing.Impl.Reference.LatticeTrimMaskedSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import Mathlib.Tactic

/-! # Reconstructed square-chart quartic and source-bilinear trims -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Taylor derivative on the indicated moving field. -/
@[expose] def nativeSquareFirstTrimDirs {f : ℕ} (i : Fin f × Fin 2) (l : Fin f) : List (Fin 2) :=
  if l = i.1 then [i.2] else []

private theorem nativeSquareFirstTrimDirs_order {f : ℕ} (i : Fin f × Fin 2) :
    ordinaryJetOrder (nativeSquareFirstTrimDirs i) = 1 := by
  classical
  simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]

/-- Charge the added derivative at the outgoing engineering radius.
Its factor cancels the inverse incoming radius in the displacement. -/
theorem nativeSquareFirstTrim_mass_le_of_spatial
    {f m : ℕ} (T r κ ρ : ℝ) [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hρ : 0 ≤ ρ) (C : ℝ) (hC : 0 ≤ C)
    (i : Fin f × Fin 2)
    (U J : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (h : (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • x) ∂J.variation) ≤
      ENNReal.ofReal (r⁻¹ * C) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) :
    nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareFirstTrimDirs i) J ≤
      ENNReal.ofReal (C/2) * nativeJetMass T κ ρ (r/2) r (fun _ => []) U := by
  unfold nativeJetMass
  rw [nativeSquareFirstTrimDirs_order]
  simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, zero_add]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  conv_lhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [pow_add, pow_one]
  field_simp <;> ring

/-- Transfer a centered Taylor identity with its finite contact to the
Haar-restored native outgoing coordinate. Each signed lattice branch is
read on the same mask as its continuum Taylor segment. -/
theorem nativeSquareFirstTrim_maskedCoord_of_branches
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (pin : Fin f ⊕ Fin m) (b : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (J X : Fin f × Fin 2 → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (J k).variation] :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let W (d : Fin f → List (Fin 2)) := nativeSuccessorPairedJetWord c L T a β d
    let test (d : Fin f → List (Fin 2)) := nativeOrdinaryLabelledRetainedRead c L T a read β
      (fun l => (d l).map ![(1,0),(0,1)])
    let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
    (∀ A, read (Q A) = read A) →
    (∀ k, Q (W (nativeSquareFirstTrimDirs k) (X k)) = Q (W (nativeSquareFirstTrimDirs k) (J k))) →
    ((∫ᵛ x, F (fun l => x l - x pin) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) - F 0 * b =
      ∑ k, ∫ᵛ x, test (nativeSquareFirstTrimDirs k) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; J k]) →
    (∑ k, read (Q (W (nativeSquareFirstTrimDirs k) (X k)))) =
      read (Q (W (fun _ => []) U)) - (T : ℂ)^2 * (F 0 * b) := by
  intro Q read W test F hMask hLift hTrim
  have hShift (d : Fin f → List (Fin 2)) (y : Fin f → ℝ × ℝ) (z : ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral f β
      (fun i => (d i).map ![(1,0),(0,1)]) y z
  have hCenter (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      F (fun l => x l - x pin) = test (fun _ => []) (x ∘ Sum.inl) := by
    simpa only [test, F, read, nativeOrdinaryLabelledRetainedRead, List.map_nil,
      nativeOrdinaryOccurrenceJet_nil, nativeCenteredRetainedRead, sub_eq_add_neg, Function.comp_apply]
      using hShift (fun _ => []) (x ∘ Sum.inl) (-x pin)
  have hCoord (d : Fin f → List (Fin 2))
      (A : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure A.variation] :
      read (Q (W d A)) = (T : ℂ)^2 *
        ∫ᵛ x, test d (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; A] := by
    rw [hMask]
    exact (coord_nativeSuccessorPairedJetWord c L T a β d A u).trans
      (nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β d A (hShift d))
  refine (Finset.sum_congr rfl fun k _ => congrArg read (hLift k)).trans ?_
  rw [hCoord (fun _ => []) U, ← mul_sub]
  simp_rw [hCenter] at hTrim
  simp_rw [fun k => hCoord (nativeSquareFirstTrimDirs k) (J k), ← Finset.mul_sum]
  exact congrArg ((T : ℂ)^2 * ·) hTrim.symm

/-- The same outgoing mask and reconstruction apply to the signed
first-order remainder of either incoming row, at any bounded arity.
The finite signed contact is returned separately. -/
theorem exists_nativeJetSquareFirstTrimPair :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
    ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ), 0 < L →
      let c := packet7InitialRadius G
      let T := c/2 * L
      let r := ((2 : ℝ)^j)⁻¹
      let site := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2)
        (packet7C3PositionScale_pos G) ∘ rgIntegerDisplacement
      ∀ [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
        (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 0 ≤ ρ →
      ∀ {f m : ℕ} (pin : Fin f ⊕ Fin m) (β : Fin f → Bool × Bool)
        (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        let X := (Fin f ⊕ Fin m) → ℝ × ℝ
        let I := Fin f × Fin 2
        let Win (A : VectorMeasure X ℂ) :=
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂A.variation
        let pre := nativeJetMass T κ ρ (r/2) r (fun _ : Fin f => [])
        let post := nativeJetFamilyMass (fun _ : I => f) T κ ρ (r/2) (r/2) nativeSquareFirstTrimDirs
        let C := B^(f+m) * (↑(2*f) : ℝ≥0∞) * ENNReal.ofReal (1440 / (κ/2)^6 * Real.exp (2*κ))
        Win U < ⊤ → Win V < ⊤ →
        ∃ (b : VectorMeasure X ℂ →+ ℂ) (A A' : I → VectorMeasure X ℂ),
          Packet7R1SquareFirstTrimContact T r pin b ∧
          (∀ W, ‖b W‖ₑ ≤ Win W) ∧
          (∀ k, IsFiniteMeasure (A k).variation ∧ IsFiniteMeasure (A' k).variation) ∧
          (∀ k S, MeasurableSet S →
            Disjoint S (range (fun z : (Fin f ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
            A k S = 0 ∧ A' k S = 0) ∧
          post A ≤ C * pre U ∧ post A' ≤ C * pre V ∧
          post (fun k => A k - A' k) ≤ C * pre (U - V) ∧
          ∀ (a : ℂ) (u : Finset (Fin (4*irDim c L))),
            (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
            let Q := nativeReceivingLowModeProjection c L (j+1)
            let read := (basis _).coord u
            let F := nativeCenteredRetainedRead c L T a read f β
            let row (W : I → VectorMeasure X ℂ) (k : I) :=
              read (Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareFirstTrimDirs k) (W k)))
            let raw (W : VectorMeasure X ℂ) :=
              read (Q (nativeSuccessorPairedJetWord c L T a β (fun _ => []) W)) -
                (T : ℂ)^2 * (F 0 * b W)
            (∀ Z, read (Q Z) = read Z) →
            (∑ k, row A k) = raw U ∧ (∑ k, row A' k) = raw V := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, recon⟩ := exists_nativeJetF54TrimMaskedFamily_at_outgoingPlateau
  refine ⟨max 1 B, κ₀, (max_lt_iff.mpr ⟨ENNReal.one_lt_top, hB.lt_top⟩).ne, hκ₀, ?_⟩
  intro G j L hL c T r site _ _ _ κ ρ hκ hcap hρ f m pin β U V _ _ X I Win pre post C hU hV
  have hr : 0 < r := by dsimp [r]; positivity
  let _ : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  obtain ⟨b, J, hLift, _, hb, hJ, hDiff, hTrim⟩ := exists_nativeJetSquareFirstTrimBranches c L T r κ hr hκ pin
  let D : ℝ := 2880 / (κ/2)^6 * Real.exp (2*κ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfin (W : VectorMeasure X ℂ) [IsFiniteMeasure W.variation] (hW : Win W < ⊤)
      (k : I) : IsFiniteMeasure (J W k).variation := by
    constructor
    refine lt_of_le_of_lt ?_ ((hJ W k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW))
    simpa only [lintegral_one] using
      lintegral_mono (μ := (J W k).variation)
        (fun x => referenceUV_torusSteinerWeight_one_le ((r/2)*T) κ hκ.le ((r/2) • x))
  let _ (k : I) := hfin U hU k
  let _ (k : I) := hfin V hV k
  obtain ⟨A,A',hfA,hSupp,hEq,hA,hA',hAA'⟩ :=
    recon G j L hL (r/2) (half_pos hr).le (by linarith) (m := m) (N := f+m)
      (fun _ : I => f) (fun _ => ⟨pin⟩) (fun _ => le_rfl)
      κ ρ (r/2) hκ.le hcap (fun _ => β) nativeSquareFirstTrimDirs (J U) (J V)
  have hSum (W : VectorMeasure X ℂ) (Z : I → VectorMeasure X ℂ)
      (hZ : ∀ k, (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • x)
        ∂(Z k).variation) ≤ ENNReal.ofReal (r⁻¹*D) * Win W) :
      (max 1 B)^(f+m) * post Z ≤ C * pre W := by
    have hRow (k : I) := nativeSquareFirstTrim_mass_le_of_spatial T r κ ρ hr hρ D hD k W (Z k) (hZ k)
    unfold post nativeJetFamilyMass
    rw [tsum_fintype]
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hRow k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have hHalf : D/2 = 1440 / (κ/2)^6 * Real.exp (2*κ) := by
      dsimp [D]
      ring
    rw [hHalf]
    simp only [C, pre, Nat.cast_mul, Fintype.card_fin]
    ac_rfl
  refine ⟨b,A,A',hLift,hb,hfA,hSupp,hA.trans (hSum U (J U) (hJ U)),hA'.trans (hSum V (J V) (hJ V)),
    hAA'.trans (hSum (U-V) _ (fun k => (hDiff U V hU hV k).2)),?_⟩
  intro a u hNeutral Q read F row raw hMask
  have hRow (W : VectorMeasure X ℂ) [IsFiniteMeasure W.variation] (hW : Win W < ⊤)
      (Z : I → VectorMeasure X ℂ)
      (hz : ∀ k, Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareFirstTrimDirs k) (Z k)) =
        Q (nativeSuccessorPairedJetWord c L T a β (nativeSquareFirstTrimDirs k) (J W k))) :
      (∑ k, row Z k) = raw W := by
    let _ (k : I) := hfin W hW k
    apply nativeSquareFirstTrim_maskedCoord_of_branches c L T (j+1) a β u hNeutral pin
      (b W) W (J W) Z hMask hz
    simpa only [nativeSquareFirstTrimDirs, apply_ite, List.map_cons, List.map_nil] using
      hTrim W hW a β read
  exact ⟨hRow U hU A (fun k => (hEq k a).1), hRow V hV A' (fun k => (hEq k a).2)⟩

end TiltedIsing.Impl.Reference.Packet7R1
