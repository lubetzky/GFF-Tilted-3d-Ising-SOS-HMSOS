-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticTrim
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
import all TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import TiltedIsing.Impl.Reference.C3QuarticOccupiedLocalProbes
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Native quartic probe and the coherent square-chart contact -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

local notation "Quartic" => ((Fin 4 ⊕ Fin 0) → ℝ × ℝ)

private theorem norm_commonQuarticPhase_sub_one_le (T : ℝ) (hT : 0 < T)
    (ε : Fin 4 → Bool) (y : Quartic) :
    ‖packet7C3QuarticFourierPhase T (0,0) ε y - 1‖ ≤
      (2 * Real.pi / T) * ∑ i : Fin 4, ‖y (.inl i)‖ := by
  let z (i : Fin 4) := if ε i then y (.inl i) else -y (.inl i)
  let k := Real.pi / T
  let b (i : Fin 4) := -(k * (z i).1 + k * (z i).2)
  have hb (i : Fin 4) :
      referenceDensityTorusRawFourierPhase T (0,0) (z i) = Complex.I * (b i : ℂ) := by
    unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
      referenceDensityPhysicalModeMomentum referenceDensityModeCoordinate b k
    simp only [Int.cast_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_add]
    push_cast
    ring
  have hPhase : packet7C3QuarticFourierPhase T (0,0) ε y =
      Complex.exp (Complex.I * ((∑ i, b i : ℝ) : ℂ)) := by
    change (∏ i, Complex.exp (referenceDensityTorusRawFourierPhase T (0,0) (z i))) = _
    simp_rw [hb]
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [hPhase]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show 2 * Real.pi / T = 2*k by dsimp [k]; ring]
  unfold b
  rw [abs_neg, ← mul_add, abs_mul, abs_of_nonneg (div_nonneg Real.pi_pos.le hT.le)]
  have hnorm : ‖z i‖ = ‖y (.inl i)‖ := by simp [z, apply_ite]
  have h₁ := norm_fst_le (z i)
  have h₂ := norm_snd_le (z i)
  rw [Real.norm_eq_abs, hnorm] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (div_nonneg Real.pi_pos.le hT.le : 0 ≤ k)]

private theorem coherentDisplacement_le_weight {I : Type*} [Fintype I]
    (T r κ : ℝ) [Fact (0 < r*T)] (hr : 0 < r) (hκ : 0 < κ)
    (pin i : I) (x y : I → ℝ × ℝ) (hp : y pin = 0)
    (hℓ : referenceUV_steinerLength (Finset.univ.image (r • y)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1) :
    ENNReal.ofReal ‖y i‖ ≤
      ENNReal.ofReal (r⁻¹ * (Real.exp (2*κ)/(2*κ^2))) *
        referenceUV_torusSteinerWeight (r*T) κ (r • x) := by
  classical
  let _ : Nonempty I := ⟨pin⟩
  let X := Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))
  let N := referenceUV_steinerLength X
  have hN : 0 ≤ N := referenceUV_steinerLength_nonneg _ (Finset.univ_nonempty.image _)
  have hDist := referenceUV_sqrt_dist_le_steinerLength
    (Finset.mem_image_of_mem (r • y) (Finset.mem_univ i))
    (Finset.mem_image_of_mem (r • y) (Finset.mem_univ pin))
  rw [Pi.smul_apply, Pi.smul_apply, hp, smul_zero, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr] at hDist
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hDist.trans hℓ) 2
  rw [Real.sq_sqrt (mul_nonneg hr.le (norm_nonneg _))] at hSq
  have hExp := Real.pow_div_factorial_le_exp (x := (2*κ)*(N+1)) (show 0 ≤ (2*κ)*(N+1) by positivity) 2
  norm_num [mul_pow] at hExp
  have hExp' : (N+1)^2 ≤ (Real.exp (2*κ)/(2*κ^2)) * Real.exp (2*κ*N) := by
    rw [show (2*κ)*(N+1) = 2*κ*N + 2*κ by ring, Real.exp_add] at hExp
    calc
      (N+1)^2 ≤ Real.exp (2*κ*N) * Real.exp (2*κ) / (2*κ^2) := by
        apply (le_div_iff₀ (show 0 < 2*κ^2 by positivity)).mpr
        convert hExp using 1; ring
      _ = _ := by ring
  have hW : referenceUV_torusSteinerWeight (r*T) κ (r • x) =
      ENNReal.ofReal (referenceUV_steinerWeight κ X) := by
    rw [← referenceUV_torusSteinerWeight_wrap (r*T) κ pin (r • x)]
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    simp only [X, referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient]
  rw [hW, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖y i‖ = r⁻¹ * (r * ‖y i‖) := by field_simp
    _ ≤ r⁻¹ * ((Real.exp (2*κ)/(2*κ^2)) * referenceUV_steinerWeight κ X) :=
      mul_le_mul_of_nonneg_left
        (hSq.trans (hExp'.trans (mul_le_mul_of_nonneg_left
          (exp_steinerLength_le_weight κ X) (by positivity)))) (by positivity)
    _ = _ := by ring

/-- The finite quartic Fourier phase differs from the coincident test by
an inverse-period factor, paid at the incoming spatial radius on a
coherent lift. The signed measure can be the one used by the trim. -/
theorem nativeSquareQuarticContact_phase_error
    (T r κ : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hκ : 0 < κ)
    (pin : Fin 4 ⊕ Fin 0) (ε : Fin 4 → Bool)
    (u : Quartic → Quartic) (hu : Measurable u) (hp : ∀ x, u x pin = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (r • u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1)
    (η : VectorMeasure Quartic ℂ) [IsFiniteMeasure η.variation] :
    ‖(∫ᵛ x, packet7C3QuarticFourierPhase T (0,0) ε (u x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; η]) - η univ‖ₑ ≤
      ENNReal.ofReal (8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) / (T*r)) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂η.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let P := packet7C3QuarticFourierPhase T (0,0) ε
  have hT : 0 < T := Fact.out
  have hm : Measurable (P ∘ u) := by
    refine (show Continuous P from ?_).measurable.comp hu
    unfold P packet7C3QuarticFourierPhase
    apply continuous_finsetProd
    intro i _
    cases ε i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      unfold referenceDensityTorusRawFourierPhase <;> fun_prop
  have hInt : η.Integrable (P ∘ u) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (packet7C3OccupiedQuarticPhase_norm T (0,0) ε (u x)).le)
  have hOne : η.Integrable (fun _ => (1 : ℂ)) := integrable_const _
  have hSubtract := VectorMeasure.integral_fun_sub (B := B) hInt hOne
  rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] at hSubtract
  change ‖(∫ᵛ x, (P ∘ u) x ∂[B; η]) - η univ‖ₑ ≤ _
  rw [← hSubtract]
  have hOp : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  refine (VectorMeasure.enorm_integral_le_lintegral_enorm.trans
    (mul_le_of_le_one_left' hOp)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change ‖P (u x) - 1‖ₑ ≤ _
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_commonQuarticPhase_sub_one_le T hT ε (u x))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ =>
    coherentDisplacement_le_weight T r κ hr hκ pin (.inl i) x (u x) (hp x) (hℓ x))
  refine (mul_le_mul' le_rfl hSum).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The masked native quartic of a bare row converges to the contact read
on the signed coherent lift. This is the same contact amplitude used by the
first-order trim, including its antiperiodic sign. The bound uses the
incoming spatial integral at the original exponent. -/
theorem nativeSquareQuarticContact_masked_error
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ) (r κ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hr : 0 < r) (hκ : 0 < κ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hMode : ∀ w : ℤˣ, irEquiv (packet7InitialRadius D) L (⟨(0,0),h⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    (pin : Fin 4 ⊕ Fin 0) (β : Fin 4 → Bool × Bool)
    (μ : VectorMeasure Quartic ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    ∀ (u : Quartic → Quartic), Measurable u → (∀ x, u x pin = 0) →
      (∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) →
      (∀ x, referenceUV_steinerLength (Finset.univ.image (r • u x)) ≤
        referenceUV_steinerLength
          (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1) →
      let S := {x : Quartic | referenceUV_liftSign
        (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1}
      let η := μ.restrict S - μ.restrict Sᶜ
      let k := (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L (0,0) h β
      ‖packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
          (nativeSuccessorPairedJetWord c L T a β (fun _ => []) μ)) - k * η univ‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc^2 * (8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) / (T*r))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  intro c T Q a u hu hp hq hℓ S η k
  let B := ContinuousLinearMap.mul ℝ ℂ
  let read := packet7C3QuarticLogReadout c L
  let v := packet7C3QuarticSupport c L (0,0) h
  let F (x : Quartic) := nativeCenteredRetainedRead c L T a read 4 β (x ∘ Sum.inl)
  let P := packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2)
  have hShift := selectedOrdinaryQuarticRetainedRead_translate c L T a β
  have hShiftCoord (y : Fin 4 → ℝ × ℝ) z :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord v) β (fun _ => [])
          (fun i => y i + z) =
        nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord v) β (fun _ => []) y := by
    have H := hShift y z
    rw [quarticLogReadout_coord c L h] at H
    apply mul_left_cancel₀ (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hL.ne'))
    simpa only [v, nativeCenteredRetainedRead, nativeOrdinaryLabelledRetainedRead,
      nativeOrdinaryOccurrenceJet_nil, LinearMap.smul_apply, smul_eq_mul] using H
  have hArea : read (nativeSuccessorPairedJetWord c L T a β (fun _ => []) μ) =
      (T : ℂ)^2 * ∫ᵛ x, F x ∂[B; μ] := by
    have H := nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a v β
      (fun _ => []) μ hShiftCoord
    dsimp only [read, F]
    simp_rw [quarticLogReadout_coord c L h, LinearMap.smul_apply, smul_eq_mul]
    rw [coord_nativeSuccessorPairedJetWord, H, mul_left_comm]
    congr 1
    obtain ⟨hm, K, hK⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a
      ((basis _).coord v) 4 β
    have hInt : μ.Integrable (fun x : Quartic =>
        nativeCenteredRetainedRead c L T a ((basis _).coord v) 4 β (x ∘ Sum.inl)) :=
      Integrable.of_bound
        (hm.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i))).aestronglyMeasurable
        K (Eventually.of_forall fun x => hK (x ∘ Sum.inl))
    simpa only [B, v, nativeOrdinaryLabelledRetainedRead, nativeOrdinaryOccurrenceJet_nil,
      nativeCenteredRetainedRead, List.map_nil, LinearMap.smul_apply, smul_eq_mul] using
      (referenceUV_pair_const_mul μ _ hInt ((L : ℂ)^6)).symm
  obtain ⟨hη, hPair⟩ := nativeRetainedRead_coherent_pair_atPin c L T a read β pin μ u hu hq
  let _ : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hη
  have hCenter (x : Quartic) : F (fun i => x i - x pin) = F x :=
    hShift (x ∘ Sum.inl) (-x pin)
  change (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] at hPair
  simp_rw [hCenter] at hPair
  have hPhase : (T : ℂ)^2 * (∫ᵛ x, F (u x) ∂[B; η]) =
      k * ∫ᵛ x, P (u x) ∂[B; η] := by
    have hPoint (x : Quartic) : (T : ℂ)^2 * F (u x) = k * P (u x) :=
      selectedOrdinaryQuarticRetainedRead_area D hL h β (u x)
    rw [← Complex.ofReal_pow, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
    simp_rw [Complex.real_smul, Complex.ofReal_pow, hPoint]
    refine referenceUV_pair_const_mul η _ ?_ _
    exact Integrable.of_bound ((quarticFourierPhase_measurable T β).comp hu).aestronglyMeasurable
      1 (Eventually.of_forall fun x => (packet7C3OccupiedQuarticPhase_norm _ _ _ _).le)
  rw [selectedOrdinaryQuarticLogReadout_lowModeProjection c L j h hMode, hArea, hPair, hPhase,
    ← mul_sub, enorm_mul]
  have hk : ‖k‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [show ‖k‖ = _ from norm_mul _ _, norm_pow, Complex.norm_of_nonneg Q.sqrtDisc_pos.le]
    exact mul_le_of_le_one_right (sq_nonneg _) (quarticLabelSign_norm_le c L h β)
  refine (mul_le_mul' hk ((nativeSquareQuarticContact_phase_error T r κ hr hκ pin
    (fun i => (β i).2) u hu hp hℓ η).trans (mul_le_mul' le_rfl (lintegral_mono' hη le_rfl)))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private theorem quarticProjection_occurrenceJet
    (c L T : ℝ) (a : ℂ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (β : Bool × Bool) (ds : List (ℝ × ℝ)) (x : ℝ × ℝ) :
    let v := packet7C3QuarticSupport c L (0,0) h
    let M := (ds.map (fun y => referenceDensityTorusRawFourierPhase T (0,0)
      (if β.2 then y else -y))).prod
    quarticCoordinateProjection v (nativeOrdinaryOccurrenceJet c L T a β ds x) =
      M • quarticCoordinateProjection v (packet7C3RetainedPositionProbe c L T a β x) := by
  classical
  intro v M
  let p (j : IRPair c L) := phiIdx (irEquiv c L j) (!β.2)
  have hp (j : IRPair c L) : p j ∈ v ↔ j.1.val = (0,0) := by
    rcases j with ⟨⟨u, hu⟩, w⟩
    rcases Int.units_eq_one_or w with rfl | rfl <;>
      cases hb : β.2 <;> simp [p, v, packet7C3QuarticSupport, hb, phiIdx_inj]
  have hproj (j : IRPair c L) :
      quarticCoordinateProjection v (Pi.single (p j) (1 : ℂ) : Gen (irDim c L)) =
        if j.1.val = (0,0) then Pi.single (p j) 1 else 0 := by
    rw [← Pi.basisFun_apply, quarticCoordinateProjection_basis]
    simp only [hp]
  unfold nativeOrdinaryOccurrenceJet packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ • (_ • quarticCoordinateProjection v (Pi.single (p j) 1)) =
    M • (_ • (_ • quarticCoordinateProjection v (Pi.single (p j) 1)))
  rw [hproj]
  by_cases hj : j.1.val = (0,0)
  · simp only [hj, ite_true, M, smul_smul]
    split_ifs <;> simp <;> ring_nf
  · simp [hj]

/-- At the native common quartic mode every derivative contributes its
multiplier on the corresponding field. The projection kills all other
momenta before the four signed exterior slots are combined. -/
theorem nativeSquareQuarticRetainedJetRead_eq_mul
    (c L T : ℝ) (a : ℂ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) (ds : Fin 4 → List (ℝ × ℝ)) (y : Fin 4 → ℝ × ℝ) :
    nativeOrdinaryLabelledRetainedRead c L T a (packet7C3QuarticLogReadout c L) β ds y =
      (∏ i, ((ds i).map (fun x => referenceDensityTorusRawFourierPhase T (0,0)
        (if (β i).2 then x else -x))).prod) *
        nativeCenteredRetainedRead c L T a (packet7C3QuarticLogReadout c L) 4 β y := by
  let v := packet7C3QuarticSupport c L (0,0) h
  let P := quarticCoordinateProjection v
  let J i := nativeOrdinaryOccurrenceJet c L T a (β i) (ds i) (y i)
  let X i := packet7C3RetainedPositionProbe c L T a (β i) (y i)
  let M i := ((ds i).map (fun x => referenceDensityTorusRawFourierPhase T (0,0)
    (if (β i).2 then x else -x))).prod
  have hJ : (fun i => P (J i)) = fun i => M i • P (X i) := by
    funext i
    exact quarticProjection_occurrenceJet c L T a h (β i) (ds i) (y i)
  have hCoord :
      (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 4 J) =
        (∏ i, M i) * (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 4 X) := by
    calc
      _ = (basis _).coord v (ExteriorAlgebra.map P (ExteriorAlgebra.ιMulti ℂ 4 J)) :=
        (quarticCoord_map_projection v _).symm
      _ = (∏ i, M i) *
          (basis _).coord v (ExteriorAlgebra.map P (ExteriorAlgebra.ιMulti ℂ 4 X)) := by
        rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
        change (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 4 (fun i => P (J i))) = _
        rw [hJ, AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
        rfl
      _ = _ := congrArg ((∏ i, M i) * ·) (quarticCoord_map_projection v _)
  simp only [nativeOrdinaryLabelledRetainedRead, nativeCenteredRetainedRead,
    quarticLogReadout_coord c L h, LinearMap.smul_apply, smul_eq_mul]
  change (L : ℂ)^6 * (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 4 J) =
    (∏ i, M i) * ((L : ℂ)^6 * (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 4 X))
  rw [hCoord, mul_left_comm]

private theorem nativeSquareQuarticPairedJet_eq_pinned
    (c L T : ℝ) (hL : 0 < L) [Fact (0 < T)] (a : ℂ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) (ds : Fin 4 → List (Fin 2))
    (μ : VectorMeasure Quartic ℂ) [IsFiniteMeasure μ.variation] :
    let d (i : Fin 4) := (ds i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let read := packet7C3QuarticLogReadout c L
    read (nativeSuccessorPairedJetWord c L T a β ds μ) =
      (T : ℂ)^2 * ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a read β d (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro d read
  let v := packet7C3QuarticSupport c L (0,0) h
  have hShift (y : Fin 4 → ℝ × ℝ) z :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord v) β d (fun i => y i + z) =
        nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord v) β d y := by
    have hRead :
        nativeOrdinaryLabelledRetainedRead c L T a read β d (fun i => y i + z) =
          nativeOrdinaryLabelledRetainedRead c L T a read β d y := by
      rw [nativeSquareQuarticRetainedJetRead_eq_mul c L T a h,
        nativeSquareQuarticRetainedJetRead_eq_mul c L T a h]
      exact congrArg (_ * ·) (selectedOrdinaryQuarticRetainedRead_translate c L T a β y z)
    apply mul_left_cancel₀ (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hL.ne'))
    simpa only [read, quarticLogReadout_coord c L h, v, nativeOrdinaryLabelledRetainedRead,
      LinearMap.smul_apply, smul_eq_mul] using hRead
  have hArea := nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a v β ds μ hShift
  dsimp only [read]
  simp_rw [quarticLogReadout_coord c L h, LinearMap.smul_apply, smul_eq_mul]
  rw [coord_nativeSuccessorPairedJetWord, hArea, mul_left_comm]
  congr 1
  obtain ⟨hm,K,hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord v) β d
  have hInt : μ.Integrable (fun x : Quartic =>
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord v) β d (x ∘ Sum.inl)) :=
    Integrable.of_bound
      (hm.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i))).aestronglyMeasurable
      K (Eventually.of_forall fun x => hK (x ∘ Sum.inl))
  simpa only [v, d, nativeOrdinaryLabelledRetainedRead, LinearMap.smul_apply, smul_eq_mul] using
    (referenceUV_pair_const_mul μ _ hInt ((L : ℂ)^6)).symm

private theorem norm_quarticDirectionProduct_le (T : ℝ) (hT : 0 < T)
    (b : Bool) (ds : List (Fin 2)) :
    ‖(ds.map (fun j => referenceDensityTorusRawFourierPhase T (0,0)
      (let z : ℝ × ℝ := ![(1,0),(0,1)] j; if b then z else -z))).prod‖ ≤
      (Real.pi/T)^ds.length := by
  induction ds with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    fin_cases j <;> cases b <;>
      simp [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
        referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
        Real.norm_eq_abs, abs_of_pos hT] <;>
      (ring_nf; exact le_rfl)

/-- Each previously differentiated quartic row has zero constant Taylor
coefficient. Its actual masked quartic probe costs one inverse period
in the same pretrim norm, uniformly in derivative order on the fine mesh. -/
theorem nativeSquareQuarticPairedJet_le_pretrim
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hMode : ∀ w : ℤˣ, irEquiv (packet7InitialRadius D) L (⟨(0,0),h⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    (β : Fin 4 → Bool × Bool) (ds : Fin 4 → List (Fin 2))
    (hOrder : 0 < ordinaryJetOrder ds) (μ : VectorMeasure Quartic ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    ‖packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β ds μ))‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc^2 * (2*Real.pi/(T*r*ρ^4))) *
        ordinaryJetMass T κ ρ (r/2) r ds μ := by
  intro c T Q a
  let B := ContinuousLinearMap.mul ℝ ℂ
  let s := r/2
  let A := Real.pi/T
  let n := ordinaryJetOrder ds
  let read := packet7C3QuarticLogReadout c L
  let d (i : Fin 4) := (ds i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let M i := ((d i).map (fun x => referenceDensityTorusRawFourierPhase T (0,0)
    (if (β i).2 then x else -x))).prod
  let F (x : Quartic) := nativeOrdinaryLabelledRetainedRead c L T a read β d (x ∘ Sum.inl)
  have hT : 0 < T := Fact.out
  have hs : 0 < s := half_pos hr
  have hA : 0 ≤ A := div_nonneg Real.pi_pos.le hT.le
  have hM : ‖∏ i, M i‖ ≤ A^n := by
    change ‖∏ i, M i‖ ≤ A^(∑ i, (ds i).length)
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
    simpa only [M, d, List.map_map, Function.comp_def, A] using
      norm_quarticDirectionProduct_le T hT (β i).2 (ds i)
  have hPoint (x : Quartic) : ‖(T : ℂ)^2 * F x‖ ≤ Q.sqrtDisc^2 * A^n := by
    change ‖(T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read β d
      (x ∘ Sum.inl)‖ ≤ _
    rw [nativeSquareQuarticRetainedJetRead_eq_mul c L T a h, mul_left_comm,
      selectedOrdinaryQuarticRetainedRead_area D hL h β, norm_mul, norm_mul,
      packet7C3OccupiedQuarticPhase_norm, mul_one, norm_mul, norm_pow,
      Complex.norm_of_nonneg Q.sqrtDisc_pos.le]
    refine (mul_le_mul hM (mul_le_of_le_one_right (sq_nonneg _)
      (quarticLabelSign_norm_le c L h β)) (by positivity) (by positivity)).trans_eq ?_
    exact mul_comm _ _
  rw [selectedOrdinaryQuarticLogReadout_lowModeProjection c L j h hMode,
    nativeSquareQuarticPairedJet_eq_pinned c L T hL a h β ds μ,
    ← Complex.ofReal_pow, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
  simp_rw [Complex.real_smul, Complex.ofReal_pow]
  have hRead (x : Quartic) : ‖(T : ℂ)^2 * F x‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc^2 * A^n) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hPoint x)
  have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := μ) (B := B) (f := fun x => (T : ℂ)^2 * F x) (ae_of_all _ hRead)
  simp only [B, ContinuousLinearMap.opENorm_mul, mul_one] at hInt
  have hWeight : μ.variation univ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
    simpa only [lintegral_one] using lintegral_mono (μ := μ.variation)
      (fun x => referenceUV_torusSteinerWeight_one_le (r*T) κ hκ (r • x))
  have hPower : A^n ≤ (A/s)*s^n := by
    rw [show A^n = (A/s)^n*s^n by rw [← mul_pow, div_mul_cancel₀ _ hs.ne']]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (div_nonneg hA hs.le) ((div_le_one hs).mpr hFine)
        hOrder).trans_eq (pow_one _)) (pow_nonneg hs.le _)
  refine (hInt.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hPower (sq_nonneg _))) hWeight)).trans_eq ?_
  have hCoef : ENNReal.ofReal (Q.sqrtDisc^2 * (A/s*s^n)) =
      ENNReal.ofReal (Q.sqrtDisc^2 * (2*Real.pi/(T*r*ρ^4))) *
        ENNReal.ofReal (ρ^4 * (Real.sqrt s)^4 * s^n / s^2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (Real.sqrt s)^4 = ((Real.sqrt s)^2)^2 by ring, Real.sq_sqrt hs.le]
    dsimp [A, s]
    field_simp
  rw [hCoef, mul_assoc]
  rfl

/-- The native quartic probe sees only quartic rows, even in a family
with arbitrary positive field degree and derivative labels. -/
theorem nativeSquareQuarticPairedJet_eq_zero_of_degree_ne
    {f : ℕ} (hf : f ≠ 4) (c L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes c L)
    (hMode : ∀ w : ℤˣ, irEquiv c L (⟨(0,0),h⟩,w) ∈ lowShellModes c L j)
    (β : Fin f → Bool × Bool) (ds : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a β ds μ)) = 0 := by
  rw [selectedOrdinaryQuarticLogReadout_lowModeProjection c L j h hMode,
    quarticLogReadout_coord c L h, LinearMap.smul_apply, coord_nativeSuccessorPairedJetWord]
  unfold nativeSuccessorPairedJetCoord
  have hz (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
      (basis _).coord (packet7C3QuarticSupport c L (0,0) h)
        (ExteriorAlgebra.ιMulti ℂ f (fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β l) ((ds l).map ![(1,0),(0,1)])
            (x (.inl l)))) = 0 := by
    exact coord_wedge_eq_zero_of_card_ne _ _ (2 * irDim c L) (by omega)
      (by simpa only [packet7C3QuarticSupport_card] using Ne.symm hf)
  simp only [hz, VectorMeasure.integral_zero, smul_zero]

/-- The quartic contact error for a family containing both bare and
derivative-labelled quartic rows. Only the bare rows have a constant
Taylor coefficient. Their signed sum and the derivative mesh tail use
one fixed pretrim mass bound. -/
theorem nativeSquareQuarticContact_labelledFamily_error
    {I : Type*} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hMode : ∀ w : ℤˣ, irEquiv (packet7InitialRadius D) L (⟨(0,0),h⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    (pin : I → Fin 4 ⊕ Fin 0) (β : I → Fin 4 → Bool × Bool)
    (ds : I → Fin 4 → List (Fin 2))
    (μ : I → VectorMeasure Quartic ℂ) [∀ i, IsFiniteMeasure (μ i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    ∀ (u : I → Quartic → Quartic), (∀ i, Measurable (u i)) →
      (∀ i x, u i x (pin i) = 0) →
      (∀ i x k, referenceUV_toSquareTorus T (u i x k) =
        referenceUV_relativeTorusPositions T (pin i) x k) →
      (∀ i x, referenceUV_steinerLength (Finset.univ.image (r • u i x)) ≤
        referenceUV_steinerLength
          (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) (pin i) (r • x))) + 1) →
      let S i := {x : Quartic | referenceUV_liftSign
        (fun k => referenceUV_liftImageIndex T (x k - x (pin i)) (u i x k)) = 1}
      let contact i := if ordinaryJetOrder (ds i) = 0 then
        (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L (0,0) h (β i) *
          ((μ i).restrict (S i) - (μ i).restrict (S i)ᶜ) univ else 0
      let err i := packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a (β i) (ds i) (μ i))) - contact i
      let pre := nativeJetFamilyMass (fun _ : I => 4) T κ ρ (r/2) r ds μ
      pre < ⊤ → Summable (fun i => ‖err i‖) ∧
        ‖∑' i, err i‖ₑ ≤
          ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
            2 * Real.pi) / (T*r*ρ^4))) * pre := by
  intro c T Q a u hu hp hq hℓ S contact err pre hpre
  let C₀ := Q.sqrtDisc^2 * (8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) / (T*r*ρ^4))
  let C₁ := Q.sqrtDisc^2 * (2*Real.pi/(T*r*ρ^4))
  let C := Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2*Real.pi) / (T*r*ρ^4))
  have hT : 0 < T := Fact.out
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC : C = C₀ + C₁ := by dsimp [C, C₀, C₁]; ring
  have hRow (i : I) : ‖err i‖ₑ ≤ ENNReal.ofReal C * ordinaryJetMass T κ ρ (r/2) r (ds i) (μ i) := by
    by_cases hi : ordinaryJetOrder (ds i) = 0
    · have hd : ∀ l, ds i l = [] := by
        intro l
        have hle : (ds i l).length ≤ ordinaryJetOrder (ds i) :=
          Finset.single_le_sum (f := fun k => (ds i k).length)
            (fun k _ => Nat.zero_le _) (Finset.mem_univ l)
        exact List.length_eq_zero_iff.mp (by omega)
      have hds : ds i = fun _ => [] := funext hd
      have hE : ‖err i‖ₑ ≤ ENNReal.ofReal C₀ * ordinaryJetMass T κ ρ (r/2) r (ds i) (μ i) := by
        simp only [err, contact, hds]
        refine (nativeSquareQuarticContact_masked_error D hL j r κ hr hκ h hMode
          (pin i) (β i) (μ i) (u i) (hu i) (hp i) (hq i) (hℓ i)).trans_eq ?_
        have hRadius : 0 < r/2 := half_pos hr
        have hEngineering : ρ^4 * (Real.sqrt (r/2))^4 * (r/2)^0 / (r/2)^2 = ρ^4 := by
          rw [show (Real.sqrt (r/2))^4 = ((Real.sqrt (r/2))^2)^2 by ring,
            Real.sq_sqrt hRadius.le, pow_zero, mul_one, mul_div_cancel_right₀ _ (by positivity)]
        unfold ordinaryJetMass ordinaryJetOrder
        simp only [List.length_nil, Finset.sum_const_zero, hEngineering]
        rw [← mul_assoc (ENNReal.ofReal C₀) (ENNReal.ofReal (ρ^4)), ← ENNReal.ofReal_mul hC₀]
        congr 2
        dsimp only [C₀, Q, T, c]
        field_simp
      exact hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [hC]; linarith)) le_rfl)
    · have hJet := nativeSquareQuarticPairedJet_le_pretrim D hL j κ ρ r hr hκ.le hρ
        hFine h hMode (β i) (ds i) (Nat.pos_of_ne_zero hi) (μ i)
      refine (show ‖err i‖ₑ ≤ ENNReal.ofReal C₁ * ordinaryJetMass T κ ρ (r/2) r
        (ds i) (μ i) by simpa only [err, contact, hi, ite_false, sub_zero, C₁] using hJet).trans ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [hC]; linarith)) le_rfl
  have hSum : (∑' i, ‖err i‖ₑ) ≤ ENNReal.ofReal C * pre := by
    unfold pre nativeJetFamilyMass
    simp only [nativeJetMass_zeroSources]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hRow
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
      (hSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpre)).ne,
    enorm_tsum_le_tsum_enorm.trans hSum⟩

end TiltedIsing.Impl.Reference.Packet7R1
