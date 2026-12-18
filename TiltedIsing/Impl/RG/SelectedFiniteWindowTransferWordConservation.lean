-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferJet
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing

/-! # Transfer conservation of Haar-restored receiving words -/

public section

open MeasureTheory
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem restoredTransferTest_eq_zero {f m : ℕ} (T : ℝ) [Fact (0 < T)]
    (hf : Even f)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (F : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ x k, F (fun l => x l + referenceUV_imageDisplacement T (k l)) =
      referenceUV_liftSign k * F x)
    (z : ℝ × ℝ) (phase : ℂ) (hne : phase ≠ 1)
    (hTranslate : ∀ x, F (fun l => x l + z) = phase * F x) :
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = 0 := by
  classical
  have hSign (k : Fin f ⊕ Fin m → ℤ × ℤ) : (referenceUV_liftSign k)^2 = 1 := by
    simp only [referenceUV_liftSign, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
  have hPeriod (x : (Fin f ⊕ Fin m) → ℝ × ℝ) (k : ℤ × ℤ) :
      F (fun l => x l + referenceUV_imageDisplacement T k) = F x := by
    rw [hImage x (fun _ => k)]
    obtain ⟨d, hd⟩ := hf
    have hs : referenceDensityTorusImageSign k ^ f = 1 := by
      rw [hd, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
    simpa only [referenceUV_liftSign, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hs, one_mul]
  let Q := ReferenceUVSquareTorus T
  let b := referenceUV_toSquareTorus T z
  let H (y : (Fin f ⊕ Fin m) → ℝ × ℝ) (v : Q) :=
    F (fun l => y l + referenceUV_squareCellLift T v)
  have hShift (y : (Fin f ⊕ Fin m) → ℝ × ℝ) (v : Q) : H y (v + b) = phase * H y v := by
    let x := referenceUV_squareCellLift T v + z
    let y' := referenceUV_squareCellLift T (v+b)
    have hq : referenceUV_toSquareTorus T y' = referenceUV_toSquareTorus T x := by
      rw [show referenceUV_toSquareTorus T y' = v + b from referenceUV_squareCellLift_quotient T _]
      change v + b = referenceUV_toSquareTorus T (referenceUV_squareCellLift T v) + b
      rw [referenceUV_squareCellLift_quotient]
    have hEq := referenceUV_add_image_of_quotient_eq T x y' hq
    have hfun : (fun l => y l + y') =
        fun l => (y l + x) + referenceUV_imageDisplacement T (referenceUV_liftImageIndex T x y') := by
      funext l
      exact (congrArg (fun a => y l + a) hEq).trans (add_assoc _ _ _).symm
    change F (fun l => y l + y') = phase * H y v
    rw [hfun, hPeriod]
    change F (fun l => y l + (referenceUV_squareCellLift T v + z)) = _
    simp only [← add_assoc, hTranslate, H]
  let : (volume : Measure Q).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle T)).prod (volume : Measure (AddCircle T))).IsAddRightInvariant
    infer_instance
  have hZero (y : (Fin f ⊕ Fin m) → ℝ × ℝ) : (∫ v : Q, H y v) = 0 := by
    have h := integral_add_right_eq_self (μ := (volume : Measure Q)) (H y) b
    simp_rw [hShift, integral_const_mul] at h
    exact (mul_eq_zero.mp (show (phase - 1) * (∫ v : Q, H y v) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  rw [referenceUV_restoreCoefficient_complexPair T U F hF B hB]
  have hVal (y : (Fin f ⊕ Fin m) → ℝ × ℝ) (v : Q) :
      F (referenceUV_restoreLift T (v,y)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages T (v,y)) = H y v := by
    let k := referenceUV_restoreLiftImages T (v,y)
    have he : referenceUV_restoreLift T (v,y) =
        fun l => y l + referenceUV_squareCellLift T v + referenceUV_imageDisplacement T (k l) :=
      funext (referenceUV_restoreLift_apply_eq_add_image T (v,y))
    rw [he, hImage, mul_right_comm, ← pow_two, hSign, one_mul]
  have hInner (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      (∫ v : Q, F (referenceUV_restoreLift T (v,y)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages T (v,y))) = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall (hVal y))).trans (hZero y)
  calc
    _ = ∫ᵛ y, (0 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; U] :=
      congrArg (fun J : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ =>
        ∫ᵛ y, J y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) (funext hInner)
    _ = 0 := VectorMeasure.integral_zero

/-- Haar restoration kills a receiving coordinate whose translation
character disagrees with the product of the ordered source transfers. -/
theorem finiteWindowTransferWord_coord_eq_zero_of_nonconserving
    (w : Window) {f m : ℕ} (hf : Even f)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    (∃ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) ≠
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (basis _).coord u (finiteWindowTransferWord w β dirs q U) = 0 := by
  classical
  intro c T ⟨z, hz⟩
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let d (l : Fin f) : List (ℝ × ℝ) := (dirs l).map ![(1,0),(0,1)]
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let R (y : X) := nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β d (y ∘ Sum.inl)
  let F (y : X) := R y * ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  let P := ∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l
  let S := ∏ l, finiteWindowTransferCharacter T z (q l)
  have hS : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => Complex.exp_ne_zero _
  have hPhase : P / S ≠ 1 := by
    intro h
    exact hz ((div_eq_iff hS).mp h |>.trans (one_mul _))
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u β d q
  rw [finiteWindowTransferWord_coord]
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = 0
  refine restoredTransferTest_eq_zero T hf U F hF B hB
    (FiniteWindow.transferTest_image c w.L T hT a u β d q) z (P/S) hPhase ?_
  intro y
  have hr := nativeOrdinaryLabelledRetainedRead_coord_translate c w.L T a u f β d (y ∘ Sum.inl) z
  change R (fun l => y l + z) = P * R y at hr
  simp only [F, hr, FiniteWindow.inverse_transferCharacter_add, Finset.prod_mul_distrib]
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  let Gy := ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  let Gz := ∏ l, (finiteWindowTransferCharacter T z (q l))⁻¹
  change (P * R y) * (Gy * Gz) = (P * Gz) * (R y * Gy)
  rw [mul_comm Gy Gz, mul_mul_mul_comm]

/-- The masked vertex sum holds on a nonconserving coordinate at
every depth. Both the actual amplitude jet and each restored word
vanish there, including when the ordered slots carry zero transfer. -/
theorem finiteWindow_preparedTransferWord_hasSum_of_nonconserving
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (q : Fin m → ℤ × ℤ) (σ : Fin n → Fin m) (j : ℕ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : ∀ l ∈ u, InPhiBlock l)
    {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (d : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin n) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let F (t : Fin m → ℂ) := (basis _).coord u
      (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e =>
          t i * if e.2.1.val - e.1.val = q i then A i e else 0) j))))
    (∃ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) ≠
      ∏ l, finiteWindowTransferCharacter T z (q (σ l))) →
    HasSum (fun i => (basis _).coord u
      (Q (finiteWindowTransferWord w (β i) (d i) (q ∘ σ) (U i))))
      (iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1)) := by
  intro c T Q F ht
  obtain ⟨x, hx⟩ := ht
  have hJet : iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) = 0 := by
    by_contra h
    exact hx (finiteWindow_preparedCoordinateJet_transfer w g J A q σ j T x hModes u hu h)
  rw [hJet]
  refine hasSum_zero.congr_fun fun i => ?_
  let W := finiteWindowTransferWord w (β i) (d i) (q ∘ σ) (U i)
  have hWord : (basis _).coord u W = 0 :=
    finiteWindowTransferWord_coord_eq_zero_of_nonconserving w (hf i) (β i) (d i)
      (q ∘ σ) (U i) u ⟨x, hx⟩
  change (basis _).repr (torus _ W) u = 0
  rw [repr_torus]
  change _ * (basis _).coord u W = 0
  rw [hWord, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
