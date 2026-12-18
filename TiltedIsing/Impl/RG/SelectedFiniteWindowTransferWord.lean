-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowVertexRead
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor

/-! # The Grassmann receiving word tested at specified source transfers -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The restored receiving word for a single ordered source transfer
in each marked slot. The Fourier characters have unit modulus. Fourier
profile amplitudes are applied separately to the slots. -/
@[expose] noncomputable def finiteWindowTransferWord
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    Alg (irDim (packet7InitialRadius w.D) w.L) :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  ∑ u : Finset (Fin (4*irDim c w.L)),
    (∫ᵛ y, (nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
      (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) • basis _ u

/-- The ordered coordinate of the transfer-tested word is its signed
restored integral. -/
theorem finiteWindowTransferWord_coord
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    (basis _).coord u (finiteWindowTransferWord w β dirs q U) =
      ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
        (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  classical
  intro c T a
  simp only [finiteWindowTransferWord, map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, c, T, a]

/-- The signed sum of pinned input measures reconstructs the tested
Grassmann coordinate, with the same test on every incoming row. -/
theorem finiteWindowTransferWord_coord_hasSum_of_setwise
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ)
    {I : Type*} [Countable I] (rows : I → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (rows i).variation] [IsFiniteMeasure U.variation]
    (hMass : (∑' i, (rows i).variation Set.univ) ≠ ⊤)
    (hRows : ∀ E, MeasurableSet E → HasSum (fun i => rows i E) (U E))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    HasSum (fun i => (basis _).coord u (finiteWindowTransferWord w β dirs q (rows i)))
      ((basis _).coord u (finiteWindowTransferWord w β dirs q U)) := by
  classical
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
      (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  obtain ⟨hF, B, hBound⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u β
    (fun l => (dirs l).map ![(1,0),(0,1)]) q
  simp_rw [finiteWindowTransferWord_coord]
  exact receivingWord_hasSum_restoredIntegral_of_setwise T rows U hMass hRows F hF hBound

/-- Testing a transferred word on a conserving coordinate reduces
Haar restoration to one area times the pinned integral, with the
field image sign included in the restoration. -/
theorem finiteWindowTransferWord_coord_eq_area_mul_pinned
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (basis _).coord u (finiteWindowTransferWord w β dirs q U) =
      (T : ℂ)^2 * ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
        (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro c T a h
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let d (l : Fin f) : List (ℝ × ℝ) := (dirs l).map ![(1,0),(0,1)]
  let F (y : X) := nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β d
    (y ∘ Sum.inl) * ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u β d q
  have hI : U.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [finiteWindowTransferWord_coord]
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) =
    (T : ℂ)^2 * ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  rw [referenceUV_restoreCoefficient_complexPair T U F hF B hB]
  have hVal (y : X) (v : ReferenceUVSquareTorus T) :
      F (referenceUV_restoreLift T (v,y)) * referenceUV_liftSign
        (referenceUV_restoreLiftImages T (v,y)) = F y := by
    let k := referenceUV_restoreLiftImages T (v,y)
    let z := referenceUV_squareCellLift T v
    have he : referenceUV_restoreLift T (v,y) =
        fun l => y l + z + referenceUV_imageDisplacement T (k l) :=
      funext (referenceUV_restoreLift_apply_eq_add_image T (v,y))
    have hm := FiniteWindow.transferTest_image c w.L T hT a u β d q (fun l => y l + z) k
    have ht := finiteWindowTransferTest_translate c w.L T a u β d q y z (h z)
    change F (fun l => y l + z + referenceUV_imageDisplacement T (k l)) =
      referenceUV_liftSign k * F (fun l => y l + z) at hm
    change F (fun l => y l + z) = F y at ht
    change F (referenceUV_restoreLift T (v,y)) * referenceUV_liftSign k = F y
    rw [he, hm, ht, mul_right_comm, ← pow_two]
    have hSign : (referenceUV_liftSign k)^2 = 1 := by
      simp only [referenceUV_liftSign, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    rw [hSign, one_mul]
  have hArea (y : X) : (∫ _ : ReferenceUVSquareTorus T, F y) = (T : ℂ)^2 * F y := by
    simp only [integral_const, measureReal_def, referenceUV_squareTorus_haarArea T hT,
      ENNReal.toReal_ofReal (sq_nonneg T), Complex.real_smul, Complex.ofReal_pow]
  simp_rw [hVal, hArea]
  exact vectorIntegral_const_mul U ((T : ℂ)^2) F hF hI

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
