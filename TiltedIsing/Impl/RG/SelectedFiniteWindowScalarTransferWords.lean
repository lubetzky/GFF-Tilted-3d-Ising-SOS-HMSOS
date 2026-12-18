-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTupleSum
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import Mathlib.Tactic

/-! # The scalar shape test in the transfer-tested Grassmann word units -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem wardPeriodicMode_scale (s L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ)
    (hs : 0 < s) (hL : 0 < L) :
    dot (packet7C3WardPeriodicMode (s*L) k) x =
      dot (packet7C3WardPeriodicMode L k) (s⁻¹ • x) := by
  simp only [dot, packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [hs.ne', hL.ne']

/-- The normalized scalar shape read is the signed cumulant of the
transfer-tested receiving words. The exterior area normalization
appears once for each ordered mark, including a two-mark vertex. -/
theorem finiteWindowScalarModeShapeRead_eq_transferWords
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let tr (i : Fin (d.r+1)) (l : Fin (d.sources i)) :=
      if d.sourceSlots.symm ⟨i,l⟩ = 0 then q else -q
    let V := selectedPlaneVertexInput d U col
    finiteWindowScalarModeShapeRead w g j d U col q =
      selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
          (((w.L : ℂ)⁻¹ ^ (d.sources i)) •
            finiteWindowTransferWord w (fun l => (d.legs i l).1)
              (fun l => selectedPlaneDirections (d.legs i l)) (tr i) (V i)))))) := by
  classical
  intro c T C tr V
  let s := c/2
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let J (i : Fin (d.r+1)) (l : Fin (d.sources i)) (x : ℝ × ℝ) :=
    (finiteWindowTransferCharacter T x (tr i l))⁻¹
  let F (l : Fin 2) (x : ℝ × ℝ) := (w.L : ℂ)⁻¹ * Complex.exp (Complex.I *
    (dot (if l = 0 then packet7C3WardPeriodicMode w.L q else
      -packet7C3WardPeriodicMode w.L q) (s⁻¹ • x) : ℂ))
  have hF (i : Fin (d.r+1)) (l : Fin (d.sources i)) (x : ℝ × ℝ) :
      F (d.sourceSlots.symm ⟨i,l⟩) x = (w.L : ℂ)⁻¹ * J i l x := by
    simp only [F, J, finiteWindowTransferCharacter_inv_eq_fourier]
    change _ = (w.L : ℂ)⁻¹ * Complex.exp (Complex.I * (dot
      (packet7C3WardPeriodicMode (s*w.L) (tr i l)) x : ℂ))
    rw [wardPeriodicMode_scale s w.L _ x (packet7InitialRadius_half_pos w.D) w.pos]
    by_cases hl : d.sourceSlots.symm ⟨i,l⟩ = 0
    · simp only [tr, hl, ite_true]
    · simp only [tr, hl, ite_false]
      have hneg : packet7C3WardPeriodicMode w.L (-q) = -packet7C3WardPeriodicMode w.L q := by
        apply Prod.ext <;>
          simp [packet7C3WardPeriodicMode, smul_eq_mul]
      rw [hneg]
  let G (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
    ∏ l, F (d.sourceSlots.symm ⟨i,l⟩) (y (.inr l))
  let W i (y : Pos (d.fields i) (d.sources i)) :=
    ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
        ((selectedPlaneDirections (d.legs i l)).map ![(1,0),(0,1)]) (y (.inl l)))
  let Q i := ∑ u : Finset (Fin (4*irDim c w.L)),
    (∫ᵛ y, G i y * (basis _).coord u (W i y)
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V i)]) • basis _ u
  have hQ (i : Fin (d.r+1)) :
      Q i = ((w.L : ℂ)⁻¹ ^ (d.sources i)) •
        finiteWindowTransferWord w (fun l => (d.legs i l).1)
          (fun l => selectedPlaneDirections (d.legs i l)) (tr i) (V i) := by
    apply (basis _).repr.injective
    ext u
    change (basis _).coord u (Q i) = (basis _).coord u
      (((w.L : ℂ)⁻¹ ^ (d.sources i)) • finiteWindowTransferWord w (fun l => (d.legs i l).1)
        (fun l => selectedPlaneDirections (d.legs i l)) (tr i) (V i))
    rw [map_smul, smul_eq_mul, finiteWindowTransferWord_coord]
    have hRead : (basis _).coord u (Q i) =
        ∫ᵛ y, G i y * (basis _).coord u (W i y)
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V i)] := by
      simp only [Q, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hRead, ← referenceTorus_vectorIntegral_const_mul]
    apply VectorMeasure.integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [G, hF, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nativeOrdinaryLabelledRetainedRead]
    change (((w.L : ℂ)⁻¹ ^ (d.sources i)) * (∏ l, J i l (y (.inr l)))) *
      (basis _).coord u (W i y) =
      ((w.L : ℂ)⁻¹ ^ (d.sources i)) * ((basis _).coord u (W i y) * ∏ l, J i l (y (.inr l)))
    ac_rfl
  change selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) = _
  simp_rw [hQ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
