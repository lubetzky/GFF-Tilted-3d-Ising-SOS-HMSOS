-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.LabelledHistoryDifference
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import Mathlib.Tactic

/-! # Signed telescoping of a torus Wick coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The torus history difference changes one signed incoming vertex at
a time, with the same covariance and the same retained coordinates. -/
theorem nativePositionPlacedHistoryRowT_sub_eq_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (factor : ℂ) :
    let row (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
        A pick H root χ ψ dirs keepSource anchor W factor
    row U - row V =
      ∑ i, row (fun k => if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  intro row
  let T := (packet7InitialRadius D / 2) * L
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
  let μ := Measure.pi (fun _ : Fin H.1.val.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  haveI : ∀ _ : Fin H.1.val.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let out (y : Y) : Ω :=
    Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := referenceUV_wrapReanchor T anchor (out (shift p))
  have hShift : Measurable shift := nativePositionHistoryPlacement_measurable A pick H root
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (l | l)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hKeep : Measurable keep :=
    (referenceUV_wrapReanchor_measurable T anchor).comp (hOut.comp hShift)
  let u : Finset (Fin (2*t)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : t ≤ 2*t), Fin.castLE_injective _⟩
  have hu : u.card = t := by simp [u]
  let e := fun i : Fin t => Pi.basisFun ℂ (Fin (2*t)) (u.orderEmbOfFin hu i)
  have hUnit : (monomialBasis t).coord u (ExteriorAlgebra.ιMulti ℂ t e) = 1 := by
    have hWord : monomialBasis t u = ExteriorAlgebra.ιMulti ℂ t e := by
      change (Pi.basisFun ℂ (Fin (2*t))).ExteriorAlgebra u = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*t))) hu,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [← hWord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let word := nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val
    pick χ ψ dirs keepSource anchor (fun _ => 1)
  obtain ⟨hWord, C, hC⟩ := mixedRestoredWordTest_measurable_bounded
    D g j L hL A e u H.1.val H.1.property H.2.val pick χ ψ dirs keepSource anchor
    (fun _ => 1) measurable_const 1 (fun _ => norm_one.le)
  let G (p : Y × X) := factor * word (shift p)
  have hG : Measurable G := measurable_const.mul (hWord.comp hShift)
  have hRow (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :
      row W = pinnedHistoryPushforward (referenceUV_coefficientProduct W) μ G keep := by
    dsimp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow]
    congr 1
    funext p
    dsimp only [G, word, nativeMixedLabelledRestoredWordTest, nativePositionShellGeometryT, shift, out]
    rw [referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit, mul_one, mul_one]
    ac_rfl
  simp_rw [hRow]
  exact pinnedHistoryPushforward_product_sub_eq_sum U V μ G hG
    (fun _ => ‖factor‖ * C) (integrable_const _)
    (fun p => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC (shift p)) (norm_nonneg _)))
    keep hKeep

/-- The torus coefficient of one retained subset inherits the signed
vertex telescope before its outgoing trim is applied. -/
theorem NativePositionRetainedSubset.coefficientT_sub_eq_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    let row (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource W inputScale orderFactor
    row U - row V = ∑ i, row (fun k => if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  intro row
  dsimp only [row, NativePositionRetainedSubset.coefficient]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  exact nativePositionPlacedHistoryRowT_sub_eq_sum D g j hL _ _ H root _ _ dirs keepSource _ U V _

end TiltedIsing.Impl.Reference.Packet7R1
