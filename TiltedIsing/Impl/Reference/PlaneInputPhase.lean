-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLineSpectrum
public import TiltedIsing.Impl.Reference.PlaneHistoryReadout
import Mathlib.Tactic

/-! # Phases of the retained legs and of the incoming legs of a placed plane word

Step (b3) of the plane readout, piece 2.  The Fourier test of the retained legs, its behaviour
under the vertex translations and under reanchoring, and the factorization over the vertices of
the total phase carried by the incoming blocks `y`: the Wick lines contribute the phases of the
routed momenta (black end `+`, white end `-`), the retained legs the phases of their plane
momenta.  The factorization is the input of `referenceUV_coefficientProduct_pair`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ} (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The Fourier test of the retained legs and retained sources with plane momenta `κ`. -/
@[expose] noncomputable def planeRetainedTest (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (x : (Fin t ⊕ Fin m) → ℝ × ℝ) : ℂ :=
  ∏ k, Complex.exp (planeLinePairing P hs (κ k) (x k))

theorem measurable_planeRetainedTest (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) :
    Measurable (planeRetainedTest P hs κ) := by
  unfold planeRetainedTest
  apply Finset.measurable_prod
  intro k _
  apply Continuous.measurable
  simp only [planeLinePairing_apply]
  fun_prop

theorem norm_planeRetainedTest (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (x : (Fin t ⊕ Fin m) → ℝ × ℝ) : ‖planeRetainedTest P hs κ x‖ = 1 := by
  unfold planeRetainedTest
  rw [norm_prod]
  exact Finset.prod_eq_one fun k _ => norm_exp_planeLinePairing P hs _ _

/-- Reanchoring does not change the Fourier test of a neutral family of momenta. -/
theorem planeRetainedTest_reanchor (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (hκ : ∑ k, κ k = 0) (anchor : Fin t ⊕ Fin m) (x : (Fin t ⊕ Fin m) → ℝ × ℝ) :
    planeRetainedTest P hs κ (referenceUV_reanchor anchor x) = planeRetainedTest P hs κ x := by
  unfold planeRetainedTest referenceUV_reanchor
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  simp only [map_sub, Finset.sum_sub_distrib]
  have h : ∑ k, planeLinePairing P hs (κ k) (x anchor) = 0 := by
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hκ]
    simp
  rw [h, sub_zero]

/-- The vertex at which a retained leg or retained source sits. -/
@[expose] def retainedVertex (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) : Fin t ⊕ Fin m → Fin (r + 1) :=
  Sum.elim (fun i => (pick (.inr (.inr i))).1) (fun l => (keepSource l).1)

/-- The total retained momentum at each vertex. -/
@[expose] noncomputable def retainedCharge (v : Fin t ⊕ Fin m → Fin (r + 1))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (u : Fin (r + 1)) : ReferenceSamplingPlane :=
  ∑ k, if v k = u then κ k else 0

theorem retainedCharge_sum (v : Fin t ⊕ Fin m → Fin (r + 1))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) :
    ∑ u, retainedCharge v κ u = ∑ k, κ k := by
  unfold retainedCharge
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Translating the vertex blocks multiplies the retained test by the center phase of the
retained charges. -/
theorem planeRetainedTest_placement (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (root : Fin (r + 1)) (y : PlacedBlocks f src)
    (Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ) :
    planeRetainedTest P hs κ (placedRetained pick keepSource (nativePositionVertexPlacement root y Z)) =
      planeRetainedTest P hs κ (placedRetained pick keepSource y) *
        Complex.exp (∑ u, planeLinePairing P hs (retainedCharge (retainedVertex pick keepSource) κ u)
          (extendTranslation root Z u)) := by
  have hpt : ∀ k, placedRetained pick keepSource (nativePositionVertexPlacement root y Z) k =
      placedRetained pick keepSource y k +
        extendTranslation root Z (retainedVertex pick keepSource k) := by
    intro k
    cases k <;> rfl
  unfold planeRetainedTest
  simp_rw [hpt, map_add, Complex.exp_add]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  refine congrArg _ (congrArg _ ?_)
  unfold retainedCharge
  have hu : ∀ u, planeLinePairing P hs (∑ k, if retainedVertex pick keepSource k = u then κ k else 0)
      (extendTranslation root Z u) = ∑ k, if retainedVertex pick keepSource k = u then
        planeLinePairing P hs (κ k) (extendTranslation root Z u) else 0 := by
    intro u
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [hu]
  rw [Finset.sum_comm (f := fun (u : Fin (r + 1)) (k : Fin t ⊕ Fin m) => if retainedVertex pick keepSource k = u then
    planeLinePairing P hs (κ k) (extendTranslation root Z u) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (retainedVertex pick keepSource k)]
  · simp
  · intro u _ hu'
    simp [Ne.symm hu']
  · simp

/-- The plane momentum carried by slot `l` of the incoming block `v`, when the Wick line `e`
carries the momentum `mm e` (black end `+`, white end `-`) and the retained legs and sources carry
`κ`.  The slot is the occurrence `pick.symm ⟨v, l⟩`: black occurrence `i` is the black end of line
`σ.symm i`. -/
@[expose] noncomputable def planeLegMomentum (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (v : Fin (r + 1)) : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane
  | .inl l => Sum.elim (fun i => mm (σ.symm i)) (Sum.elim (fun e => -mm e) (fun a => κ (.inl a)))
      (pick.symm ⟨v, l⟩)
  | .inr l => ∑ j : Fin m, if keepSource j = ⟨v, l⟩ then κ (.inr j) else 0

/-- The phase of one incoming block against the momenta of its slots. -/
@[expose] noncomputable def planeLeafPhase {v : Fin (r + 1)}
    (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane)
    (y : (Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) : ℂ :=
  ∏ l, Complex.exp (planeLinePairing P hs (μ l) (y l))

theorem measurable_planeLeafPhase {v : Fin (r + 1)}
    (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane) :
    Measurable (planeLeafPhase P hs μ) := by
  unfold planeLeafPhase
  apply Finset.measurable_prod
  intro l _
  apply Continuous.measurable
  simp only [planeLinePairing_apply]
  fun_prop

theorem norm_planeLeafPhase {v : Fin (r + 1)}
    (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane)
    (y : (Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) : ‖planeLeafPhase P hs μ y‖ = 1 := by
  unfold planeLeafPhase
  rw [norm_prod]
  exact Finset.prod_eq_one fun l _ => norm_exp_planeLinePairing P hs _ _

/-- The readout of an incoming block at the slot momenta `μ`: the integral of the phase against the
block's coefficient measure. -/
@[expose] noncomputable def planeLeafReadout {v : Fin (r + 1)}
    (U : VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane) : ℂ :=
  ∫ᵛ y, planeLeafPhase P hs μ y ∂[ContinuousLinearMap.mul ℝ ℂ; U]

/-- The phases of the Wick lines and of the retained legs, as functions of the incoming blocks, are
the product over the blocks of the phases of their slots. -/
theorem planeTotalPhase_eq (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (y : PlacedBlocks f src) :
    (∏ e : Fin q, Complex.exp (planeLinePairing P hs (mm e)
        (placedBlack pick y (σ e) - placedWhite pick y e))) *
      planeRetainedTest P hs κ (placedRetained pick keepSource y) =
    ∏ v, planeLeafPhase P hs (planeLegMomentum pick keepSource σ mm κ v) (y v) := by
  have hsplit : ∀ v, planeLeafPhase P hs (planeLegMomentum pick keepSource σ mm κ v) (y v) =
      (∏ l : Fin (f v), Complex.exp (planeLinePairing P hs
          (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (y v (.inl l)))) *
        ∏ l : Fin (src v), Complex.exp (planeLinePairing P hs
          (planeLegMomentum pick keepSource σ mm κ v (.inr l)) (y v (.inr l))) := by
    intro v
    unfold planeLeafPhase
    rw [Fintype.prod_sum_type]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have hF : (∏ v, ∏ l : Fin (f v), Complex.exp (planeLinePairing P hs
        (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (y v (.inl l)))) =
      (∏ e : Fin q, Complex.exp (planeLinePairing P hs (mm e) (placedBlack pick y (σ e)))) *
        (∏ e : Fin q, Complex.exp (-planeLinePairing P hs (mm e) (placedWhite pick y e))) *
        ∏ a : Fin t, Complex.exp (planeLinePairing P hs (κ (.inl a))
          (y (pick (.inr (.inr a))).1 (.inl (pick (.inr (.inr a))).2))) := by
    rw [← Fintype.prod_sigma' (fun v (l : Fin (f v)) => Complex.exp (planeLinePairing P hs
        (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (y v (.inl l))))]
    rw [← pick.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have heta : ∀ x, pick.symm ⟨(pick x).1, (pick x).2⟩ = x := fun x => pick.symm_apply_apply x
    simp only [planeLegMomentum, heta, Sum.elim_inl, Sum.elim_inr, map_neg]
    rw [← mul_assoc]
    congr 1
    congr 1
    rw [← Equiv.prod_comp σ (fun i => Complex.exp (planeLinePairing P hs (mm (σ.symm i))
      (y (pick (.inl i)).1 (.inl (pick (.inl i)).2))))]
    simp [placedBlack]
  have hS : (∏ v, ∏ l : Fin (src v), Complex.exp (planeLinePairing P hs
        (planeLegMomentum pick keepSource σ mm κ v (.inr l)) (y v (.inr l)))) =
      ∏ j : Fin m, Complex.exp (planeLinePairing P hs (κ (.inr j))
        (y (keepSource j).1 (.inr (keepSource j).2))) := by
    rw [← Fintype.prod_sigma' (fun v (l : Fin (src v)) => Complex.exp (planeLinePairing P hs
        (planeLegMomentum pick keepSource σ mm κ v (.inr l)) (y v (.inr l))))]
    simp only [planeLegMomentum]
    have hj : ∀ (z : Σ v, Fin (src v)), Complex.exp (planeLinePairing P hs
        (∑ j : Fin m, if keepSource j = z then κ (.inr j) else 0) (y z.1 (.inr z.2))) =
        ∏ j : Fin m, if keepSource j = z then Complex.exp (planeLinePairing P hs (κ (.inr j))
          (y z.1 (.inr z.2))) else 1 := by
      intro z
      rw [map_sum, AddMonoidHom.finsetSum_apply, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hj]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_single (keepSource j)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [hF, hS]
  unfold planeRetainedTest
  rw [Fintype.prod_sum_type]
  simp only [placedRetained, Sum.elim_inl, Sum.elim_inr]
  have hline : (∏ e : Fin q, Complex.exp (planeLinePairing P hs (mm e)
        (placedBlack pick y (σ e) - placedWhite pick y e))) =
      (∏ e : Fin q, Complex.exp (planeLinePairing P hs (mm e) (placedBlack pick y (σ e)))) *
        (∏ e : Fin q, Complex.exp (-planeLinePairing P hs (mm e) (placedWhite pick y e))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [map_sub, sub_eq_add_neg, Complex.exp_add]
  rw [hline]
  ring

end

end TiltedIsing.Impl.Reference.Packet7R1
