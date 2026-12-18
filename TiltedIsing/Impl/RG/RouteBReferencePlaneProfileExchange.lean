-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
import all TiltedIsing.Impl.RG.RouteBReferenceProfileFourier

/-! # The outer finite exchange for tested scalar plane occurrences -/

public section

open Filter MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- Within a fixed allocation, the sum of the finite tested plane
measures can be taken under the neutral profile integral. Here profiles
may depend on the source colours of each occurrence. -/
theorem packet9RouteB_planeProfile_finiteExchange
    {I : Type*} [Fintype I] (D : AdaptedInfraredCutoffData) {n : ℕ}
    (ν : I → VectorMeasure (Pos 0 (n+1)) ℂ) [∀ i, IsFiniteMeasure (ν i).variation]
    (J : I → Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ)) :
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ l, p l) p
    let κ (p : Fin n → ReferenceSamplingPlane) := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    let F (i : I) (l : Fin (n+1)) := (𝓕⁻ (J i l) : 𝓢(ReferenceSamplingPlane, ℂ))
    (∑ i, ∫ᵛ x, (∫ z : ReferenceSamplingPlane, ∏ l, J i l (z + physical D (x (.inr l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν i]) =
      ∫ p : Fin n → ReferenceSamplingPlane, ∑ i, (∏ l, F i l (η p l)) *
        ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) (κ p) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν i] := by
  classical
  intro η κ F
  let P := ReferenceSamplingPlane
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T (p : Fin n → P) (x : Pos 0 (n+1)) :=
    planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) (κ p) x
  let R (i : I) (p : Fin n → P) := ∫ᵛ x, T p x ∂[B; ν i]
  let W (i : I) (p : Fin n → P) := ∏ l, F i l (η p l)
  have hpoint (l : Fin (n+1)) : Continuous (fun p : Fin n → P => η p l) := by
    refine Fin.cases ?_ (fun k => continuous_apply k) l
    exact (continuous_finsetSum Finset.univ fun k _ => continuous_apply k).neg
  have hκ (l : Fin 0 ⊕ Fin (n+1)) : Continuous (fun p : Fin n → P => κ p l) := by
    rcases l with l | l
    · exact l.elim0
    · exact hpoint l
  have hR (i : I) : Continuous (R i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact VectorMeasure.tendsto_integral_filter_of_norm_le_const (μ := ν i) (B := B)
      (f := T p)
      (Eventually.of_forall fun q => (measurable_planeRetainedTest _ _ (κ q)).aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun q => ae_of_all _ fun x => (norm_planeRetainedTest _ _ (κ q) x).le⟩
      (ae_of_all _ fun x => by
        apply Continuous.continuousAt
        unfold T planeRetainedTest
        refine continuous_finsetProd _ fun l _ => Complex.continuous_exp.comp ?_
        simp only [planeLinePairing_apply]
        have h := hκ l
        fun_prop)
  have hInt (i : I) : Integrable (fun p => W i p * R i p) := by
    have hW : Integrable (W i) := by
      simpa only [W, η, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply] using
        spectralWeight_integrable (F i 0) (F i ∘ Fin.succ)
    let C := 1 * ‖B‖ * (ν i).variation.real Set.univ
    refine (hW.norm.mul_const C).mono' (hW.aestronglyMeasurable.mul (hR i).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact VectorMeasure.norm_integral_le_of_norm_le_const
      (μ := ν i) (B := B) (C := 1) (ae_of_all _ fun x => (norm_planeRetainedTest _ _ (κ p) x).le)
  change (∑ i, _) = ∫ p, ∑ i, W i p * R i p
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  exact Finset.sum_congr rfl (fun i _ => packet9RouteB_planeProfilePairing_eq_neutralFourier D (J i) (ν i))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
