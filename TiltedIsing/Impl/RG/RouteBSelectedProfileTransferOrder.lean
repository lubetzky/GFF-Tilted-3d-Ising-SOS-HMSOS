-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedFlatTransferOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOrderConservation
import TiltedIsing.Impl.RG.FiniteWindowModeSum

/-! # Testing each two-mark logarithmic order by opposite transfers -/

public section

open scoped SchwartzMap
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem mixedDerivative_eq_weightedOppositeTransfers
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (Fin 2 → ι → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F 0) (tr : ι → ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (u : Fin 2 → ℤ × ℤ → ℂ)
    (hS : ∀ q ∉ S, u 0 q * u 1 (-q) = 0)
    (hNeutral : ∀ r : Fin 2 → ι, tr (r 0) + tr (r 1) ≠ 0 →
      gmt20MixedDerivative (fun t => F (fun i e => if e = r i then t i else 0)) = 0) :
    gmt20MixedDerivative (fun t => F (fun i e => t i * u i (tr e))) =
      ∑ q ∈ S, (u 0 q * u 1 (-q)) *
        gmt20MixedDerivative (fun t => F (fun i e =>
          t i * if tr e = (if i = 0 then q else -q) then 1 else 0)) := by
  let a (i : Fin 2) (e : ι) := u i (tr e)
  let b (q : ℤ × ℤ) (i : Fin 2) (e : ι) : ℂ :=
    if tr e = (if i = 0 then q else -q) then 1 else 0
  change gmt20MixedDerivative (fun t => F (fun i e => t i * a i e)) =
    ∑ q ∈ S, (u 0 q * u 1 (-q)) * gmt20MixedDerivative (fun t => F (fun i e => t i * b q i e))
  let M (r : Fin 2 → ι) :=
    gmt20MixedDerivative (fun t => F (fun i e => if e = r i then t i else 0))
  have hExpand (v : Fin 2 → ι → ℂ) :
      gmt20MixedDerivative (fun t => F (fun i e => t i * v i e)) =
        ∑ r : Fin 2 → ι, (v 0 (r 0) * v 1 (r 1)) * M r := by
    rw [gmt20MixedDerivative_modeAmplitude_sum F v hF]
    apply Finset.sum_congr rfl
    intro r _
    let E : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ι → ℂ) :=
      ({ toFun := fun t i e => if e = r i then t i else 0
         map_add' := by intro x y; ext i e; by_cases he : e = r i <;> simp [he]
         map_smul' := by intro z x; ext i e; by_cases he : e = r i <;> simp [he] } :
        (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ι → ℂ)).toContinuousLinearMap
    have hE : AnalyticAt ℂ (fun t => F (E t)) 0 :=
      ((map_zero E).symm ▸ hF).comp (E.analyticAt 0)
    have hRestrict (t : Fin 2 → ℂ) :
        (fun i e => if e = r i then t i * v i e else 0) =
          E (fun i => t i * v i (r i)) := by
      funext i e
      change (if e = r i then t i * v i e else 0) =
        (if e = r i then t i * v i (r i) else 0)
      by_cases he : e = r i <;> simp [he]
    simp_rw [hRestrict]
    rw [mixedDerivative_scaleSlots _ _ hE, Fin.prod_univ_two]
    rfl
  simp_rw [hExpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : tr (r 0) + tr (r 1) = 0
  · have hOpp : tr (r 1) = -tr (r 0) := eq_neg_of_add_eq_zero_right h
    have hTerm (q : ℤ × ℤ) :
        (u 0 q * u 1 (-q)) * ((b q 0 (r 0) * b q 1 (r 1)) * M r) =
          if q = tr (r 0) then (u 0 q * u 1 (-q)) * M r else 0 := by
      by_cases hq : q = tr (r 0)
      · simp [b, hq, hOpp]
      · simp [b, hq, Ne.symm hq]
    simp_rw [hTerm]
    rw [Finset.sum_ite_eq']
    by_cases hs : tr (r 0) ∈ S
    · simp [a, hOpp, hs]
    · simp [a, hOpp, hs, hS _ hs]
  · have hz : M r = 0 :=
      hNeutral r h
    simp [hz]

/-- The two independent profile factors weight the same connected order
of the flat probe at each opposite-transfer pair. -/
theorem routeB_windowLogOrder_eq_weightedOppositeTransfers_of_profileSamples
    (w : Window) (g : ℝ) (J K : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j n : ℕ) (hj : j < jointStop w)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w))
    (S : Finset (ℤ × ℤ)) (u : Fin 2 → ℤ × ℤ → ℂ)
    (hS : ∀ q ∉ S, u 0 q * u 1 (-q) = 0) :
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    (∀ i (e : PilotEntry w),
      packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
        u i (tr e) * packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val) →
    gmt20MixedDerivative (routeBWindowShellLogOrder w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j n) =
      ∑ q ∈ S, (u 0 q * u 1 (-q)) *
        gmt20MixedDerivative (finiteWindowScalarLogOrder w g K
          (fun i e => if tr e = (if i = 0 then q else -q) then 1 else 0) j n) := by
  classical
  intro tr hSamples
  let a (i : Fin 2) (e : PilotEntry w) := u i (tr e)
  rw [← routeB_finiteWindowScalarLogOrder_allModes w g J j n]
  have hLog : finiteWindowScalarLogOrder w g J (fun _ _ => 1) j n =
      finiteWindowScalarLogOrder w g K a j n := by
    funext t
    have h := packet9PilotAmplitudeHistory_eq_of_profileSamples w g J K a
      (fun i _ => t i) hSamples j
    simp only [finiteWindowScalarLogOrder, mul_one, h]
  rw [hLog]
  let F := scalarOrderRead w g K j n
  have hNeutral (r : Fin 2 → PilotEntry w) (hr : tr (r 0) + tr (r 1) ≠ 0) :
      gmt20MixedDerivative (fun t => F (fun i e => if e = r i then t i else 0)) = 0 :=
    scalarLogOrder_modePair_eq_zero_of_nonconserving w g K j n hj hreg hModes r hr
  exact mixedDerivative_eq_weightedOppositeTransfers F
    (scalarOrderRead_analyticAt w g K j n hj hreg) tr S u hS hNeutral

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
