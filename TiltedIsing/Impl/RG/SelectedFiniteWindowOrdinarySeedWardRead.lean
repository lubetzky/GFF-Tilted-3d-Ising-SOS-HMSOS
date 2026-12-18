-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCalibration
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeKineticRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation

/-! # Conserving ordinary seed orders on the physical period -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem wardOrder_eq_sum_pairedBareWords
    (w : Window) (g : ℝ) (j : ℤ) (top : NativeUVC3TopDilation)
    (N n : ℕ) (hN : 1 ≤ N) (hj : (2 : ℝ)^j ≤ packet7InitialRadius w.D/2)
    (hCut : (w.M : ℤ) = (N : ℤ)+j+1)
    (hTop : ∀ l, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+j+1) l =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D/2)*w.L) top N l)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) {f : ℕ}
    (hf : f = u.card) (hp : 0 < f) (he : Even f) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let Q := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
    letI : Fact (0 < T) := ⟨hT⟩
    let v := nativeUVTorusPotential T s hT (packet7InitialRadius_half_pos w.D)
    Continuous v → (∀ x, v (-x) = v x) →
    packet7C3WardUVOrder w.D (g : ℂ) w.L w.M (n+1) Fin.elim0 Fin.elim0 u =
      ∑ β : Fin f → Bool × Bool, (basis _).coord u
        (nativeCenteredPairedWord c w.L T a β
          (((g : ℂ) / (Q.discriminant : ℂ))^(n+1) •
          nativeUVC3TopCoefficient T s hT (packet7InitialRadius_half_pos w.D) top 0 N
            (n+1) Fin.elim0 β (.inl ⟨0,hp⟩))) := by
  classical
  subst f
  intro s T hT Q c a v hv hvEven
  let : Fact (0 < T) := ⟨hT⟩
  let o : Slots u.card 0 := .inl ⟨0,hp⟩
  rw [hCut]
  have h := wardOrdinaryOrder_eq_restoredPinned w.D (g : ℂ) w.L w.pos j
    (packet7InitialRadius_half_pos w.D) hj top N hN hTop n u o hv hvEven
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  let U := nativeUVC3TopCoefficient T s hT (packet7InitialRadius_half_pos w.D) top 0 N
    (n+1) Fin.elim0 β o
  let : Nonempty (Fin ((n+1)+0)) := ⟨0⟩
  let : IsFiniteMeasure U.variation := topCoefficient_finiteVariation T hT s
    (packet7InitialRadius_half_pos w.D) hv top 0 N Fin.elim0 β o
  rw [nativeCenteredPairedWord_smul c w.L T a β, map_smul, smul_eq_mul]
  congr 1
  simp only [nativeCenteredPairedWord, Module.Basis.coord_apply]
  rw [(basis (irDim c w.L)).repr_sum_self]
  simp only [packet7C3WardRetainedTest, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Module.Basis.coord_apply]
  rfl

/-- At the physical period, the positive even ordinary seed coordinate
is the Ward cumulant of the same signed bare order. -/
theorem finiteWindowSeedCoeff_eq_wardOrder_of_even
    (w : Window) (g : ℝ) (j : ℤ) (top : NativeUVC3TopDilation)
    (N n : ℕ) (hN : 1 ≤ N) (hj : (2 : ℝ)^j ≤ packet7InitialRadius w.D/2)
    (hCut : (w.M : ℤ) = (N : ℤ)+j+1)
    (hTop : ∀ l, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+j+1) l =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D/2)*w.L) top N l)
    (hSize : 1 ≤ (packet7InitialRadius w.D/2)*w.L)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (k : ℕ)
    (hk : 2*(k+1) = u.card) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let v := nativeUVTorusPotential T s (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)
      (packet7InitialRadius_half_pos w.D)
    Continuous v → (∀ x, v (-x) = v x) →
      (g : ℂ)^(n+1) * seedCoeff w w.L (n+1) u =
        packet7C3WardUVOrder w.D (g : ℂ) w.L w.M (n+1) Fin.elim0 Fin.elim0 u := by
  classical
  intro s T v hv hvEven
  let c := packet7InitialRadius w.D
  let Q := packet7C3Parameters w.D
  let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
  let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  have hL := finiteWindow_period_ge_one_of_cutoffSide w hSize
  have hRead := auxiliaryPositiveBareWord_sum_coord w hL ⟨w.L,w.pos⟩ g 0 k n u hk
  have hWard := wardOrder_eq_sum_pairedBareWords
    w g j top N n hN hj hCut hTop u hk (by omega) (even_two_mul _) hv hvEven
  rw [hWard]
  simp only [add_zero, inv_one, one_pow, one_mul] at hRead
  refine hRead.symm.trans ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  let U := auxiliaryCompensatedMeasure w g T 0 (.inl ⟨k,n,β⟩)
  have hU : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure
      (auxiliaryPositiveBareWordFactor w.D g 0 k n β •
        ((lift w (n+1) Fin.elim0 β o).plane.map (fun x => s • x))).variation
    rw [VectorMeasure.variation_smul]
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o⟩
    let : IsFiniteMeasure (lift w (n+1) Fin.elim0 β o).plane.variation := ⟨by
      have hOne (x : Pos (2*(k+1)) 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
        simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
      simpa only [hOne,lintegral_one] using
        finiteWindowLift_planarSteinerMass_lt_top w (n+1) hL (even_two_mul _) 0 0 Fin.elim0 β o⟩
    let : IsFiniteMeasure
        (((lift w (n+1) Fin.elim0 β o).plane).map (fun x => s • x)).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    infer_instance
  have hW := @nativeSuccessorPairedJetWord_nil_eq_signedWrap c w.L T
    ⟨hT⟩ a (2*(k+1)) (even_two_mul _) β o U hU
  have hW' := finiteWindow_auxiliaryPositiveWord_wrapped_eq_nativeCutoff w g 0 k n β
    j top N hN hL hSize hCut hj (fun l => by rw [hCut]; exact hTop l)
  change referenceUV_wrappedCoefficientReanchor T o U = _ at hW'
  simp only [add_zero, inv_one, one_pow, one_mul] at hW'
  change (basis _).coord u (nativeSuccessorPairedJetWord c w.L T a β (fun _ => []) U) = _
  rw [hW,hW']
  exact congrArg ((basis _).coord u) (nativeOrdinaryPairedJetWord_nil c w.L T a β _)

/-- Given the signed Ward sums of the native ultraviolet logarithm,
the ordinary finite-window seed is that whole logarithm. -/
theorem finiteWindow_ordinarySeed_eq_uvLog_of_wardOrders
    (w : Window) (g : ℝ) (j : ℤ) (top : NativeUVC3TopDilation)
    (N : ℕ) (hN : 1 ≤ N) (hj : (2 : ℝ)^j ≤ packet7InitialRadius w.D/2)
    (hCut : (w.M : ℤ) = (N : ℤ)+j+1)
    (hTop : ∀ l, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+j+1) l =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D/2)*w.L) top N l)
    (hSize : 1 ≤ (packet7InitialRadius w.D/2)*w.L) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let v := nativeUVTorusPotential T s (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)
      (packet7InitialRadius_half_pos w.D)
    let Z := gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
      (packet7InitialRadius w.D) packet7Gaussian (g : ℂ) w.L w.M
    Continuous v → (∀ x, v (-x) = v x) → scalarPart Z ≠ 0 →
    (∀ u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)), u.Nonempty → Even u.card →
      HasSum (fun n : ℕ => packet7C3WardUVOrder w.D (g : ℂ) w.L w.M (n+1) Fin.elim0 Fin.elim0 u)
        ((basis _).coord u (logNormalized Z))) →
    ordinary w g 0 w.L = logNormalized Z := by
  classical
  intro s T v Z hv hvEven hVac hOrders
  let c := packet7InitialRadius w.D
  apply (basis (irDim c w.L)).ext_elem_iff.mpr
  intro u
  change (basis _).coord u (ordinary w g 0 w.L) = (basis _).coord u (logNormalized Z)
  by_cases hu : u.Nonempty
  · by_cases he : Even u.card
    · obtain ⟨k,hk⟩ : ∃ k, 2*(k+1) = u.card := by
        obtain ⟨m,hm⟩ := he
        exact ⟨m-1, by have := Finset.card_pos.mpr hu; omega⟩
      let f (n : ℕ) := (g : ℂ)^n * seedCoeff w w.L n u
      have h : HasSum (fun n => f (n+1)) ((basis _).coord u (logNormalized Z)) :=
        (hOrders u hu he).congr_fun fun n =>
          (finiteWindowSeedCoeff_eq_wardOrder_of_even w g j top N n hN hj hCut hTop
            hSize u k hk hv hvEven)
      have ht := tsum_eq_zero_add' (f := f) h.summable
      have h0 : f 0 = 0 := by simp only [f, auxiliarySeedCoeff_zeroOrder, mul_zero]
      rw [h0, zero_add, h.tsum_eq] at ht
      change (basis _).coord u (seed w g w.L) = _
      simp only [seed, Module.Basis.coord_apply]
      rw [(basis (irDim c w.L)).repr_sum_self]
      exact ht
    · have ho : Odd u.card := Nat.not_even_iff_odd.mp he
      rw [coord_eq_zero_of_parity_of_odd ho (finiteWindowOrdinary_even w g w.L 0),
        coord_eq_zero_of_parity_of_odd ho (parityMap_logNormalized
          (parityMap_nativeUVWeight _ _ _ _ _ _ _))]
  · have h0 : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    subst u
    change scalarPart (ordinary w g 0 w.L) = scalarPart (logNormalized Z)
    rw [finiteWindowOrdinary_zero_scalarPart, scalarPart_logNormalized hVac]

/-- A seed identification propagates through the zero-amplitude pilot
history because the two recursions share the selected absorbing ratios. -/
theorem finiteWindow_logNormalized_pilotZero_eq_ordinary_of_seed
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hSeed : logNormalized (packet9PilotAmplitudeHistory w g J 0 0) = ordinary w g 0 w.L)
    (j : ℕ) :
    logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j w.L := by
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    change logNormalized (step w w.L j (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J 0 j))) =
      logNormalized (step w w.L j (zAt w g j) (ordinary w g j w.L))
    rw [ih]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
