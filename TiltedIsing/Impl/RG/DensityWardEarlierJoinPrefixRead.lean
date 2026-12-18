-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrackRead
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinVacuumLog
import TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- A finite receiving prefix puts all its ordinary logarithms,
vacuum guards and track prices on one period event. On that event the
same propagated word family reads every opposite-transfer sample. -/
theorem selectedEarlierJoinMovingTrack_eventually_masked_of_prefixRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ θ ρMin : ℝ, 0 < δ ∧ 0 < θ ∧ 0 < ρMin ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let w (L : Side) : Window := ⟨D,L.val,L.property,0⟩
      let Q (L : Side) := nativeReceivingLowModeProjection c L.val
      ∀ κ ρ : ℝ, 0 ≤ κ → ρMin ≤ ρ →
      ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
        {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
        (A : Side → ∀ a, VM (birth a).degree 2) (O : Side → ∀ j k, VM (ordinary j k).degree 0),
      let birthL (L : Side) a := {birth a with measure := A L a}
      let ordinaryL (L : Side) j k := {ordinary j k with measure := O L j k}
      let j := start+lag
      ∀ e : ℝ≥0∞, e < ⊤ → ENNReal.ofReal θ * e ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ k < j, ∀ᶠ L in l, nativeReceivingVacuum D g L.val k ≠ 0) →
      (∀ k, start ≤ k → k < j → ‖nativeStepRatio D g k‖ ≤ 1/2 ∧
        ∀ᶠ L in l, nativeEarlierJoinFamilyMass (ordinaryL L k) (T L) κ ρ (R k) ≤ e ∧
          ∀ u, HasSum (fun a => (basis _).coord u (Q L k (earlierJoinEval (w L) Fin.elim0 (ordinaryL L k a))))
            ((basis _).coord u (Q L k (p8Exponent D g L.val k)))) →
      (∀ n ≤ lag, ∀ᶠ L in l,
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack (birthL L) D g L.val start (ordinaryL L) n).2
          (T L) κ ρ (R (start+n)) < ⊤) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Alg (irDim c L.val),
      let q (n : ℤ × ℤ) (k : Fin 2) := if k = 0 then -n else n
      (∀ᶠ L in l, ∀ n,
        parityMap _ (X L n) = X L n ∧ (∀ z, nativeOrdinaryTranslate c L.val (T L) z (X L n) = X L n) ∧
        ∀ u, HasSum (fun a => (basis _).coord u (Q L start (earlierJoinEval (w L) (q n) (birthL L a))))
          ((basis _).coord u (Q L start (X L n)))) →
      let V := nativeEarlierJoinPlaneTrack birth D g start ordinary lag
      ∀ᶠ L in l, ∀ n,
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let M := nativeEarlierJoinMovingTrack birth D g L.val start ordinary (A L) (O L) lag
        let Y := sourceRemainderEvolution (nativeReceivingTransfer D g L.val) start j (X L n)
        parityMap _ Y = Y ∧ (∀ z, nativeOrdinaryTranslate c L.val (T L) z Y = Y) ∧
        ∀ u, HasSum (fun a => (basis _).coord u (Q L j (earlierJoinEval (w L) (q n)
          {V.2 a with measure := M a}))) ((basis _).coord u (Q L j Y)) := by
  obtain ⟨δR, hδR, hMovingRead⟩ := selectedEarlierJoinMovingTrack_masked_hasSum P
  obtain ⟨δU, hδU, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨Γ, θ, hΓ, hθ, hLogs⟩ := selectedEarlierJoinVacuumLogs_of_ordinaryWordRead P
  have hρMin : 0 < 16 * Real.sqrt Γ := mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))
  refine ⟨min δR δU,θ,16 * Real.sqrt Γ,lt_min hδR hδU,hθ,hρMin,?_⟩
  intro i g hg D c Side l T R w Q κ ρ hκ hρ H birth start lag I ordinary A O birthL ordinaryL j e he
    hSmall hVac hRows hLagMass X q hBirth V
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hPeriod : ∀ᶠ L : Side in l, 1 ≤ T L :=
    hPull.eventually ((tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1)
  have hUVGuard : ∀ᶠ L : Side in l, _ :=
    (hPull.eventually (eventually_ge_atTop L₀)).mono fun L hL =>
      hUV i g (hg.le.trans (min_le_right ..)) L.val hL
  have hVacAll := (eventually_all_finset (Finset.range j)).mpr
    fun k hk => hVac k (Finset.mem_range.mp hk)
  have hRowsAll := (eventually_all_finset (Finset.range lag)).mpr fun n hn =>
    (hRows (start+n) (Nat.le_add_right ..)
      (Nat.add_lt_add_left (Finset.mem_range.mp hn) start)).2
  have hMassAll := (eventually_all_finset (Finset.range (lag+1))).mpr fun n hn =>
    hLagMass n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  filter_upwards [hPeriod,hUVGuard,hVacAll,hRowsAll,hMassAll,hBirth] with L hT hUVL hVacL hRowsL hMassL hBirthL n
  intro hTL M Y
  let : Fact (0 < T L) := hTL
  obtain ⟨hx,hxq,hxRead⟩ := hBirthL n
  refine hMovingRead i g (hg.trans_le (min_le_left ..)) L.val L.property hT hUVL birth start lag
    ordinary (A L) (O L) (q n) (X L n) κ ρ hκ (hρMin.trans_le hρ)
    (fun z => oppositeBirthCharacters_prod_eq_one (T L) z n) hx hxq
    (fun k hk => hVacL k (Finset.mem_range.mpr hk)) ?_
    (fun n hn => hMassL n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) hxRead
  intro n hn k
  have hk := (hRows (start+n) (Nat.le_add_right ..) (Nat.add_lt_add_left hn start)).1
  obtain ⟨hOrdMass,hOrdRead⟩ := hRowsL n (Finset.mem_range.mpr hn)
  have hLog := hLogs i g (start+n) L.val L.property hk (ordinaryL L (start+n)) κ ρ hκ hρ
    ((mul_le_mul' le_rfl hOrdMass).trans hSmall) hOrdRead
  exact ⟨hk,hLog.1,hOrdMass.trans_lt he,hOrdRead⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
