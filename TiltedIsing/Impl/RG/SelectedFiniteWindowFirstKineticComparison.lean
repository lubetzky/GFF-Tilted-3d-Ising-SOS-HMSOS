-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedRows
public import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import TiltedIsing.Impl.Reference.SelectedKineticSuccessor
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticArity
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.Reference.PositionUndividedKinetic

/-! # Comparing the signed limits of the first absorbed kinetic orders -/

public section

open Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The undivided auxiliary kinetic stencil at one positive connected order
of the first absorbed shell. -/
@[expose] noncomputable def finiteWindowFirstKineticOrder
    (w : Window) (g B : ℝ) (r : ℕ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g 0
  let X := substitute (gmt20NativeShellInput P c B z (ordinary w g 0 B))
  nativeKineticTestTwo c B (stepLogCoefficient (P.shellCovariance c B 0 z) X (r+1))

/-- At fixed connected arity, the actual first kinetic order is the
signed sum over the prepared seed coupling orders. This finite-arity
identity uses the seed series alone. -/
theorem finiteWindowFirstKineticOrder_hasSum_seedTuples (w : Window) :
    ∃ ρ > (0 : ℝ), ∀ (g B : ℝ), |g| < ρ → 0 < B →
      2 * Real.pi / packet7InitialRadius w.D ≤ B → ∀ r : ℕ,
      let c := packet7InitialRadius w.D
      let P := packet7C3Parameters w.D
      let C := P.shellCovariance c B 0 (zAt w g 0)
      let Y := finiteWindowAuxiliaryPreparedSeedOrder w g B
      let K := nativeKineticTestTwo c B
      HasSum (fun p : Fin (r+1) → ℕ => ((r+1).factorial : ℂ)⁻¹ *
        K (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (Y (p i)))))))
        (finiteWindowFirstKineticOrder w g B r) := by
  obtain ⟨ρ,hρ,H⟩ := finiteWindowAuxiliaryPreparedSeedOrder_hasSum w
  refine ⟨ρ,hρ,?_⟩
  intro g B hg hB hSize r c P C Y K
  let z := zAt w g 0
  let A := gmt20NativeShellInput P c B z (ordinary w g 0 B)
  have hMask := nativeKineticTestTwo_lowModeProjection_of_size w.D hB 0
    (by simpa only [pow_zero, mul_one] using hSize)
  have h := (auxiliaryCumulant_hasSum_of_maskedRows (k := r+1) (I := fun _ => ℕ)
    w.D B 0 z (fun _ => Y) (fun _ => A)
    (fun _ u => (H g B hg ((basis _).coord u)).summable.norm)
    (fun _ u => H g B hg ((basis _).coord u)) K hMask).mul_left
    (((r+1).factorial : ℂ)⁻¹)
  change HasSum _ (K (stepLogCoefficient C (substitute A) (r+1)))
  rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
  exact h

/-- A common envelope passes the auxiliary limit through the signed
connected orders before the first ratio is read. -/
theorem finiteWindow_zAt_one_eq_of_kineticOrderLimits
    (w : Window) (g : ℝ) (v : ℕ → ℂ) (E : ℕ → ℝ≥0∞) (hE : (∑' r, E r) ≠ ⊤)
    (hVac : ∀ᶠ B : ℝ in atTop, Summable (fun r => ‖scalarPart
      (stepLogCoefficient ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D)
        B 0 (zAt w g 0)) (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) B (zAt w g 0) (ordinary w g 0 B))) r)‖))
    (hBound : ∀ᶠ B : ℝ in atTop, ∀ r, ‖finiteWindowFirstKineticOrder w g B r‖ₑ ≤ E r)
    (hLim : ∀ r, Tendsto (fun B => finiteWindowFirstKineticOrder w g B r) atTop (𝓝 (v r))) :
    zAt w g 1 = -(∑' r, v r) / ((packet7C3Parameters w.D).sqrtDisc : ℂ) := by
  have h := tendsto_tsum_of_enorm_le_envelope (fun B => finiteWindowFirstKineticOrder w g B)
    v E hE hBound hLim
  refine finiteWindow_zAt_succ_eq_of_tendsto_kinetic w g 0 (h.congr' ?_)
  filter_upwards [hVac] with B hB
  exact (finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog w g B 0
    (finiteWindowOrdinary_zero_scalarPart w g B) hB).2.tsum_eq

/-- If the auxiliary positive orders and the selected native positive
orders have common limits in the specified order of exhaustion, their
summed limits select the same outgoing ratio. -/
theorem finiteWindow_zAt_one_iterated_of_commonKineticOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < δ →
    let D := packet7C3SelectedChart P i
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
    let native (L : ℝ) (r : ℕ) := nativeKineticTestTwo (packet7InitialRadius D) L
      (nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 (r+1))
    ∀ (A : Side → ℕ → ℕ → ℂ) (B : Side → ℕ → ℂ) (v : ℕ → ℂ)
      (E : ℕ → ℝ≥0∞), (∑' r, E r) ≠ ⊤ →
    (∀ᶠ L in l, ∀ᶠ N in atTop,
       zAt (w L N) g 1 = -(∑' r, A L N r) / ((packet7C3Parameters D).sqrtDisc : ℂ)) →
    (∀ᶠ L in l, ∀ᶠ N in atTop, ∀ r, ‖A L N r‖ₑ ≤ E r) →
    (∀ᶠ L in l, ∀ r, Tendsto (fun N => A L N r) atTop (𝓝 (B L r))) →
    (∀ r, Tendsto (fun L => B L r) l (𝓝 (v r))) →
    (∀ r, Tendsto (fun L => native L r) atTop (𝓝 (v r))) →
    ∃ Z : Side → ℂ, (∀ᶠ L in l, Tendsto (fun N => zAt (w L N) g 1)
      atTop (𝓝 (Z L))) ∧ Tendsto Z l (𝓝 (nativeStepRatio D (g : ℂ) 1)) := by
  obtain ⟨d₁,C₁,hd₁,_,H₁⟩ := selectedNativeFirstSuccessor_kinetic_enorm_le P
  obtain ⟨d₂,C₂,hd₂,_,H₂⟩ := selectedOrdinaryKineticOrder_enorm_le P
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg D Side l w native A B v E hE hAux hBound hCut hPeriod hNative
  have hg₁ : ‖(g : ℂ)‖ < d₁ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hg.trans_le (min_le_left _ _)
  have hg₂ : ‖(g : ℂ)‖ < d₂ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hg.trans_le (min_le_right _ _)
  let p := (packet7C3Parameters D).sqrtDisc
  let Z (L : Side) := -(∑' r, B L r) / (p : ℂ)
  have hB : ∀ᶠ L in l, ∀ r, ‖B L r‖ₑ ≤ E r := by
    filter_upwards [hBound,hCut] with L hL hC r
    exact le_of_tendsto (hC r).enorm (hL.mono fun _ h => h r)
  have hZ := ((tendsto_tsum_of_enorm_le_envelope B v E hE hB hPeriod).neg.div_const (p : ℂ))
  let M (r : ℕ) := ENNReal.ofReal (p * C₂ * ‖(g : ℂ)‖) * (2 : ℝ≥0∞)⁻¹ ^ r
  have hM : (∑' r, M r) ≠ ⊤ := by
    simp only [M, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hNativeSum := tendsto_tsum_of_enorm_le_envelope native v M hM (H₂ i g hg₂) hNative
  have hK : Tendsto (fun L : ℝ => nativeKineticTestTwo (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) 1 L)) atTop (𝓝 (∑' r, v r)) := by
    refine hNativeSum.congr' ?_
    filter_upwards [H₁ i g hg₁] with L hL
    have hs := hL.1
    have hz : nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 0 = 0 := by
      simp [nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
    have ht := (hasSum_nat_add_iff' 1).mpr hs
    have hzero : nativeKineticTestTwo (packet7InitialRadius (packet7C3SelectedChart P i)) L
        (nativeCenteredLogCoefficient (packet7C3SelectedChart P i) (g : ℂ) 1 L 0 0 0 0) = 0 := by
      change nativeKineticTestTwo (packet7InitialRadius D) L
        (nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 0) = 0
      rw [hz, map_zero]
    simpa only [Finset.sum_range_one, hzero, sub_zero] using ht.tsum_eq
  have hRatio := nativeStepRatio_succ_eq_of_kinetic_limit D (g : ℂ) 0 (∑' r, v r) hK
  refine ⟨Z, ?_, hRatio ▸ hZ⟩
  filter_upwards [hAux,hBound,hCut] with L hL hBnd hC
  exact ((tendsto_tsum_of_enorm_le_envelope (A L) (B L) E hE hBnd hC).neg.div_const
    (p : ℂ)).congr' (hL.mono fun _ h => h.symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
