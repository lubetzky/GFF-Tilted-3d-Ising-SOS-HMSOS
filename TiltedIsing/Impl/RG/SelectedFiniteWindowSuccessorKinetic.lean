-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import all TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # Kinetic read selecting the auxiliary-history outgoing ratio -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT20Parameters TwoBlock

private theorem finiteWindowSeedCoeff_eq_zero_of_odd (w : Window) (B : ℝ) (r : ℕ)
    (S : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hS : Odd S.card) :
    seedCoeff w B r S = 0 := by
  classical
  have hLift {f : ℕ} (hf : Odd f) (β : Fin f → Bool × Bool) (o : Slots f 0) :
      (lift w r Fin.elim0 β o).plane = 0 := by
    haveI : IsEmpty {a // a ∈ referenceUV_bareSelections r 0 f} :=
      ⟨fun a => (Nat.not_even_iff_odd.mpr hf) (referenceUV_bareSelection_even a)⟩
    simp [lift, referenceUV_symmetrizeCoefficient, ordered,
      referenceUV_wrappedCoefficientReanchor, treeLift]
  have hp : 0 < S.card := by obtain ⟨k,hk⟩ := hS; omega
  simp only [seedCoeff, dite_eq_left hp, hLift hS,
    VectorMeasure.integral_zero_vectorMeasure, integral_zero, Finset.sum_const_zero]

/-- The auxiliary-period recursion preserves parity for the fixed lifted
window, including at its signed UV seed. -/
theorem finiteWindowOrdinary_even (w : Window) (g B : ℝ) (j : ℕ) :
    Packet9ReferenceEven (ordinary w g j B) := by
  induction j with
  | zero =>
    classical
    unfold Packet9ReferenceEven ordinary seed
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [map_smul, parity_basis]
    by_cases he : Even S.card
    · rw [he.neg_one_pow, one_smul]
    · have hS : Odd S.card := Nat.not_even_iff_odd.mp he
      simp [finiteWindowSeedCoeff_eq_zero_of_odd w B _ S hS]
  | succ j ih =>
    rw [ordinary]
    unfold step integrate
    exact normalizedLog_even (packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
      (packet9ReferenceSubstitute_even (packet9ReferenceShellInput_even w.D B _ ih))))

/-- The lifted seed has no scalar term at any auxiliary period. -/
theorem finiteWindowOrdinary_zero_scalarPart (w : Window) (g B : ℝ) :
    scalarPart (ordinary w g 0 B) = 0 := by
  classical
  unfold ordinary seed
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro S _
  rw [map_smul]
  by_cases h : S = ∅
  · subst S
    simp [seedCoeff]
  · rw [show scalarPart (basis _ S) = 0 by
      simp [scalarPart, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, h]]
    exact smul_zero _

/-- The undivided kinetic test on the auxiliary history is the signed
sum of its raw shell logarithmic orders. The same kinetic test at the
next auxiliary scale selects the finite window's outgoing ratio. -/
theorem finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog
    (w : Window) (g B : ℝ) (j : ℕ)
    (hScalar : scalarPart (ordinary w g j B) = 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c B j z
    let X := substitute (gmt20NativeShellInput P c B z (ordinary w g j B))
    let K := nativeKineticTestTwo c B
    Summable (fun r => ‖scalarPart (stepLogCoefficient C X r)‖) →
    scalarPart (ordinary w g (j+1) B) = 0 ∧
      HasSum (fun r => K (stepLogCoefficient C X (r+1))) (K (ordinary w g (j+1) B)) := by
  intro c P z C X K hVac
  have hX : scalarPart X = 0 := by
    change scalarPart (substitute (gmt20NativeShellInput P c B z (ordinary w g j B))) = 0
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg X) = splitAlg X := by
    have hV := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ X = X at hV
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, hV]
  obtain ⟨hW, hlog⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hVac
  have hV : ordinary w g (j+1) B = logNormalized (partialWick C (expTrunc X)) := rfl
  refine ⟨hV ▸ scalarPart_logNormalized hW, ?_⟩
  have hp (n : ℤ × ℤ) :
      HasSum (fun r => nativeSourceProbe c B n 1 1 (stepLogCoefficient C X (r+1)))
        (nativeSourceProbe c B n 1 1 (ordinary w g (j+1) B)) := by
    by_cases hn : n ∈ irModes c B
    · let p := irEquiv c B (⟨n,hn⟩,(1 : ℤˣ))
      let u : Finset (Fin (4*irDim c B)) := {phiIdx p true, phiIdx p false}
      let a : ℂ := (B : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)
      have hProbe : nativeSourceProbe c B n 1 1 = a • (basis _).coord u := by
        rw [nativeSourceProbe, dite_eq_left hn]
      simpa only [hProbe, LinearMap.smul_apply, smul_eq_mul, hV] using
        (hlog u (by simp [u])).mul_left a
    · simp only [nativeSourceProbe, dite_eq_right hn, LinearMap.zero_apply, hasSum_zero]
  simpa only [K, nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul] using
    ((((hp (0,0)).sub (hp (0,-1))).add (hp (-1,0))).sub (hp (-1,-1))).mul_left
      ((B : ℂ) / (4 * Real.pi))

/-- Read the outgoing ratio from a converging signed auxiliary kinetic
test, before applying the outgoing field divisor. -/
theorem finiteWindow_zAt_succ_eq_of_tendsto_kinetic
    (w : Window) (g : ℝ) (j : ℕ) {h : ℂ}
    (hh : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 h)) :
    zAt w g (j+1) = -h / ((packet7C3Parameters w.D).sqrtDisc : ℂ) := by
  simp only [nativeKineticTestTwo_eq_grad] at hh
  simp only [zAt, localAt, scalarRatio, limitLocalValues, hh.limUnder_eq]

/-- A uniform bound on the converging auxiliary kinetic read gives the
outgoing inverse guard used by the carry, unary and connected estimates. -/
theorem finiteWindow_zAt_succ_guard_of_kinetic
    (w : Window) (g : ℝ) (j : ℕ) {h : ℂ}
    (hh : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 h))
    (hb : ∀ᶠ B : ℝ in atTop, ‖nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)‖ ≤ (packet7C3Parameters w.D).sqrtDisc / 201) :
    ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  have hn := le_of_tendsto hh.norm hb
  have hp := (packet7C3Parameters w.D).sqrtDisc_pos
  have hz : ‖zAt w g (j+1)‖ ≤ 1/201 := by
    rw [finiteWindow_zAt_succ_eq_of_tendsto_kinetic w g j hh, norm_div, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hn
  exact ⟨hz, norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
