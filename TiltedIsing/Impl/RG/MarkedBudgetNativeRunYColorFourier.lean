-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorInvariant
import TiltedIsing.Impl.RG.JetKernelLowJetSpectrum
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling

/-! # Recover the signed Fourier test from the adapted colour pairing -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

private theorem rawFixedColour_planeWave_test_eq_symbol
    {n : ℕ} (K : Raw) (a : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hq : ∀ i, ‖(⟨(q i).1, (q i).2⟩ : ℂ)‖ ≤ Real.pi) :
    let φ : JetLowFamily Real.pi n := fun t b =>
      JetLowFunction.planeWave Real.pi b ⟨(q t).1, (q t).2⟩ (hq t)
    (∑ α : Fin n → JetLeg, ∑' x,
      (@ite ℂ ((fun t => (α t).1) = a) (Classical.propDecidable _) (K n α x) 0) *
        ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ b : Fin n → JetMultiIndex,
        (∑' x, K n (fun t => (a t, b t)) x * jetSymbolPhase a q x) * jetWordMultiplier a b q := by
  intro φ
  have hLeg (t : Fin n) (m : JetMultiIndex) (x : Pt) :
      φ.jetValue t (a t,m) x =
        Complex.exp (Complex.I * ((jetLabelSign (a t) * momentumPairing (q t)
          (rgIntegerDisplacement x) : ℝ) : ℂ)) * jetLegMultiplier (a t) m (q t) := by
    unfold JetLowFamily.jetValue
    rw [JetLowFunction.jet_value_eq_integral_phase]
    simp [φ, JetLowFunction.planeWave, momentumPairing, rgIntegerDisplacement,
      real_inner_eq_re_inner ℂ, mul_comm]
  let E := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 4)
    (fun _ => JetMultiIndex)).symm
  have hE (b : (Fin n → Fin 4) × (Fin n → JetMultiIndex)) :
      E b = fun t => (b.1 t,b.2 t) := rfl
  rw [← E.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro b _
    simp only [hE, ite_true]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro x
    simp only [hLeg, Finset.prod_mul_distrib, jetWordMultiplier, jetSymbolPhase]
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, mul_assoc]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  · intro β _ hβ
    simp only [hE, hβ, ite_false, zero_mul, tsum_zero, Finset.sum_const_zero]
  · simp

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Every fixed-colour Fourier read for the positive even sectors of the
prefix is the adapted pairing tested on genuine atomic spectra. -/
theorem p8YPrepared_fourier_eq_native_of_colorPairing
    (j : ℕ) (hI : P8YColorAdaptedPairingAt T j)
    {m n : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (a : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hband : ∀ t, momentumNorm (T.native.A (q t)) ≤ 2 * infraredScale T.native.shell j) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let L (b : Fin n → JetMultiIndex) (x : Fin n → Pt) :=
      B.sourcePrepared j (List.ofFn e) n (fun t => (a t,b t)) x * jetSymbolPhase a q x
    let R (b : Fin n → JetMultiIndex) (x : Fin n → Pt) :=
      T.signedLatticeReadout j n (fun t => (a t,b t)) x e * jetSymbolPhase a q x
    (∑ b, (∑' x, L b x) * jetWordMultiplier a b q) =
      ∑ b, (∑' x, R b x) * jetWordMultiplier a b q := by
  intro B L R
  let p (t : Fin n) : ℂ := ⟨(q t).1, (q t).2⟩
  have hreg (t : Fin n) : p t ∈ jetAdaptedLowRegion T.native j := hband t
  have hπ : jetEnlargedSamplingRadius T.native j ≤ Real.pi := by
    have h := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff T.native j).2
    linarith [Real.pi_pos]
  have hp (t : Fin n) : ‖p t‖ ≤ Real.pi := by
    have h := jetAdaptedLowRegion_subset_enlargedBall T.native j (hreg t)
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans hπ
  let φ : JetLowFamily Real.pi n := fun t b => JetLowFunction.planeWave Real.pi b (p t) (hp t)
  have hφ (t : Fin n) (b : Fin 4) :
      ∀ᵐ q ∂(φ t b).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j := by
    change ∀ᵐ q ∂Measure.dirac (p t), q ∈ jetAdaptedLowRegion T.native j
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hreg t
  have h := P8YColorAdaptedPairingAt.masked_eq_native T hI hm e hn he
    (fun α => (fun t => (α t).1) = a) (· = a) (fun _ => Iff.rfl) φ hφ
  dsimp only [φ, p] at h
  have hL := rawFixedColour_planeWave_test_eq_symbol (B.sourcePrepared j (List.ofFn e)) a q hp
  have hR := rawFixedColour_planeWave_test_eq_symbol (fun n α x => T.signedLatticeReadout j n α x e) a q hp
  dsimp only at hL hR
  exact hL.symm.trans (h.trans hR)

end TiltedIsing.Impl.RG
