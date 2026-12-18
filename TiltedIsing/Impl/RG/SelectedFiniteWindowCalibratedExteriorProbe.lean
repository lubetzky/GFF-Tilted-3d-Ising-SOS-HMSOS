-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior
public import TiltedIsing.Impl.RG.WardInputs
import TiltedIsing.Impl.RG.ReferenceRunFourSource
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import TiltedIsing.Impl.RG.ReferenceDensityShellConvolution

/-! # Flat Fourier probes on the finite UV mode set -/

public section

open Filter
open scoped SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- A Schwartz probe can have Fourier value one at every mode transfer
of the fixed UV window. The cumulative cutoff is one at all these
finitely many points once its radius is large enough. -/
theorem packet8_finiteWindow_exists_flatTransferProbe (w : Window) :
    ∃ B : 𝓢(ReferenceSamplingPlane, ℂ), ∀ e : PilotEntry w,
      packet8ProfileFourier B ((packet7C3Parameters w.D).chart
        (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1 := by
  classical
  let q (e : PilotEntry w) := (packet7C3Parameters w.D).chart
    (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ e, referenceDensityPlanarCumulativeCutoff (n : ℤ) (q e) = 1 :=
    eventually_all.mpr fun e => referenceDensityPlanarCumulativeCutoff_eventually_one (q e)
  obtain ⟨n, hn⟩ := hAll.exists
  refine ⟨referenceDensityPlanarCutoffSchwartz (n : ℤ), fun e => ?_⟩
  change packet8ProfileFourier (referenceDensityPlanarCutoffSchwartz (n : ℤ)) (q e) = 1
  rw [packet8ProfileFourier, ← SchwartzMap.fourier_coe, referenceDensityPlanarCutoffSchwartz_fourier]
  rw [smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
  change (referenceDensityPlanarCumulativeCutoff (n : ℤ) (q e) : ℂ) = 1
  exact_mod_cast hn e

/-- On the actual finite density modes, a probe with Fourier value
(lvert L
vert) supplies one factor of the positive period in each
slot. The tested profile uses the inverse period per slot, yielding
the inverse area in the signed exterior sum. -/
theorem packet8_finiteWindow_coupledProfileSamples_of_flatProbe
    (w : Window) (a b : Bool → ℂ) (J₁ J₂ B : 𝓢(ReferenceSamplingPlane, ℂ))
    (hB : ∀ e : PilotEntry w, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1) :
    let P := packet7C3Parameters w.D
    let p (q : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode w.L q)
    let u (i : Fin 2) (q : ℤ × ℤ) :=
      (w.L : ℂ)⁻¹ * packet8ProfileFourier (if i = 0 then J₁ else J₂) (p q)
    let J := packet8CoupledProfiles a b J₁ J₂
    let K := packet8CoupledProfiles a b ((w.L : ℂ) • B) ((w.L : ℂ) • B)
    (∀ i (e : PilotEntry w),
      packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
        u i (e.2.1.val - e.1.val) *
          packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val) ∧
    (∀ q, u 0 q * u 1 (-q) = ((w.L : ℂ)^2)⁻¹ *
      (packet8ProfileFourier J₁ (p q) * packet8ProfileFourier J₂ (-p q))) := by
  intro P p u J K
  have hL : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · intro i e
    let q := e.2.1.val - e.1.val
    have hMom : P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val = p q := by
      rw [packet9_modeMomentum_sub]
      rfl
    rw [packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos,
      packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos, hMom]
    have hFlat : packet8ProfileBase B (fun _ => 1) e.2.2 (p q) = 1 := by
      simpa only [packet8ProfileBase, inv_one, one_mul, packet8ProfileFourier] using hB e
    have hFactor (c x : ℂ) : c * x = ((w.L : ℂ)⁻¹ * x) * (c * w.L) := by
      field_simp
      <;> ring
    fin_cases i
    · change packet9BareProfileFourier J (fun _ => 1) 0 e.2.2 (p q) =
          u 0 q * packet9BareProfileFourier K (fun _ => 1) 0 e.2.2 (p q)
      simp only [J, K, packet9BareProfileFourier_coupled_zero, packet8ProfileBase_smul, hFlat,
        mul_one, u, ite_true]
      simpa only [packet8ProfileBase, inv_one, one_mul, packet8ProfileFourier] using
        hFactor (a (decide (e.2.2 = 1))) (packet8ProfileFourier J₁ (p q))
    · change packet9BareProfileFourier J (fun _ => 1) 1 e.2.2 (p q) =
          u 1 q * packet9BareProfileFourier K (fun _ => 1) 1 e.2.2 (p q)
      simp only [J, K, packet9BareProfileFourier_coupled_one, packet8ProfileBase_smul, hFlat,
        mul_one, u, h10, ite_false]
      simpa only [packet8ProfileBase, inv_one, one_mul, packet8ProfileFourier] using
        hFactor (b (decide (e.2.2 = 1))) (packet8ProfileFourier J₂ (p q))
  · intro q
    have hNeg : p (-q) = -p q := by
      change P.chart (packet7C3WardPeriodicMode w.L (-q)) =
        -P.chart (packet7C3WardPeriodicMode w.L q)
      ext <;> simp [GMT20Parameters.chart, packet7C3WardPeriodicMode] <;> ring
    simp only [u, ite_true, h10, ite_false, hNeg, inv_pow]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
