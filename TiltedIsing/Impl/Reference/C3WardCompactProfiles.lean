-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.Reference.C3WardTestedLimit
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Compact Fourier profiles in the finite C.3 Ward expansion -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- At fixed positive period a compact physical Fourier profile selects a
single finite set of periodic labels for every upper cutoff. The set
includes zero transfer when needed by an individual source. -/
theorem packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (Jhat : (ℝ × ℝ) → ℂ) (hJhat : HasCompactSupport Jhat) :
    ∃ S : Finset (ℤ × ℤ), ∀ p ∉ S, packet7C3WardPeriodizedFourier G L Jhat p = 0 := by
  classical
  let P := packet7C3Parameters G
  let φ := fun p => if p = 0 then 0 else Jhat (P.chart p)
  have hInv : Continuous P.chartInv := by
    unfold GMT20Parameters.chartInv
    fun_prop
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (hJhat.image hInv)
    intro p hp
    have hz : Jhat (P.chart p) ≠ 0 := by
      intro hn
      apply hp
      simp [φ, hn]
    exact ⟨P.chart p, subset_closure hz, P.chartInv_chart p⟩
  obtain ⟨S, _, hS⟩ := squarePeriod_puncturedTest_finite L hL φ hc (by simp [φ])
  refine ⟨insert 0 S, fun p hp => ?_⟩
  have hp₀ : p ≠ 0 := fun h => hp (h ▸ Finset.mem_insert_self 0 S)
  have hpS : p ∉ S := fun h => hp (Finset.mem_insert_of_mem h)
  have hgrid : referenceLatticePeriodicMomentum (L • 1) p = packet7C3WardPeriodicMode L p := by
    rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne']
    rfl
  have hgrid₀ : packet7C3WardPeriodicMode L p ≠ 0 := by
    intro h
    have hnorm : (2 * Real.pi / L : ℝ) ≠ 0 := by positivity
    have hu₁ := congrArg Prod.fst h
    have hu₂ := congrArg Prod.snd h
    change (2 * Real.pi / L : ℝ) * (p.1 : ℝ) = 0 at hu₁
    change (2 * Real.pi / L : ℝ) * (p.2 : ℝ) = 0 at hu₂
    exact hp₀ (Prod.ext (by exact_mod_cast (mul_eq_zero.mp hu₁).resolve_left hnorm)
      (by exact_mod_cast (mul_eq_zero.mp hu₂).resolve_left hnorm))
  have hz := hS p hpS
  rw [hgrid, show φ (packet7C3WardPeriodicMode L p) = Jhat (P.chart (packet7C3WardPeriodicMode L p))
    by simp only [φ, ite_eq_right hgrid₀]] at hz
  exact mul_eq_zero_of_right _ hz

/-- The two-profile case and each of its single-label subwords admit
the same cutoff-independent spatial testing construction. This statement
uses the selected chart and its genuine cofinal upper dilation. -/
theorem packet7C3WardUVOrder_periodized_eq_restoredPairings
    {q : ℕ} (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (Jhat : Fin q → (ℝ × ℝ) → ℂ) (hJhat : ∀ i, HasCompactSupport (Jhat i)) :
    let s := packet7InitialRadius G / 2
    let T := s*L
    ∃ (hs : 0 < s) (k : ℤ) (top : NativeUVC3TopDilation) (S : Fin q → Finset (ℤ × ℤ)),
      ∀ [Fact (0 < T)], 1 ≤ T →
    ∀ (g : ℂ) (ω : Fin q → ℤˣ) (r : ℕ) [Nonempty (Fin (r+q))]
      (M : ℕ) (_ : 1 ≤ M)
      (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (j : Fin u.card ⊕ Fin q),
      let P := packet7C3Parameters G
      let hT := mul_pos hs hL
      let v := nativeUVTorusPotential T s hT hs
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let J (i : Fin q) := packet7C3WardSpatialProfile T (S i) (a i)
      let A i := (s : ℂ) * (L : ℂ)^2 /
        ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
      packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a u =
        ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (q.factorial : ℂ) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
                (fun i => decide (ω i = 1)) β j] := by
  intro s T
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  choose S hS using fun i => packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    G L hL (Jhat i) (hJhat i)
  refine ⟨hs, k, top, S, ?_⟩
  intro _ hside g ω r _ M hM u j
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have h := H T (mul_pos hs hL) hside
  exact packet7C3WardUVOrder_eq_restoredPairings G g L hL k hs hk top M hM (htop L hL M)
    ω S (fun i => packet7C3WardPeriodizedFourier G L (Jhat i)) hS u j h.continuous h.even

end TiltedIsing.Impl.Reference
