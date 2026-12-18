-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVCalibratedPlane
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass

/-! # Weighted comparison of the calibrated UV seed including its contact -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The signed centring atom can be appended on a common label to the
UV words without changing their convergence in the incoming mass.
Its degree and field normalization are the same on both sides. -/
theorem nativeUVCalibratedSeed_tendsto_with_atom
    (T : ℝ → ℝ) (κ ρ : ℝ)
    (U : ℝ → ∀ a : NativeUVMarkedIndex, VectorMeasure ((Fin a.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ∀ a : NativeUVMarkedIndex, VectorMeasure ((Fin a.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (γ : ℝ → ℂ) (γP : ℂ) (hγ : Tendsto γ atTop (𝓝 γP))
    (hT : ∀ᶠ L in atTop, 0 < T L)
    (hUV : Tendsto (fun L => nativeJetFamilyMassAt (fun a : NativeUVMarkedIndex => a.1.val)
      (T L) κ ρ 1 1 (fun _ _ => []) (U L - V)) atTop (𝓝 0)) :
    Tendsto (fun L => nativeJetFamilyMassAt (fun a : NativeUVMarkedIndex => a.1.val)
      (T L) κ ρ 1 1 (fun _ _ => []) (U L - V) +
      nativeJetFamilyMassAt (fun _ : Unit => 2) (T L) κ ρ 1 1 (fun _ _ => [])
        (fun _ => VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (γ L) -
          VectorMeasure.dirac 0 γP)) atTop (𝓝 0) := by
  have hAtom : Tendsto (fun L => ENNReal.ofReal (ρ^2) * ‖γ L - γP‖ₑ) atTop (𝓝 0) := by
    have hd : Tendsto (fun L => γ L - γP) atTop (𝓝 0) := by
      simpa only [sub_self] using hγ.sub_const γP
    have hnorm := tendsto_zero_iff_enorm_tendsto_zero.mp hd
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hnorm
      (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (ρ^2) ≠ ⊤)
  have h := hUV.add hAtom
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hT] with L hL
  have hLT : 0 < (1 : ℝ) * T L := by simpa only [one_mul] using hL
  let : Fact (0 < (1 : ℝ) * T L) := ⟨hLT⟩
  congr 1
  rw [nativeJetFamilyMassAt, dite_eq_left hLT]
  unfold nativeJetFamilyMass
  rw [tsum_eq_single () (fun i hi => (hi (Subsingleton.elim i ())).elim)]
  change _ = nativeJetMass (T L) κ ρ 1 1 (fun _ : Fin 2 => [])
    (VectorMeasure.dirac 0 (γ L) - VectorMeasure.dirac 0 γP)
  have hDirac : VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (γ L) -
      VectorMeasure.dirac 0 γP = VectorMeasure.dirac 0 (γ L - γP) := by
    ext E hE
    by_cases h0 : 0 ∈ E <;> simp [hE, h0]
  rw [hDirac, nativeJetMass_markedPairAtom _ _ _ _ _ zero_lt_one]

end TiltedIsing.Impl.Reference.Packet7R1
