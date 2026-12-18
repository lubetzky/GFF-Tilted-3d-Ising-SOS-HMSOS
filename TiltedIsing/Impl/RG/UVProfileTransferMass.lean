-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfileCumulantTransfers
public import TiltedIsing.Impl.RG.UVProfileSampleMass
import TiltedIsing.Impl.Reference.LabelTupleInterchange
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Absolute Fourier weights for the cutoff cumulant expansion -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The product of the actual Fourier weights is summable on the common transfer carrier.
The coupling vertices contribute mass one and each source slot uses the calibrated
Schwartz profile sampled at the given period. -/
theorem packet9UV_profileTransferWord_summable
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (d : ℤˣ → ℂ)
    (s : Fin n → Option (Fin m)) :
    Summable (fun a : Fin n → Option ((ℤ × ℤ) × ℤˣ) =>
      ∏ i, ‖packet9UV_transferAmplitude D L ((s i).map (packet9BareProfileFourier J d)) (a i)‖) := by
  let b (i : Fin n) (a : Option ((ℤ × ℤ) × ℤˣ)) : ℝ :=
    ‖packet9UV_transferAmplitude D L ((s i).map (packet9BareProfileFourier J d)) a‖
  change Summable (fun a : Fin n → Option ((ℤ × ℤ) × ℤˣ) => ∏ i, b i (a i))
  refine Packet7R1.summable_prod_pi_of_summable b (fun i => ?_)
  dsimp only [b]
  cases hs : s i with
  | none =>
    apply summable_of_ne_finset_zero (s := {none})
    intro a ha
    cases a <;> simp_all [packet9UV_transferAmplitude]
  | some j =>
    let f (a : Option ((ℤ × ℤ) × ℤˣ)) : ℝ :=
      ‖packet9UV_transferAmplitude D L (some (packet9BareProfileFourier J d j)) a‖
    let e : Option ((ℤ × ℤ) × ℤˣ) ≃ ((ℤ × ℤ) × ℤˣ) ⊕ Unit := Equiv.optionEquivSumPUnit _
    change Summable f
    apply e.symm.summable_iff.mp
    apply Summable.sum
    · let swap : ℤˣ × (ℤ × ℤ) ≃ (ℤ × ℤ) × ℤˣ := Equiv.prodComm _ _
      apply swap.summable_iff.mp
      let weight (p : ℤˣ × (ℤ × ℤ)) : ℝ :=
        ‖packet9BareProfileFourier J d j p.1 (packet8UVTransfer D L p.2) / (L : ℂ)^2‖
      change Summable weight
      exact (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
        ⟨fun w => packet9BareProfileFourier_sample_norm_summable D J d hL j w, (hasSum_fintype _).summable⟩
    · exact (hasSum_fintype _).summable

end TiltedIsing.Impl.RG.Weak51
