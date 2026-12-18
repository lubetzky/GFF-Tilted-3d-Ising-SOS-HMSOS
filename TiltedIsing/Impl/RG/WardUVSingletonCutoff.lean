-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVCoordinateCutoff
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Single source directions of the signed UV restart -/

public section

open Filter
open scoped SchwartzMap NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem oneSourceDerivative (f : ℂ → ℂ) :
    gmt20MixedDerivative (fun t : Fin 1 → ℂ => f (t 0)) = deriv f 0 := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  change gmt20MixedDerivative (f ∘ e) = deriv f 0
  rw [gmt20MixedDerivative, iteratedFDeriv_one_apply, e.comp_right_fderiv]
  change fderiv ℂ f 0 1 = deriv f 0
  exact fderiv_apply_one_eq_deriv

/-- Restricting to one labelled source preserves the supported-profile UV radius.
The derivative of each retained nonempty coordinate converges on that disc. -/
theorem packet8WardUV_coord_singletonDerivative_tendsto_on_disc
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∃ R : ℝ≥0, 0 < R ∧ ∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
        ∀ (d : ℤˣ → ℂ) (g : ℂ), ‖g‖₊ < R →
        let F := packet9BareProfileFourier J d
        ∀ (i : Fin m) (S : Finset (Fin (4 * irDim c L))), S ≠ ∅ →
          Tendsto (fun N : ℤ => deriv (fun s => (basis _).coord S
            (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
              g F L N (Pi.single i s)))) 0) atTop
            (𝓝 (deriv (fun s => (basis _).coord S
              (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
                g F L (Pi.single i s))) 0)) := by
  classical
  intro c P
  obtain ⟨R, hR, hCutoff⟩ := packet8WardUV_coord_mixedDerivative_tendsto_on_disc D ε hε hsmall
  refine ⟨R, hR, ?_⟩
  intro L hL hSide m r J hJ d g hg F i S hS
  let Ji : Fin 1 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ => J i
  let Fi := packet9BareProfileFourier Ji d
  have hJi : Packet9FourierSupportedIn r Ji := fun _ => hJ i
  have hWeight (N : ℤ) (t : Fin 1 → ℂ) :
      gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g Fi L N t =
        gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N (Pi.single i (t 0)) := by
    unfold gmt20SignedUVWeight
    congr 4
    simp only [gmt20SignedUVSourceTerm, Fin.sum_univ_one]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      rfl
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_smul]
    · simp
  have hPotential (t : Fin 1 → ℂ) :
      gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g Fi L t =
        gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L (Pi.single i (t 0)) := by
    simp only [gmt20SignedUVPotential, hWeight]
  have h := hCutoff hL hSide hJi d g hg S hS
  change Tendsto (fun N => gmt20MixedDerivative (fun t => (basis _).coord S
    (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g Fi L N t))))
    atTop (𝓝 (gmt20MixedDerivative (fun t => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g Fi L t)))) at h
  simp only [hWeight, hPotential] at h
  convert h using 1
  · funext N
    exact (oneSourceDerivative (fun s => (basis _).coord S
      (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        g F L N (Pi.single i s))))).symm
  · exact congrArg nhds (oneSourceDerivative (fun s => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
        g F L (Pi.single i s)))).symm

end TiltedIsing.Impl.RG.Weak51
