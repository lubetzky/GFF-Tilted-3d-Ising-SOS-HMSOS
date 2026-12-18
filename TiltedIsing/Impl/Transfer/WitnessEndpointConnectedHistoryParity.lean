-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedHistory
import TiltedIsing.Impl.Grassmann.Even

/-! # Parity along the scalar-free endpoint history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- The actual scalar-free endpoint remains even along a finite prefix of
an even unmarked history. Subtracting the vacuum coefficient preserves parity
at every shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_scalarFreeHistory_even_of_units {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (hQ : GrassmannEven Q₀)
    (J : ℕ)
    (hZ : ∀ j < J, GrassmannEven (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j))
    (hA : ∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j)))) :
    ∀ j ≤ J, GrassmannEven (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j) := by
  have subtractScalar (E : Algebra d) (hE : GrassmannEven E) :
      GrassmannEven (E - (monomialBasis d).coord ∅ E • 1) := by
    have hs : GrassmannEven ((monomialBasis d).coord ∅ E • (1 : Algebra d)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact grassmannEven_algebraMap _ _
    simpa only [sub_eq_add_neg, neg_smul, one_smul] using hE.add (hs.smul (-1 : ℂ))
  intro j hj
  induction j with
  | zero => exact subtractScalar Q₀ hQ
  | succ j ih =>
    have hj' : j < J := Nat.lt_of_succ_le hj
    obtain ⟨hnil, heven, hunit⟩ := hA j hj'
    apply subtractScalar
    exact witnessEndpoint_gaussianStep_even_of_even (C j) (ξ j) (ψ j) (A j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j)
      (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j)
      hunit hnil heven (hZ j hj') (ih hj'.le)

set_option backward.isDefEq.respectTransparency false in
/-- The parity hypothesis of the connected readout follows from the actual
prior history and the even shell data, rather than being imposed on the
output of that shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_connectedHistory_hasDerivAt_of_evenHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (hQ : GrassmannEven Q₀)
    (j : ℕ) (V : Algebra d)
    (hZeven : ∀ k ≤ j, GrassmannEven (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ k))
    (hA : ∀ k ≤ j, IsNilpotent (A k) ∧ GrassmannEven (A k) ∧
      IsUnit (finiteVolumeShellMoment (C k) (ξ k) (ψ k)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ k * IsNilpotent.exp (A k))))
    (hV : GrassmannEven V) (hV₀ : grassmannScalarPart d V = 0)
    (hZ : finiteVolumeNormalizedPartitionStep (C j) (ξ j) (ψ j) (A j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j) = IsNilpotent.exp V) :
    HasDerivAt (fun t : ℂ => finiteVolumeConnectedInteraction
      (finiteVolumeNormalizedPartitionStep (C j) (ξ j) (ψ j) (A j)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j + t •
          (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j *
            finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j))))
      (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ (j + 1)) 0 := by
  have hR := witnessEndpoint_scalarFreeHistory_even_of_units C ξ ψ A Z₀ Q₀ hQ (j + 1)
    (fun k hk => hZeven k (Nat.le_of_lt_succ hk))
    (fun k hk => hA k (Nat.le_of_lt_succ hk)) j (Nat.le_succ j)
  obtain ⟨hnil, heven, hunit⟩ := hA j le_rfl
  apply witnessEndpoint_connectedHistory_hasDerivAt_of_exp C ξ ψ A Z₀ Q₀ j V hunit hV hV₀ hZ
  exact witnessEndpoint_gaussianStep_even_of_even (C j) (ξ j) (ψ j) (A j)
    (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j)
    (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j)
    hunit hnil heven (hZeven j le_rfl) hR

end TiltedIsing.Impl.Transfer
