-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointActualHistory
public import TiltedIsing.Impl.Transfer.WitnessEndpointScalarShells

/-! # Scalar shells of the actual marked trajectory -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The scalar-free part propagated using the same unmarked shell history as
`witnessEndpointShellHistory` (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointScalarFreeHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) : ℕ → Algebra d
  | 0 => Q₀ - (monomialBasis d).coord ∅ Q₀ • 1
  | j + 1 =>
    let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
    let ι := ExteriorAlgebra.map ((ξ j).prod (ψ j))
    let E := witnessEndpointGaussianStep (C j) ι (ι (Zj * IsNilpotent.exp (A j)))
      (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j)
    E - (monomialBasis d).coord ∅ E • 1

/-- The endpoint at every stopping index is its scalar-free trajectory plus
its initial scalar and the scalar increments of the actual unmarked shells.
No scalar is discarded when passing to the stopping readout. -/
theorem witnessEndpoint_actualHistory_eq_scalarShells_of_units {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (J : ℕ)
    (hunit : ∀ j < J, let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Zj * IsNilpotent.exp (A j)))) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let R := witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀
    let scalar := (monomialBasis d).coord ∅ Q₀ + ∑ j ∈ Finset.range J,
      (monomialBasis d).coord ∅ (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
        ((ExteriorAlgebra.map ((ξ j).prod (ψ j))) (Z j * IsNilpotent.exp (A j))) (R j))
    witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ J = R J + scalar • 1 ∧
      (monomialBasis d).coord ∅ (R J) = 0 := by
  have hscalar (u : ℂ) : (monomialBasis d).coord ∅ (u • 1) = u := by
    rw [map_smul, ← monomialBasis_empty d, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    constructor
    · change Q₀ = (Q₀ - (monomialBasis d).coord ∅ Q₀ • 1) + _
      exact (sub_add_cancel _ _).symm
    · change (monomialBasis d).coord ∅ (Q₀ - (monomialBasis d).coord ∅ Q₀ • 1) = 0
      rw [map_sub, hscalar, sub_self]
  | succ J ih =>
    have hp := ih (fun j hj => hunit j (Nat.lt_succ_of_lt hj))
    dsimp only at hp ⊢
    rw [witnessEndpointShellHistory, hp.1,
      witnessEndpointGaussianStep_add_scalar _ _ _ (hunit J (Nat.lt_succ_self J)),
      witnessEndpointScalarFreeHistory, Finset.sum_range_succ]
    constructor
    · simp only [add_smul, sub_eq_add_neg, neg_smul]
      abel
    · rw [map_sub, hscalar, sub_self]

/-- The stopping projection retains the accumulated scalar unchanged, while
projecting only the scalar-free remainder. This is the endpoint appearing in
the marked last-mode readout. -/
theorem witnessEndpoint_projectedActualHistory_eq_scalarShells_of_units {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (J : ℕ)
    (hunit : ∀ j < J, let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Zj * IsNilpotent.exp (A j)))) (project : Algebra d →ₐ[ℂ] Algebra 2) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let R := witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀
    let scalar := (monomialBasis d).coord ∅ Q₀ + ∑ j ∈ Finset.range J,
      (monomialBasis d).coord ∅ (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
        ((ExteriorAlgebra.map ((ξ j).prod (ψ j))) (Z j * IsNilpotent.exp (A j))) (R j))
    project (witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ J) = project (R J) + scalar • 1 := by
  rw [(witnessEndpoint_actualHistory_eq_scalarShells_of_units C ξ ψ A Z₀ Q₀ J hunit).1]
  simp only [map_add, map_smul, map_one]

end TiltedIsing.Impl.Transfer
