-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
public import TiltedIsing.Impl.Transfer.WitnessLastModeMarkedReadout
import TiltedIsing.Impl.Grassmann.Even

/-! # The actual marked trajectory in an unmarked finite shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- The full endpoint obtained by repeatedly taking the marked
Gaussian quotient against the actual unmarked normalized history
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The initial scalar remains in this trajectory. -/
@[expose] noncomputable def witnessEndpointShellHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) : ℕ → Algebra d
  | 0 => Q₀
  | j + 1 =>
    let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
    let ι := ExteriorAlgebra.map ((ξ j).prod (ψ j))
    witnessEndpointGaussianStep (C j) ι (ι (Zj * IsNilpotent.exp (A j)))
      (witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ j)

/-- On every finite prefix of an even history, each propagated endpoint
is even and commutes with the unmarked partition. The same unmarked
moments supply the units through the stopping scale. -/
theorem witnessEndpointShellHistory_even_and_commutes_of_units {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (hQ₀ : GrassmannEven Q₀)
    (J : ℕ) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let Q := witnessEndpointShellHistory C ξ ψ A Z₀ Q₀
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j)))) →
    ∀ j ≤ J, GrassmannEven (Q j) ∧ Commute (Z j) (Q j) := by
  intro Z Q hZ hA j hj
  suffices h : GrassmannEven (Q j) from ⟨h, (hZ j hj).commute (Q j)⟩
  induction j with
  | zero => exact hQ₀
  | succ j ih =>
    have hj' := Nat.lt_of_succ_le hj
    obtain ⟨hnil, heven, hunit⟩ := hA j hj'
    exact witnessEndpoint_gaussianStep_even_of_even (C j) (ξ j) (ψ j) (A j) (Z j) (Q j)
      hunit hnil heven (hZ j hj'.le) (ih hj'.le)

/-- Recover invertibility of the shell moment from its vacuum and
connected readout. This supplies the denominator of the marked
quotient using the actual unmarked shell data. -/
theorem witnessShellMoment_isUnit_of_normalizedExp {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A Z : Algebra n) (W : Algebra d) (hW : IsNilpotent W) :
    let R := finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)
    grassmannScalarPart d R ≠ 0 →
    finiteVolumeNormalizedPartitionStep C ξ ψ A Z = IsNilpotent.exp W →
    IsUnit R := by
  intro R hv hZ
  change (grassmannScalarPart d R)⁻¹ • R = IsNilpotent.exp W at hZ
  have hR : R = grassmannScalarPart d R • IsNilpotent.exp W := by
    rw [← hZ, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rw [hR, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hv).map (algebraMap ℂ (Algebra d))).mul hW.isUnit_exp

set_option backward.isDefEq.respectTransparency false in
/-- Applying the chosen last-mode projection to the actual marked
trajectory gives the same prefactor and retained action as the
unmarked trajectory (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). Invertibility is derived
from the unmarked vacuum increments and nilpotent readouts. -/
theorem witnessMarkedLastMode_eq_of_normalizedExpHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A W : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (hQ₀ : GrassmannEven Q₀) (J : ℕ)
    (project : Algebra d →ₐ[ℂ] Algebra 2)
    (vacuum : ℕ → ℂ) (P₀ : ℂ) (H : Algebra 2) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    (∀ j ≤ J, Z j = IsNilpotent.exp (W j) ∧ IsNilpotent (W j) ∧ GrassmannEven (W j)) →
    (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j)) →
    (∀ j < J, grassmannScalarPart d (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j))) = Complex.exp (vacuum j)) →
    project (IsNilpotent.exp (W J)) = NormedSpace.exp H →
    let Q := witnessEndpointShellHistory C ξ ψ A Z₀ Q₀
    let P := P₀ * Complex.exp (∑ j ∈ Finset.range J, vacuum j)
    ∀ t : ℂ, P₀ * berezin 2 (project
      (witnessUnnormalizedShellHistory C ξ ψ A (Z₀ + t • (Q₀ * Z₀)) J)) =
        P * berezin 2 (NormedSpace.exp H * (1 + t • project (Q J))) := by
  intro Z hZ hA hv hread Q P t
  have hunit j (hj : j < J) : IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j))) := by
    obtain ⟨heq, hnil, -⟩ := hZ (j+1) (Nat.succ_le_of_lt hj)
    have hscalar := hv j hj
    apply witnessShellMoment_isUnit_of_normalizedExp (C j) (ξ j) (ψ j) (A j) (Z j) _ hnil
    · rw [hscalar]
      exact Complex.exp_ne_zero _
    · exact heq
  have hZeven j (hj : j ≤ J) : GrassmannEven (Z j) := by
    obtain ⟨heq, hnil, heven⟩ := hZ j hj
    rw [heq, grassmannEven_iff_parityMap, IsNilpotent.map_exp hnil,
      (grassmannEven_iff_parityMap (W j)).mp heven]
  have hc := witnessEndpointShellHistory_even_and_commutes_of_units C ξ ψ A Z₀ Q₀ hQ₀ J
    hZeven (fun j hj => ⟨(hA j hj).1, (hA j hj).2, hunit j hj⟩)
  have hproject : project (Z J) = NormedSpace.exp H := by
    rw [(hZ J le_rfl).1]
    exact hread
  exact witnessMarkedLastMode_eq_of_shellHistory C ξ ψ A Z₀ Q₀ Q rfl J project vacuum P₀ H
    hunit (fun _ _ => rfl) (fun j hj => (hc j hj).2) hv hproject t

end TiltedIsing.Impl.Transfer
