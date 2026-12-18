-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellRetainedMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareProjectedMass
import Mathlib.Tactic

/-! # Linear readout of the signed nonconstant winding contribution -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- A readout at the actual outgoing words bounds the signed selected
winding difference by its half-scale mass. The factorial, retained field
change and marked field factor are all included (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_retainedReadout_le_of_wordBound
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r sites : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ) (ζ : ℂ)
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (u : Fin (r + 1) → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ)
    {d : ℕ} (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (read : Algebra d →ₗ[ℂ] ℂ) (B : ℝ) :
    let Γ := torusFirstStepModePeriodLattice T
    let anchor := ((-torusFirstStepModeCoordinates x₀ : HexCoord) : Q[Γ])
    (∀ (α : Fin a.external → JetLeg) (x : Fin a.external → Q[Γ]),
      ‖read (ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)))‖ ≤
        B * witnessEndpointBareOutputWeight anchor κ ρ s ζ α x) →
    let Q := ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
      witnessEndpointBareShellDifferenceCoefficient a root pivot θ τ κ ρ s cGram
        y cut out Y x₀ bulk u marked G₀ J α x •
        ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))
    ‖((r + 1).factorial : ℂ)⁻¹ * read Q‖ ≤
      B * witnessEndpointBareShellRetainedMass a root pivot θ τ κ ρ s cGram ζ
        y cut out Y x₀ bulk u marked G₀ J := by
  intro Γ anchor hread Q
  unfold Q witnessEndpointBareShellRetainedMass
  simp only [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simp only [map_smul, smul_eq_mul]
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hread α x)
    (norm_nonneg (_ : ℂ))) (norm_nonneg (((r + 1).factorial : ℂ)⁻¹))).trans_eq ?_
  unfold witnessEndpointBareOutputWeight
  have hx : (Fin.cons anchor x : Fin (a.external + 1) → Q[Γ]) =
      (Fin.cases anchor x : Fin (a.external + 1) → Q[Γ]) := rfl
  rw [hx]
  ring

end TiltedIsing.Impl.Transfer
