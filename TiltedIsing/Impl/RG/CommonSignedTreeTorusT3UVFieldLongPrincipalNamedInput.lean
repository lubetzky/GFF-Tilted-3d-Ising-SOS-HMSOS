-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs

/-! # Long principal S-8 input from the signed finite-section bound -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- A budget for the principal row gives the named S-8 input when the source
sign is identified at positive orders and even degrees. The producer's
extra negation has no effect on the absolute budget. -/
theorem longPrincipalInput_of_rowMass
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (κ ρ Cd cd rate budget : ℝ)
    (principal : ∀ β : ℝ, (d : Data β) →
      (ℕ × Finset HexVertex) → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℂ)
    (hRows : ∀ β d t k j, Even (j.1 + 2) →
      -(rows β d).longPrincipal t (k + 1) j = principal β d t k j)
    (hMass : ∀ᶠ β in atTop, ∀ d : Data β,
      uvSectionS8MassAt T s κ ρ Cd cd rate β d budget
        (fun t k j => match k with
          | 0 => 0
          | k + 1 => if Even (j.1 + 2) then -principal β d t k j else 0)) :
    LongPrincipalInput P T rows κ ρ Cd cd rate budget := by
  filter_upwards [hMass] with β hβ
  intro d I
  filter_upwards [hβ d I] with t ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) ht
  rintro ⟨k, j⟩ _
  congr 1
  cases k with
  | zero => simp [uvSectionS8Component]
  | succ k =>
    by_cases he : Even (j.1 + 2)
    · have hc : uvSectionS8RawComponent (rows β d) 2 t (k + 1) j =
          -(rows β d).longPrincipal t (k + 1) j := rfl
      simp only [uvSectionS8Component, Nat.succ_ne_zero, ite_false, ite_eq_left he, hc,
        hRows β d t k j he, norm_neg]
    · simp only [uvSectionS8Component, Nat.succ_ne_zero, ite_false, ite_eq_right he]

end TiltedIsing.Impl.RG.Packet3
