-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHasSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

/-! # Shell-zero scalar production on the prescribed comparison data -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_rescalePairing_one {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) :
    rescalePairing g 1 = g := by
  cases g
  simp [rescalePairing]

/-- The prescribed initial endpoint and primitive shell assumptions
give the one-sided absolute cutoff bound directly. The estimates may
use the wide input weights of the common item 5 reserve. -/
theorem Item5PrescribedExpansion.exists_vacuumCutoffMass_zero_le_of_admissible
    {D : KernelChart} (X : Item5PrescribedExpansion D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (e : PosWord)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hb : 0 < b) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
      (X.toPrimitive.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ K := by
  obtain ⟨hz, hO, _, _, _, hMass, hShell⟩ := hX
  have h : D.item5ShellControl 0 (X.oldPair 0) κ c₁ cΓ M := (hShell 0 (Nat.zero_le _)).2.2.2.2
  have hOld : Nonempty (JetKernelTreeShellControl (X.oldPair 0) κ (infraredScale D.shell 0) c₁ cΓ) := by
    cases hD : D.loc <;> simpa only [KernelChart.item5ShellControl, hD] using h
  have hPair : X.toPrimitive.paired 0 = X.oldPair 0 := by
    change rescalePairing (X.oldPair 0) (1 + (X.history 0).2) = _
    rw [hz, add_zero, item5_rescalePairing_one]
  obtain ⟨S⟩ := hOld
  exact X.toPrimitive.exists_vacuumCutoffMass_zero_le_of_endpointMass hValid hz e hb hρ
    hδ hδ₁ hsmall (hPair.symm ▸ S) hdegree ENNReal.ofReal_lt_top hO hMass

namespace Item5Observation

/-- At shell zero both one-sided scalar limits follow from admissibility.
The signed chronological scalar comparison uses the finite marked
sector bound at the common cutoff. -/
theorem hasSum_scalar_zero_of_admissible_and_finiteMass
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hbWide : 0 < bWide) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (hdegree : 4 * (Real.sqrt cΓ / bWide) ≤ 1 / 2)
    (m : ℕ) (p : Fin (m + 1) → CoefficientRgEdge)
    (κ b : ℝ) (hb : 0 < b) {C : ENNReal} (hC : C < ⊤) :
    (∀ F : Item5Cutoff,
      jointSectorMass (finiteMassKernel X.toPrimitive Y.toPrimitive F.1 F.2 hValid 0 0)
        κ b (infraredScale D.shell 1) 0 m ≤ C) →
    let e : PosWord := (p 0, List.ofFn (p ∘ Fin.succ))
    let o := Item5Observation.scalar e
    let A := addressChronological X.toPrimitive Y.toPrimitive 0 o
    HasSum (fun i : A.Supported => A.coefficient i.val)
      (production Y.toPrimitive 0 o - production X.toPrimitive 0 o) := by
  intro hmass e o A
  obtain ⟨KX, hKX, hXmass⟩ := X.exists_vacuumCutoffMass_zero_le_of_admissible hValid e hX
    hbWide hρ hδ hδ₁ hsmall hdegree
  obtain ⟨KY, hKY, hYmass⟩ := Y.exists_vacuumCutoffMass_zero_le_of_admissible hValid e hY
    hbWide hρ hδ hδ₁ hsmall hdegree
  exact hasSum_scalar_zero_of_finiteMass X.toPrimitive Y.toPrimitive hValid m p κ b hb hC
    hKX hKY hmass hXmass hYmass

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
