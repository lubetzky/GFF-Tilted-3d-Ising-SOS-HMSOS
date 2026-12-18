-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedQuartic

/-! # Finite prefixes of the joint stopped ordinary induction -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A completed ordinary shell on the joint trajectory. -/
@[expose] noncomputable def StagedOrdinaryJointEdgeAt
    (w : Window) (g : ℝ) (j : ℕ) (qNext : ℂ)
    (v p v' p' : ∀ l : SectorWord 0, VM l.1 0)
    (u u' : ℝ → ∀ l : SectorWord 0, VM l.1 0) : Prop :=
  let U := finiteWindowOrdinaryAsPlaneWords v
  let V := finiteWindowOrdinaryAsPlaneWords p
  let z := zAt w g j
  let z' := zAt w g (j+1)
  let cut (lab : NativePositionLocalLabel 0) := finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab
  let a (lab : NativePositionLocalLabel 0) := (∑' i, cut lab i) - finiteWindowKineticContacts z' 0 lab
  (∀ lab, Summable (cut lab)) ∧
  qNext = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * a (.inr nativePositionLocalQuarticColors) ∧
  StagedOrdinaryGroupedPlaneStep w.D z (1+z') j U a v' ∧
  StagedOrdinaryGroupedPlaneStep w.D z (1+z') j V a p' ∧
  ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B,
    StagedOrdinaryAuxiliaryStep w g B hB j (u B) (u' B) ∧
      scalarPart (step w B j z (ordinary w g j B)) ≠ 0

/-- A finite prefix carries the joint receiving state at every positive
depth and the forcing data at every completed shell. -/
structure StagedOrdinaryJointPrefixAt
    (w : Window) (g κ κ' ρ ρplus ε η F : ℝ) (cap x δ : ℝ≥0∞) (J : ℕ)
    (q : ℕ → ℂ) (v pure : ℕ → ∀ l : SectorWord 0, VM l.1 0)
    (u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0) : Prop where
  rows : ∀ j, 0 < j → j ≤ J → StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus j cap x q (v j) (pure j) (u j)
  guards : ∀ j ≤ J, ‖q j‖ ≤ ε ∧ ‖zAt w g j‖ ≤ min η (1/201)
  edges : ∀ j < J, StagedOrdinaryJointEdgeAt w g j (q (j+1)) (v j) (pure j) (v (j+1)) (pure (j+1))
    (u j) (u (j+1))
  difference : ∀ j, 0 < j → j ≤ J →
    nativeJetPlaneFamilyMass (fun l : SectorWord 0 => l.1) κ' ρ (stagedScale j) (stagedScale j)
      (fun l => selectedPlaneDirections ∘ l.2.1) (v j-pure j) ≤
      δ * ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ)))^(j-1)
  forcing : ∀ j < J,
    let z := zAt w g
    let σ := (2 : ℝ)^(-(3/4 : ℝ))
    ‖z (j+1) - criticalComplexPrefixScalar w.D j (fun k => q k, fun k => z k)‖ ≤ F*|g| *σ^j ∧
    ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta w.D j
      (fun k => q k, fun k => z k)‖ ≤ F*|g| *σ^j

/-- Appending a completed shell preserves the whole joint prefix.
Only the new index of each calendar is assigned by the update. -/
theorem StagedOrdinaryJointPrefixAt.succ_of_completedShell
    {w : Window} {g κ κ' ρ ρplus ε η F : ℝ} {cap x δ : ℝ≥0∞} {J : ℕ}
    {q : ℕ → ℂ} {v pure : ℕ → ∀ l : SectorWord 0, VM l.1 0}
    {u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0}
    (h : StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ J q v pure u)
    (hJ : 0 < J)
    (qNext : ℂ) (v' p' : ∀ l : SectorWord 0, VM l.1 0)
    (u' : ℝ → ∀ l : SectorWord 0, VM l.1 0) :
    let q' := Function.update q (J+1) qNext
    let σ := (2 : ℝ)^(-(3/4 : ℝ))
    let z := zAt w g
    let mass (j : ℕ) := nativeJetPlaneFamilyMass (fun l : SectorWord 0 => l.1) κ' ρ
      (stagedScale j) (stagedScale j) (fun l => selectedPlaneDirections ∘ l.2.1)
    StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus (J+1) cap x q' v' p' u' →
    StagedOrdinaryJointEdgeAt w g J qNext (v J) (pure J) v' p' (u J) u' →
    ‖qNext‖ ≤ ε → ‖z (J+1)‖ ≤ min η (1/201) →
    mass (J+1) (v'-p') ≤ ENNReal.ofReal σ * mass J (v J-pure J) →
    ‖z (J+1) - criticalComplexPrefixScalar w.D J (fun k => q' k, fun k => z k)‖ ≤ F*|g| *σ^J →
    ‖(qNext - q J) - coefficientRgPrescribedReferencePrefixBeta w.D J
      (fun k => q' k, fun k => z k)‖ ≤ F*|g| *σ^J →
    StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ (J+1) q'
      (Function.update v (J+1) v') (Function.update pure (J+1) p') (Function.update u (J+1) u') := by
  intro q' σ z mass hRows hEdge hQ hZ hDiff hFZ hFQ
  have hNe (k : ℕ) (hk : k ≤ J) : k ≠ J+1 := by omega
  have hOld (k : ℕ) (hk : k ≤ J) : q k = q' k := by simp [q',hNe k hk]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k hk hle
    rcases Nat.lt_or_eq_of_le hle with hlt | hEq
    · have hkle := Nat.le_of_lt_succ hlt
      have hBase := (h.rows k hk hkle).congr_quartic_prefix (fun l hl => hOld l (hl.trans hkle))
      simpa only [Function.update_of_ne (hNe k hkle)] using hBase
    · subst k
      simpa only [Function.update_self] using hRows
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | hEq
    · rw [← hOld k (Nat.le_of_lt_succ hlt)]
      exact h.guards k (Nat.le_of_lt_succ hlt)
    · subst k
      exact ⟨by simpa only [q', Function.update_self] using hQ,hZ⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hEq
    · have hPre := Nat.le_of_lt hlt
      have hNext := Nat.succ_le_of_lt hlt
      rw [← hOld (k+1) hNext]
      simpa only [Function.update_of_ne (hNe k hPre),Function.update_of_ne (hNe (k+1) hNext)] using h.edges k hlt
    · subst k
      simpa only [Function.update_of_ne (hNe J le_rfl),Function.update_self,q'] using hEdge
  · intro k hk hle
    rcases Nat.lt_or_eq_of_le hle with hlt | hEq
    · have hkle := Nat.le_of_lt_succ hlt
      simpa only [Function.update_of_ne (hNe k hkle)] using h.difference k hk hkle
    · subst k
      simp only [Function.update_self, Nat.add_sub_cancel]
      refine (hDiff.trans (mul_le_mul' le_rfl (h.difference J hJ le_rfl))).trans_eq ?_
      calc
        _ = δ * ENNReal.ofReal σ^((J-1)+1) := by rw [pow_succ]; ac_rfl
        _ = δ * ENNReal.ofReal σ^J := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hJ)]
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hEq
    · have hCal : (fun l : Fin (k+1) => q' l) = (fun l : Fin (k+1) => q l) := by
        funext l
        exact (hOld l ((Nat.le_of_lt_succ l.isLt).trans hlt.le)).symm
      rw [hCal, ← hOld k hlt.le, ← hOld (k+1) (Nat.succ_le_of_lt hlt)]
      exact h.forcing k hlt
    · subst k
      rw [← hOld J le_rfl]
      simpa only [q',Function.update_self] using And.intro hFZ hFQ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
