-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumRetainedIndex
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourEngineering
import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarSide

/-! # The finite vacuum increment on the native retained index -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The measured vacuum increment and the retained native vacuum sum use
the same index of nonempty marked vertex sets, complete degrees and
compatible colours. The measured order uses its original input chart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_sub_eq_retainedIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    (κ ρ s c : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) :
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    row K r - row 0 r =
      ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1),
        ∑ M : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
          ∑ y, hmsosSampledShell_vacuumColourEngineering Γ p.1 p.2.val u ρ c
            (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (p.1 i) (p.2.val i)
              (fun w => coeff (decide (i ∈ M.val), w))) y := by
  classical
  intro row u coeff
  let I := Fin (r + 1)
  let masks := (Finset.univ : Finset (Finset I)).filter Finset.Nonempty
  let flags := (Finset.univ : Finset (I → Bool)).filter (fun b => ∃ i, b i)
  let F := finsetEquivBoolFun (r + 1)
  have hmark (M : Finset I) (i : I) : F M i = decide (i ∈ M) := rfl
  let e : masks ≃ flags := F.subtypeEquiv (fun M => by
    simp only [masks, flags, Finset.mem_filter, Finset.mem_univ, true_and, hmark, decide_eq_true_eq]
    exact Finset.nonempty_def)
  let f (k : I → Fin d) (i : I) := (hmsosSampledShell_completeDegreeEquiv d (k i)).val
  let term (M : Finset I) (k : I → Fin d) (b : (i : I) → Fin (f k i + 2) → Bool) :=
    ∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c
      (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
        (fun w => coeff (decide (i ∈ M), w))) y
  have hColour (M : Finset I) (k : I → Fin d) :
      (∑ b, term M k b) = ∑ b : HmsosSampledShellVacuumColourFibre (f k), term M k b.val := by
    let test (b : (i : I) → Fin (f k i + 2) → Bool) :=
      let role := jetKernelOneStepInputRole (hmsosSampledShell_vacuumSelection (f k))
        (fun i l => jetKernelOneStepColorRepresentative (b i l))
      firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    have hzero (b) (hb : ¬ test b) : term M k b = 0 := by
      have hb' : ¬ firstTreeRoleCount
          (firstTreeChoiceRole (fun l =>
            let slot := (jetKernelOneStepInputEnum (fun i => 2 * ((k i).val + 1))).symm l
            b slot.1 slot.2) Finset.univ) .fastWhite = firstTreeRoleCount
          (firstTreeChoiceRole (fun l =>
            let slot := (jetKernelOneStepInputEnum (fun i => 2 * ((k i).val + 1))).symm l
            b slot.1 slot.2) Finset.univ) .fastBlack := by
        simpa only [test, hmsosSampledShell_vacuumInputRole_eq_choice,
          f, hmsosSampledShell_completeDegreeEquiv, Equiv.coe_fn_mk, Nat.mul_succ] using hb
      apply Finset.sum_eq_zero
      intro y _
      unfold hmsosSampledShell_vacuumColourEngineering
      dsimp only
      exact dite_eq_right hb'
    change _ = ∑ b : Subtype test, term M k b.val
    have hsum : (∑ b ∈ Finset.univ.filter test, term M k b) =
        ∑ b : Subtype test, term M k b.val :=
      Finset.sum_subtype _ (p := test)
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    rw [← hsum]
    exact (Finset.sum_subset (Finset.filter_subset _ _) (fun b _ hb =>
      hzero b (fun ht => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)))).symm
  rw [hmsosSampledShell_gridVacuumRow_sub_eq_colourEngineering Γ τ hτ grid site G j g hg
    κ ρ s c hρ hs hc U hU K r]
  change (∑ mark ∈ flags, _) = _
  rw [← Finset.sum_coe_sort flags, ← e.sum_comp]
  change (∑ M : masks, ∑ k, ∑ b, term M.val k b) = _
  let total (M : masks) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)) :=
    term M.val p.1 p.2.val
  calc
    _ = ∑ M : masks, ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1), total M p := by
      apply Finset.sum_congr rfl
      intro M _
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun k _ => hColour M.val k)
    _ = ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1), ∑ M : masks, total M p :=
      Finset.sum_comm
    _ = _ := rfl

end TiltedIsing.Impl.Transfer

end
