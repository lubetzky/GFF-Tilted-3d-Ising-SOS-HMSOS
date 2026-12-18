-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCoordinates
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedVacuumMeasuredHistoryTable
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCombinatorics

/-! # The measured complete-word coefficient on the signed allocations -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The positive Taylor coefficient of the literal measured complete
colour is the signed sum of the canonical allocations, on the table
of child words that satisfy that colour. -/
theorem hmsosSampledShell_measuredVacuumTaylor_eq_allocations
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {r d m : ℕ}
    (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (κ ρ s cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hP : ∀ q, AnalyticAt ℂ (fun A => P A q) 0) (e : Fin (m + 1) → E) :
    let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let Y := (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]
    let keep (y : Y) := ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    let f (y : Y) (i : Fin (r + 1)) (A : CoefficientRgFiniteSource E) :=
      (hmsosSampledFiniteMixedWeight Γ s ρ ⟨p.1 i, y i⟩ : ℂ) *
        (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V 0 (false, ⟨p.1 i, y i⟩) +
          P A ⟨p.1 i, y i⟩)
    let value (y : Y) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      coefficientRgSourceTaylorReadout (f y i) (fun l => e (labels owner i l).val)
    let J (y : Y) := jetKernelOneStepCovariance u
      (hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × Q[Γ]) y ∘ Fin.castAdd n)
    coefficientRgSourceTaylorReadout
      (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P) e =
      ∑ y : Y, if keep y then
        ∑ owner : Fin (m + 1) → Fin (r + 1),
          ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
            ((m + 1).factorial : ℂ)) *
          ((c * ∏ i, value y owner i) *
            ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
              renormalizedVertexBBFChannel t.family (J y) h.1.val h.2.val)
        else 0 := by
  intro t role q n Y keep c labels f value J
  let M := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
  let W (y : Y) := ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
    renormalizedVertexBBFChannel t.family (J y) h.1.val h.2.val
  let wt (y : Y) (i : Fin (r + 1)) : ℂ := hmsosSampledFiniteMixedWeight Γ s ρ ⟨p.1 i, y i⟩
  let O (y : Y) (i : Fin (r + 1)) := wt y i *
    hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V 0 (false, ⟨p.1 i, y i⟩)
  let P' (y : Y) (i : Fin (r + 1)) (A : CoefficientRgFiniteSource E) := wt y i * P A ⟨p.1 i, y i⟩
  let Row (y : Y) (A : CoefficientRgFiniteSource E) :=
    if keep y then ∑ b : M, (c * W y) * ∏ i, if i ∈ b.val then P' y i A else O y i
    else 0
  have hRow : hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P =
      fun A => ∑ y, Row y A := by
    funext A
    unfold hmsosSampledShell_measuredVacuumColour
    dsimp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [hmsosSampledShell_vacuumColourEngineering_eq_native]
    by_cases hy : keep y
    · simp only [Row, ite_eq_left hy]
      apply Finset.sum_congr rfl
      intro b _
      have hChild (i : Fin (r + 1)) :
          hmsosSampledShell_vacuumColourChild Γ ρ s (p.1 i) (p.2.val i)
            (fun word => hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V (P A)
              (decide (i ∈ b.val), word)) (y i) =
            if i ∈ b.val then P' y i A else O y i := by
        have hi : ∀ l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l := hy i
        unfold hmsosSampledShell_vacuumColourChild
        rw [ite_eq_left hi]
        by_cases hb : i ∈ b.val <;>
          simp only [hb, decide_true, decide_false, ite_true, ite_false,
            hmsosSampledShell_completeInputCoefficient, Bool.false_eq_true, O, P', wt]
      rw [Finset.prod_congr rfl (fun i _ => hChild i)]
      change c * (_ * W y) = (c * W y) * _
      ac_rfl
    · simp only [Row, ite_eq_right hy]
      obtain ⟨i, hi⟩ : ∃ i, ¬ ∀ l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l :=
        not_forall.mp hy
      apply Finset.sum_eq_zero
      intro b _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul, mul_zero]
  have hP' (y : Y) (i : Fin (r + 1)) : AnalyticAt ℂ (P' y i) 0 :=
    analyticAt_const.fun_mul (hP ⟨p.1 i, y i⟩)
  have hAnalytic (y : Y) : AnalyticAt ℂ (Row y) 0 := by
    unfold Row
    split_ifs
    · apply Finset.univ.analyticAt_fun_sum
      intro b _
      apply analyticAt_const.fun_mul
      apply Finset.univ.analyticAt_fun_prod
      intro i _
      split_ifs
      · exact hP' y i
      · exact analyticAt_const
    · exact analyticAt_const
  rw [hRow, hmsosSampledShell_vacuumTaylorReadout_sum _ hAnalytic e]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : keep y
  · simp only [Row, ite_eq_left hy]
    refine (hmsosSampledShell_markedProductTaylor_eq_allocations
      (O y) (P' y) (hP' y) e (c * W y)).trans ?_
    apply Finset.sum_congr rfl
    intro owner _
    have he (i : Fin (r + 1)) : (fun A => O y i + P' y i A) = f y i := by
      funext A
      exact (mul_add _ _ _).symm
    simp only [he, ← mul_assoc]
    change _ * W y * _ = _ * _ * W y
    ac_rfl
  · simp only [Row, ite_eq_right hy, coefficientRgSourceTaylorReadout,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, zero_apply, mul_zero]

end TiltedIsing.Impl.Transfer

end
