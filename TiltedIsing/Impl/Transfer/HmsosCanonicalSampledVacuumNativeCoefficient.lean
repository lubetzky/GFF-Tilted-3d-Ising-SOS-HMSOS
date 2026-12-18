-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPlanarEngineering
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCombinatorics
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRunningChildTaylor
import Mathlib.Tactic.Ring

/-! # The native position coefficient on the canonical Taylor allocation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- At one complete native position word, summing the marked-set
coefficients gives exactly one contribution per labelled allocation
and signed Wick history, with the engineering and Taylor factors. -/
theorem hmsosSampledShell_nativeVacuumTaylor_eq_allocations
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {ρ cg : ℝ} (hρ : 0 < ρ) (hc : 0 < cg)
    {r m : ℕ} (t : SourceRGVacuumColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin (m + 1) → E) :
    let δ := sourceRGSourceFieldDifference D g H V (F := E)
      (coefficientRgFirstStepSourceField w D.shell.p) j
    (∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n α x) p 0 R) →
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    ∀ z : Fin (q + q) → JetLeg × (ℤ × ℤ),
    let Z := Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0)
    let M := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
    let s := infraredScale D.shell j
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGPairing D g j).value l v
    let J := jetKernelOneStepCovariance G z
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    let child (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a x => sourceRGMixedRunningChild D g H V w j (t.mask i) a x
          (fun l => (e (labels owner i l).val).val))
        (fun l => (Z ((t.family.words i).get l)).1)
        (fun l => (Z ((t.family.words i).get l)).2)
    (∑ b : M, coefficientRgSourceTaylorReadout
      (fun A => sourceRGRunningVacuumTerm D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A ⟨r, t, b, z⟩) e) =
      ∑ owner : Fin (m + 1) → Fin (r + 1),
        ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
          ((m + 1).factorial : ℂ)) *
        ((c * ∏ i, child owner i) *
          ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            renormalizedVertexBBFChannel t.family J h.1.val h.2.val) := by
  intro δ hSeries role q n z Z M s G J c labels child
  have hZ : jetKernelOneStepOccurrences z (fun i => (Fin.cast t.vacuum i).elim0)
      (fun i => (Fin.cast t.vacuum i).elim0) = Z := by
    unfold jetKernelOneStepOccurrences Z
    apply congrArg (Fin.append z)
    funext i
    exact (Fin.cast t.vacuum i).elim0
  let U := (sourceRGSourceFreeInput D g H V j).value
  let α (i : Fin (r + 1)) (l : Fin (t.family.words i).length) := (Z ((t.family.words i).get l)).1
  let x (i : Fin (r + 1)) (l : Fin (t.family.words i).length) := (Z ((t.family.words i).get l)).2
  let unit (i : Fin (r + 1)) :=
    hmsosSampledShell_planarVacuumChild τ ρ s (fun _ _ => 1) (α i) (x i)
  let ord (i : Fin (r + 1)) :=
    unit i * if t.mask i (α i) then U _ (α i) (x i) else 0
  let mark (i : Fin (r + 1)) (A : CoefficientRgFiniteSource E) :=
    unit i * if t.mask i (α i) then δ A _ (α i) (x i) else 0
  let W := ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
    renormalizedVertexBBFChannel t.family J h.1.val h.2.val
  have hMark (i : Fin (r + 1)) : AnalyticAt ℂ (mark i) 0 := by
    unfold mark
    split_ifs
    · obtain ⟨p, R, hp⟩ := hSeries _ (α i) (x i)
      exact analyticAt_const.fun_mul hp.analyticAt
    · exact analyticAt_const
  let term (b : M) (A : CoefficientRgFiniteSource E) :=
    (c * W) * ∏ i, if i ∈ b.val then mark i A else ord i
  have hTerm (b : M) : AnalyticAt ℂ (term b) 0 := by
    apply analyticAt_const.fun_mul
    apply Finset.univ.analyticAt_fun_prod
    intro i _
    split_ifs
    · exact hMark i
    · exact analyticAt_const
  have hRow (b : M) (A : CoefficientRgFiniteSource E) :
      sourceRGRunningVacuumTerm D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A ⟨r, t, b, z⟩ = term b A := by
    rw [hmsosSampledShell_runningVacuumTerm_eq_planarEngineering D g H V _ j A ⟨r, t, b, z⟩ τ hρ hc]
    change c * (_ * W) = (c * W) * _
    rw [mul_comm (_ : ℂ) W, ← mul_assoc]
    apply congrArg ((c * W) * ·)
    rw [hZ]
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ b.val
    · simp only [sourceRGRawMaskedInput, hi, ite_true, mark, unit,
        hmsosSampledShell_planarVacuumChild, mul_one, δ, s, α, x]
    · simp only [sourceRGRawMaskedInput, hi, ite_false, ord, unit, U,
        hmsosSampledShell_planarVacuumChild, mul_one, s, α, x]
  have hRows (b : M) :
      (fun A => sourceRGRunningVacuumTerm D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A ⟨r, t, b, z⟩) = term b := funext (hRow b)
  simp only [hRows]
  rw [← hmsosSampledShell_vacuumTaylorReadout_sum term hTerm e]
  change coefficientRgSourceTaylorReadout (fun A => ∑ b : M,
    (c * W) * ∏ i, if i ∈ b.val then mark i A else ord i) e = _
  refine (hmsosSampledShell_markedProductTaylor_eq_allocations ord mark hMark e (c * W)).trans ?_
  apply Finset.sum_congr rfl
  intro owner _
  have hChild (i : Fin (r + 1)) :
      coefficientRgSourceTaylorReadout (fun A => ord i + mark i A)
        (fun l => e (labels owner i l).val) = child owner i := by
    have he : (fun A => ord i + mark i A) = fun A => unit i *
        (if t.mask i (α i) then U _ (α i) (x i) + δ A _ (α i) (x i) else 0) := by
      funext A
      by_cases hm : t.mask i (α i)
      · simp only [ord, mark, hm, ite_true, mul_add]
      · simp only [ord, mark, hm, ite_false, mul_zero, add_zero]
    rw [he]
    obtain ⟨p, R, hp⟩ := hSeries _ (α i) (x i)
    have h := hmsosSampledShell_gaugedRunningChild_taylor_eq_intrinsic D g H V w j
      (t.mask i) (α i) (x i) (unit i) (fun l => e (labels owner i l).val) hp
    simpa only [U, δ, unit, child, hmsosSampledShell_planarVacuumChild, mul_one, α, x, Function.comp_def] using h
  rw [Finset.prod_congr rfl (fun i _ => hChild i)]
  change _ * ((c * W) * _) = _ * ((c * _) * W)
  ac_rfl

end TiltedIsing.Impl.Transfer

end
