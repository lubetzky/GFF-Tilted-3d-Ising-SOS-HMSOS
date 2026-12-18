-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedWindingProfile
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingReadoutRevised
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingNormalization
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic

/-! # Normalizing the scalar winding atoms of an arbitrary seed

Seed port of `HmsosCanonicalSampledVacuumWindingNormalization`: the bodies are the canonical
ones with the planar kernel `w` replaced by a seed `δ₀` (child `sourceRGSeedMixedRunningChild`,
rescaled child `hmsosSampledShell_seedWindingRescaledChild`, atom
`hmsosSampledShell_seedWindingTaylorHistory`). The proofs are the canonical proofs.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Dimers Lozenge Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The scalar winding atom in unit covariance and rescaled child units.
The zero-image restriction is placed on the principal term so that both
terms can be summed over the same image type. -/
@[expose] noncomputable def hmsosSampledShell_seedVacuumNormalizedHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (cGram : ℝ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let pins := Finset.univ.image owner
    let Image := {δ : Fin (r + 1) → Γ // δ (owner 0) = 0 ∧ ∀ i ∉ pins, δ i = 0}
    HmsosSampledShellWindingPart → X → Image → ℂ :=
  fun part z δ =>
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let s := infraredScale D.shell j
    let pins := Finset.univ.image owner
    let child (i : Fin (r + 1)) :=
      let label := (Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm
      let word (k : Fin (d.family.words i).length) := z ((d.family.words i).get k)
      hmsosSampledShell_seedWindingRescaledChild D g H V δ₀ j τ (d.mask i)
        (fun k => e (label k).val) (fun k => (word k).1)
        (fun k => (word k).2 - (δ.val i).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g j)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    let fast (i : Fin (q + q)) := z (Fin.castAdd n i)
    let C := jetKernelOneStepCovariance J (fun i => ((fast i).1, ((fast i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G fast
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let lines := contractionCovarianceProduct C₀ h.2.val
    match part with
    | .principal => if δ.val = 0 then (∏ i, child i) * (lines * (I C - I C₀)) else 0
    | .long => if ∃ i ∈ pins, δ.val i ≠ 0 then (∏ i, child i) * (lines * I C) else 0

private theorem seedWinding_child_eq_rescaled
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ : ℝ)
    {n m : ℕ} (mask : (Fin n → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let s := infraredScale D.shell j
    hmsosSampledShell_planarVacuumChild τ ρ s
        (fun α x => sourceRGSeedMixedRunningChild D g H V δ₀ j mask α x e) α x =
      ((((ρ * Real.sqrt s : ℝ) : ℂ) ^ n / (n.factorial : ℂ))) *
        hmsosSampledShell_seedWindingRescaledChild D g H V δ₀ j τ mask e α x := by
  intro s
  unfold hmsosSampledShell_planarVacuumChild hmsosSampledShell_seedWindingRescaledChild jetWordOrder
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- In a fully contracted word the Gram power restores the child scale
and cancels the physical degree weight. This holds termwise for the
principal cofactor and for each long image. -/
theorem hmsosSampledShell_seedWindingHistory_norm_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {ρ cg : ℝ} (hρ : 0 < ρ) (hcg : 0 < cg)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let pins := Finset.univ.image owner
    let Image := {δ : Fin (r + 1) → Γ // δ (owner 0) = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let s := infraredScale D.shell j
    let physical (part : HmsosSampledShellWindingPart) (z : X) (δ : Image) :=
      hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cg d h e owner part z δ
    let factor := ((cg * s) ^ q / ((r + 1).factorial : ℝ)) *
      ∏ i, ((d.degree i + 2).factorial : ℝ)⁻¹
    ∀ (part : HmsosSampledShellWindingPart) (z : X) (δ : Image),
      (part = .principal → δ.val = 0) →
      ‖physical part z δ‖ =
        factor * ‖hmsosSampledShell_seedVacuumNormalizedHistory Γ D g H V δ₀ τ j cg d h e owner part z δ‖ := by
  intro role q n X pins Image s physical factor part z δ hδ
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  let F := fun i : Fin (r + 1) => d.degree i + 2
  let pref := (((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q) *
    sourceRGWickHistorySign d.family h
  let field (i : Fin (r + 1)) := ((ρ * Real.sqrt s : ℝ) : ℂ) ^ (F i) / ((F i).factorial : ℂ)
  have prefMass : ‖pref * ∏ i, field i‖ = factor := by
    have hSum : (∑ i, F i) = q + q := d.sum_degree_eq
    have hField : (∏ i, ((ρ * Real.sqrt s : ℝ) : ℂ) ^ F i) =
        ((ρ : ℂ) ^ 2 * (s : ℂ)) ^ q := by
      rw [Finset.prod_pow_eq_pow_sum, hSum, ← two_mul q, pow_mul]
      congr 1
      push_cast
      rw [mul_pow, ← Complex.ofReal_pow (Real.sqrt s), Real.sq_sqrt hs.le]
    dsimp only [field]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
    rw [hField, ← mul_assoc pref]
    dsimp only [pref]
    simp only [norm_mul, norm_sourceRGWickHistorySign, mul_one, norm_inv, norm_pow, norm_div,
      Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg hcg.le, Real.norm_of_nonneg hs.le, norm_prod]
    rw [mul_assoc (((r + 1).factorial : ℝ)⁻¹), ← mul_pow]
    rw [show cg / ρ ^ 2 * (ρ ^ 2 * s) = cg * s by field_simp]
    dsimp only [factor, F]
    ring
  have hProducts (x : (i : Fin (r + 1)) → Fin (d.family.words i).length → ℤ × ℤ) :
      (∏ i, hmsosSampledShell_planarVacuumChild τ ρ s
        (fun α y => sourceRGSeedMixedRunningChild D g H V δ₀ j (d.mask i) α y
          (fun k => e ((Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm k).val))
        (fun k => (z ((d.family.words i).get k)).1) (x i)) =
      (∏ i, field i) * ∏ i, hmsosSampledShell_seedWindingRescaledChild D g H V δ₀ j τ
        (d.mask i) (fun k => e ((Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm k).val)
        (fun k => (z ((d.family.words i).get k)).1) (x i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [seedWinding_child_eq_rescaled]
    apply congrArg (· * _)
    exact congrArg (fun k : ℕ => ((ρ * Real.sqrt s : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) (d.length i)
  have hNorm (u v a : ℂ) : ‖(pref * (u * v)) * a‖ = ‖pref * u‖ * ‖v * a‖ := by
    rw [show (pref * (u * v)) * a = (pref * u) * (v * a) by ac_rfl, norm_mul]
  cases part with
  | principal =>
    have hz := hδ rfl
    simp only [physical, hmsosSampledShell_seedWindingTaylorHistory,
      hmsosSampledShell_seedVacuumNormalizedHistory, hz, Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero,
      ite_true]
    rw [hProducts]
    rw [hNorm, prefMass]
  | long =>
    by_cases hl : ∃ i ∈ Finset.univ.image owner, δ.val i ≠ 0
    · simp only [physical, hmsosSampledShell_seedWindingTaylorHistory,
        hmsosSampledShell_seedVacuumNormalizedHistory, ite_eq_left hl]
      rw [hProducts]
      rw [hNorm, prefMass]
    · simp only [physical, hmsosSampledShell_seedWindingTaylorHistory,
        hmsosSampledShell_seedVacuumNormalizedHistory, ite_eq_right hl, norm_zero, mul_zero]

end TiltedIsing.Impl.RG

