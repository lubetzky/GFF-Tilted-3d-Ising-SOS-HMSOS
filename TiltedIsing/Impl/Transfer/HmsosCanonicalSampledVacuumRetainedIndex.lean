-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTaylor
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedChoice
import Mathlib.Tactic

/-! # Numbered complete degrees for the retained planar vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- A complete vacuum contraction selects every field for the covariance.
No vertex retains a field (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def hmsosSampledShell_vacuumSelection {r : ℕ} (f : Fin r → ℕ) :
    JetKernelOneStepSelections (fun i => f i + 2) (fun _ => 0) :=
  fun _ => ⟨∅, Finset.card_empty⟩

/-- The colour test on the ordered measured vacuum slots is the test on
the field-free native datum with the same degrees and colours. -/
theorem hmsosSampledShell_vacuumInputRole_eq_choice {r : ℕ} (f : Fin r → ℕ)
    (b : (i : Fin r) → Fin (f i + 2) → Bool) :
    let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm
    jetKernelOneStepInputRole (hmsosSampledShell_vacuumSelection f)
      (fun i j => jetKernelOneStepColorRepresentative (b i j)) =
        firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ := by
  intro slot
  funext j
  change (if (slot j).2 ∈ (∅ : Finset (Fin (f (slot j).1 + 2))) then FirstTreeFieldRole.external
    else if (jetKernelOneStepColorRepresentative (b (slot j).1 (slot j).2)).1.val % 2 = 0 then
      FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
  cases h : b (slot j).1 (slot j).2 <;>
    simp [firstTreeChoiceRole, jetKernelOneStepColorRepresentative, h]

/-- For fixed complete degrees there is one choice of ordered colours
for each compatible vacuum Wick datum. -/
abbrev HmsosSampledShellVacuumColourFibre {r : ℕ} (f : Fin r → ℕ) :=
  {b : (i : Fin r) → Fin (f i + 2) → Bool //
    let role := jetKernelOneStepInputRole (hmsosSampledShell_vacuumSelection f)
      (fun i j => jetKernelOneStepColorRepresentative (b i j))
    firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack}

private def sampledVacuum_colourFibreEquiv {r : ℕ} (hr : 0 < r) (f : Fin r → ℕ)
    (he : ∀ i, Even (f i + 2)) :
    HmsosSampledShellVacuumColourFibre f ≃ {D : SourceRGVacuumColorDatum r // D.degree = f} where
  toFun b := ⟨{
    arity_pos := hr
    degree := f
    retained := fun _ => 0
    selection := hmsosSampledShell_vacuumSelection f
    color := b.val
    balanced := b.property
    vacuum := by rw [jetKernelOneStepInputRole_external_count]; simp
    even := he }, rfl⟩
  invFun := by
    rintro ⟨D, hD⟩
    subst f
    have hr₀ : D.retained = fun _ => 0 := funext D.retained_eq_zero
    refine ⟨D.color, ?_⟩
    cases D with
    | mk arity deg ret S b hbal hv hev =>
      dsimp only at hr₀ ⊢
      subst ret
      have hsel : S = hmsosSampledShell_vacuumSelection deg := by
        funext i
        exact Subtype.ext (Finset.card_eq_zero.mp (S i).property)
      rw [← hsel]
      exact hbal
  left_inv b := by
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨D, hD⟩
    apply vacuumDegreeFiber_color_injective f
    subst f
    rfl

/-- At a finite grid, the retained vacuum index numbers each incoming
field degree from two through twice the grid dimension. The remaining
choice is the complete ordered colour assignment (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
abbrev HmsosSampledShellVacuumRetainedIndex (d r : ℕ) :=
  Σ k : Fin r → Fin d, HmsosSampledShellVacuumColourFibre
    (fun i => (hmsosSampledShell_completeDegreeEquiv d (k i)).val)

noncomputable instance hmsosSampledShellVacuumRetainedIndexFintype (d r : ℕ) :
    Fintype (HmsosSampledShellVacuumRetainedIndex d r) := by
  unfold HmsosSampledShellVacuumRetainedIndex HmsosSampledShellVacuumColourFibre
  infer_instance

/-- The numbered field degrees and compatible colours enumerate exactly
the native vacuum data retained on the physical grid. In particular no
extra selected-subset factor enters the scalar row. -/
noncomputable def hmsosSampledShell_vacuumRetainedIndexEquiv {r : ℕ}
    (hr : 0 < r) (d : ℕ) :
    HmsosSampledShellVacuumRetainedIndex d r ≃
      {D : SourceRGVacuumColorDatum r // ∀ i, D.degree i + 2 ≤ 2 * d} := by
  let P (f : Fin r → ℕ) := ∀ i, Even (f i + 2) ∧ f i + 2 ≤ 2 * d
  let eDeg : (Fin r → Fin d) ≃ {f // P f} :=
    (Equiv.piCongrRight (fun _ : Fin r => hmsosSampledShell_completeDegreeEquiv d)).trans
      Equiv.subtypePiEquivPi.symm
  let eFibre (k : Fin r → Fin d) := sampledVacuum_colourFibreEquiv hr (eDeg k).val
    (fun i => ((eDeg k).property i).1)
  let eData : (Σ f : {f // P f}, {D : SourceRGVacuumColorDatum r // D.degree = f.val}) ≃
      {D : SourceRGVacuumColorDatum r // ∀ i, D.degree i + 2 ≤ 2 * d} :=
    { toFun := fun z => ⟨z.2.val, fun i => z.2.property.symm ▸ ((z.1.property i).2)⟩
      invFun := fun z => ⟨⟨z.val.degree, fun i => ⟨z.val.even i, z.property i⟩⟩, z.val, rfl⟩
      left_inv := by
        rintro ⟨⟨f, hf⟩, ⟨D, hD⟩⟩
        dsimp only at hD
        subst f
        rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongr eDeg eFibre).trans eData

private theorem sampledVacuum_tsum_on_degreeSubtype
    {I Y : Type*} [Fintype Y] (X : I → Type*) (keep : I → Prop) [DecidablePred keep]
    (e : Y ≃ Subtype keep) (f : (Σ i, X i) → ℂ) (hf : Summable fun u => ‖f u‖) :
    (∑' u, if keep u.1 then f u else 0) =
      ∑ y : Y, ∑' x : X (e y).val, f ⟨(e y).val, x⟩ := by
  let S : Set (Σ i, X i) := {u | keep u.1}
  let U := Σ y : Y, X (e y).val
  let F : U ≃ S :=
    (Equiv.sigmaCongr e (fun y => Equiv.refl (X (e y).val))).trans
      (Equiv.subtypeSigmaEquiv X keep).symm
  have hS : Summable (fun u : S => ‖f u.val‖) := hf.subtype S
  have hU : Summable (fun u : U => f (F u).val) := F.summable_iff.mpr hS.of_norm
  have hInd (u : Σ i, X i) : (if keep u.1 then f u else 0) = S.indicator f u := by
    by_cases hu : keep u.1
    · rw [ite_eq_left hu, Set.indicator_of_mem (show u ∈ S from hu)]
    · rw [ite_eq_right hu, Set.indicator_of_notMem (show u ∉ S from hu)]
  calc
    _ = ∑' u : S, f u.val := (tsum_congr hInd).trans (tsum_subtype S f).symm
    _ = ∑' u : U, f (F u).val := (F.tsum_eq (fun u : S => f u.val)).symm
    _ = _ := by
      rw [hU.tsum_sigma, tsum_fintype]
      exact Finset.sum_congr rfl (fun y _ => tsum_congr (fun x => rfl))

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the native vacuum series at one connected order to the
complete field degrees available on the grid. Under its certified absolute
convergence, this is the finite sum over the numbered measured degrees and
compatible colours, with the full signed planar position sums inside
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningVacuumRetained_eq_sum
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) {E : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource E → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource E) (d r : ℕ)
    (hAbs : Summable (fun u => ‖sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u‖)) :
    let X (p : SourceRGVacuumColorDatum (r + 1)) :=
      Σ _ : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
        let q := firstTreeRoleCount (jetKernelOneStepInputRole p.selection
          (fun i k => jetKernelOneStepColorRepresentative (p.color i k))) .fastBlack
        Fin (q + q) → JetLeg × (ℤ × ℤ)
    let f (u : Σ p, X p) := sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A ⟨r, u⟩
    let e := hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d
    (∑' u, if ∃ i, 2 * d < u.1.degree i + 2 then 0 else f u) =
      ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1), ∑' x : X (e p).val, f ⟨(e p).val, x⟩ := by
  classical
  intro X f e
  let keep (p : SourceRGVacuumColorDatum (r + 1)) : Prop := ∀ i, p.degree i + 2 ≤ 2 * d
  have hf : Summable (fun u => ‖f u‖) :=
    ((summable_sigma_of_nonneg (fun u => norm_nonneg
      (sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u))).mp hAbs).1 r
  have hEq (u : Σ p, X p) :
      (if ∃ i, 2 * d < u.1.degree i + 2 then 0 else f u) =
        (if keep u.1 then f u else 0) := by
    have hk : (∃ i, 2 * d < u.1.degree i + 2) ↔ ¬ keep u.1 := by
      simp only [keep, not_forall, not_le]
    rw [if_congr hk rfl rfl, ite_not]
  calc
    _ = ∑' u : Σ p, X p, if keep u.1 then f u else 0 := tsum_congr hEq
    _ = _ := sampledVacuum_tsum_on_degreeSubtype X keep e f hf

end TiltedIsing.Impl.Transfer

end
