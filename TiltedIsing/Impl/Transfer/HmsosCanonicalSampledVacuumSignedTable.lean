-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumScalarCommonLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMeasuredIndex

/-! # Signed Taylor table on the retained field-free colours -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- One field-free colour of the signed Taylor readout, with the original
allocation factorial and the signed principal or long Wick history. -/
@[expose] noncomputable def hmsosSampledShell_vacuumWindingTaylorColour
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m r : ℕ}
    (e : Fin (m + 1) → CoefficientRgEdge) (t : SourceRGVacuumColorDatum (r + 1)) : ℂ :=
  ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
    ∑ owner : Fin (m + 1) → Fin (r + 1),
      let mult := (∏ i : Fin (r + 1),
        ((Fintype.card {k : Fin (m + 1) // owner k = i}).factorial : ℂ)) / ((m + 1).factorial : ℂ)
      let cell := hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V w τ j ρ cGram t h e owner
      mult * (match part with
        | .principal => ∑' z, cell .principal z ⟨0, rfl, fun _ _ => rfl⟩
        | .long => ∑' p, Function.uncurry (cell .long) p)

/-- The scalar Taylor coefficient is the sum over the numbered retained
degrees and compatible ordered colours. -/
theorem hmsosSampledShell_vacuumWindingTaylorCoefficient_eq_sum_colour
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m : ℕ} (d : ℕ)
    (e : Fin (m + 1) → CoefficientRgEdge) (r : ℕ) :
    hmsosSampledShell_vacuumWindingTaylorCoefficient Γ D g H V w τ j ρ cGram part d e r =
      ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1),
        hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V w τ j ρ cGram part e
          ((hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d) p).val := by
  classical
  let keep (t : SourceRGVacuumColorDatum (r + 1)) : Prop := ∀ i, t.degree i + 2 ≤ 2 * d
  let f := hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V w τ j ρ cGram part e (r := r)
  let eqv := hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d
  have hIndicator (t : SourceRGVacuumColorDatum (r + 1)) :
      (if keep t then f t else 0) = {t | keep t}.indicator f t := by
    by_cases ht : keep t
    · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ {t | keep t} from ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (show t ∉ {t | keep t} from ht)]
  have hRestrict :
      (∑' t : SourceRGVacuumColorDatum (r + 1), if keep t then f t else 0) =
        ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1), f (eqv p).val := by
    calc
      _ = ∑' t : Subtype keep, f t.val :=
        (tsum_congr hIndicator).trans (tsum_subtype {t | keep t} f).symm
      _ = _ := (eqv.tsum_eq (fun t : Subtype keep => f t.val)).symm.trans (tsum_fintype _)
  unfold hmsosSampledShell_vacuumWindingTaylorCoefficient
  exact hRestrict

/-- Absolute complete positions in one vacuum colour, including the
nonempty marked slot set used for the source subtraction. -/
abbrev HmsosSampledVacuumColourPositions {r : ℕ} (t : SourceRGVacuumColorDatum (r + 1)) :=
  Σ _ : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
    let q := firstTreeRoleCount (jetKernelOneStepInputRole t.selection
      (fun i k => jetKernelOneStepColorRepresentative (t.color i k))) .fastBlack
    Fin (q + q) → JetLeg × (ℤ × ℤ)

/-- The positive diagonal Taylor coefficient along the complex line
through the fixed source amplitude. -/
@[expose] noncomputable def hmsosSampledVacuum_diagonalTaylor (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  ((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) f 0

/-- At one retained complete colour, the measured and planar signed Taylor
orders evaluate to their respective contractions. At each positive
Taylor order their difference is the sum of the principal and long Wick
entries. These two entries are separately absolutely summable on the
source disc. This is the field-free common-table input. -/
@[expose] def HmsosSampledVacuumSignedTaylorCell (measured planar : ℂ → ℂ)
    (principal long : ℕ → ℂ) : Prop :=
  let f := hmsosSampledVacuum_diagonalTaylor measured
  let g := hmsosSampledVacuum_diagonalTaylor planar
  HasSum f (measured 1) ∧ HasSum g (planar 1) ∧
    (∀ m, f m - g m = principal m + long m) ∧
    (Summable fun m => ‖principal m‖) ∧ (Summable fun m => ‖long m‖)

private theorem vacuumSignedTaylorCell_eq
    {measured planar : ℂ → ℂ} {principal long : ℕ → ℂ}
    (h : HmsosSampledVacuumSignedTaylorCell measured planar principal long) :
    measured 1 - planar 1 = (∑' m, principal m) + ∑' m, long m := by
  obtain ⟨hf, hg, hfg, hp, hl⟩ := h
  exact (hf.sub hg).unique ((hp.of_norm.hasSum.add hl.of_norm.hasSum).congr_fun
    hfg)

/-- The common measured Taylor table required for the scalar comparison.
Each row uses one complete degree-and-colour datum, the literal measured
chart contraction and the absolute positions of the native planar vacuum
history. Its Taylor entries are compared at each positive Taylor order
before summing the retained colours or the source series. -/
@[expose] def HmsosSampledVacuumMeasuredHistoryTableAt
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j d : ℕ) (κ ρ cGram : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (A : CoefficientRgFiniteSource E) : Prop :=
  let s := infraredScale D.shell j
  let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
  let coeff (a : ℂ) := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V (P (a • A))
  ∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)),
    let t := ((hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d) p).val
    let native (a : ℂ) (x : HmsosSampledVacuumColourPositions t) :=
      sourceRGRunningVacuumTerm D g H V₀ (coefficientRgFirstStepSourceField w D.shell.p) j (a • A)
        ⟨r, t, x⟩
    let measured (a : ℂ) := ∑ M : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
      ∑ y, hmsosSampledShell_vacuumColourEngineering Γ p.1 p.2.val u ρ cGram
        (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (p.1 i) (p.2.val i)
          (fun word => coeff a (decide (i ∈ M.val), word))) y
    let winding (part : HmsosSampledShellWindingPart) (m : ℕ) :=
      ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
        hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V₀ w τ j ρ cGram part
          (Subtype.val ∘ e) t
    (Summable fun x => ‖native 1 x‖) ∧
      HmsosSampledVacuumSignedTaylorCell measured (fun a => ∑' x, native a x)
        (winding .principal) (winding .long)

private theorem vacuumRetained_tsum_eq_finset
    {I Y : Type*} [Fintype Y] (X : I → Type*) (keep : I → Prop) [DecidablePred keep]
    (e : Y ≃ Subtype keep) (f : (Σ i, X i) → ℂ)
    (hf : ∀ y, Summable fun x : X (e y).val => ‖f ⟨(e y).val, x⟩‖) :
    (∑' u, if keep u.1 then f u else 0) =
      ∑ y : Y, ∑' x : X (e y).val, f ⟨(e y).val, x⟩ := by
  let S : Set (Σ i, X i) := {u | keep u.1}
  let U := Σ y : Y, X (e y).val
  let F : U ≃ S :=
    (Equiv.sigmaCongr e (fun y => Equiv.refl (X (e y).val))).trans
      (Equiv.subtypeSigmaEquiv X keep).symm
  have hU : Summable (fun u : U => f (F u).val) := by
    apply Summable.of_norm
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hf, (hasSum_fintype _).summable⟩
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

private theorem vacuumSignedTaylorTable_sum {Y : Type*} [Fintype Y]
    (measured planar : Y → ℂ → ℂ) (principal long : Y → ℕ → ℂ)
    (h : ∀ y, HmsosSampledVacuumSignedTaylorCell (measured y) (planar y) (principal y) (long y)) :
    (∑ y, measured y 1) - (∑ y, planar y 1) =
      (∑' m, ∑ y, principal y m) + ∑' m, ∑ y, long y m := by
  have hp (y : Y) : Summable (principal y) := by
    obtain ⟨_, _, _, hp, _⟩ := h y
    exact hp.of_norm
  have hl (y : Y) : Summable (long y) := by
    obtain ⟨_, _, _, _, hl⟩ := h y
    exact hl.of_norm
  rw [Summable.tsum_finsetSum (fun y _ => hp y), Summable.tsum_finsetSum (fun y _ => hl y),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun y _ => vacuumSignedTaylorCell_eq (h y))

/-- The measured scalar increment minus the retained native vacuum order
is the sum of the two winding readouts once the common measured Taylor
table is supplied. This summation has no positive-degree input. -/
theorem hmsosSampledShell_vacuumOrder_eq_winding_of_measuredHistoryTable
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (hg : ∀ i, G.eigenvalue j i = g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    (κ ρ cGram : ℝ) (hρ : 0 < ρ) (hc : 0 < cGram)
    (V : FiniteVolumeJetChart Γ) (hV : WitnessGridChartBalanced V)
    {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (A : CoefficientRgFiniteSource E)
    (hTable : HmsosSampledVacuumMeasuredHistoryTableAt Γ D g H V₀ w τ j d κ ρ cGram V P A) :
    let s := infraredScale D.shell j
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s V
    let term := sourceRGRunningVacuumTerm D g H V₀ (coefficientRgFirstStepSourceField w D.shell.p) j A
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
        hmsosSampledShell_vacuumWindingTaylorCoefficient Γ D g H V₀ w τ j ρ cGram part d
          (Subtype.val ∘ e) r
    ∀ r, (row (P A) r - row 0 r) -
        (∑' x, if ∃ i, 2 * d < (⟨r, x⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2
          then 0 else term ⟨r, x⟩) = read .principal r + read .long r := by
  intro s row term read r
  let Y := HmsosSampledShellVacuumRetainedIndex d (r + 1)
  let eqv := hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d
  let X := @HmsosSampledVacuumColourPositions r
  let f (x : Σ t, X t) := term ⟨r, x⟩
  let hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hMeasured := hmsosSampledShell_gridVacuumRow_sub_eq_retainedIndex Γ τ hτ grid site
    G j (g j) hg κ ρ s cGram hρ hs hc V hV (P A) r
  have hTable' (p : Y) := hTable r p
  have hNative (p : Y) : Summable (fun x : X (eqv p).val => ‖f ⟨(eqv p).val, x⟩‖) := by
    simpa only [one_smul] using (hTable' p).1
  have hPlanar := vacuumRetained_tsum_eq_finset X (fun t => ∀ i, t.degree i + 2 ≤ 2 * d)
    eqv f hNative
  have hKeep (x : Σ t, X t) :
      (if ∃ i, 2 * d < x.1.degree i + 2 then 0 else f x) =
        (if ∀ i, x.1.degree i + 2 ≤ 2 * d then f x else 0) := by
    have hk : (∃ i, 2 * d < x.1.degree i + 2) ↔ ¬ ∀ i, x.1.degree i + 2 ≤ 2 * d := by
      simp only [not_forall, not_le]
    rw [if_congr hk rfl rfl, ite_not]
  have hWind (part : HmsosSampledShellWindingPart) :
      read part r = ∑' m : ℕ, ∑ p : Y, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
        hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V₀ w τ j ρ cGram part
          (Subtype.val ∘ e) (eqv p).val := by
    unfold read
    apply tsum_congr
    intro m
    simp only [hmsosSampledShell_vacuumWindingTaylorCoefficient_eq_sum_colour, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hMeasured, tsum_congr hKeep, hPlanar, hWind .principal, hWind .long]
  have hSum := vacuumSignedTaylorTable_sum _ _ _ _ (fun p : Y => (hTable' p).2)
  simpa only [one_smul] using hSum

end TiltedIsing.Impl.Transfer

end
