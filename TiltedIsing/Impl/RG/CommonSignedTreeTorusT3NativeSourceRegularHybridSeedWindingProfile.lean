-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingMassReadout
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSeed
import Mathlib.Tactic

/-! # Winding child profiles of an arbitrary seed, and the native input budget

The canonical history mass reads its children through
`hmsosSampledShell_windingRescaledChild` (planar first-step seed) and bounds their profiles by
`hmsosSampledShell_windingChildProfile_le_of_wordBudgets`, whose marked rows come from the
certificate field `windingInputBudgetsAt`.

* `hmsosSampledShell_seedWindingRescaledChild`: the same rescaled child for an arbitrary seed
  (body of the canonical one, child read by `sourceRGSeedMixedRunningChild`).
* `hmsosSampledShell_seedWindingRescaledChild_empty_eq`: with no marks it is the canonical child
  (any planar kernel), so `…_empty_translate` carries over.
* `Packet8NativeTrajectoryAt.seedWindingChild_mass_eq_fixedRow`: for the native seed and a
  nonempty tuple, the weighted child norm is the native fixed row `runningSourceFixedRow`.
* `Packet8NativeTrajectoryAt.nativeWindingChildProfile_le_of_fixedRows`: **native counterpart of
  the profile consumer of `windingInputBudgetsAt`** — the canonical profile bound with the
  native fixed rows in place of `sourceRGMixedRunningFixedMarkRow`.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer
open scoped Classical

local instance seedWindingProfileOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The rescaled, gauged child of a seed at a fixed tuple. Same body as
`hmsosSampledShell_windingRescaledChild`, with the child read from the seed `δ₀`. -/
@[expose] noncomputable def hmsosSampledShell_seedWindingRescaledChild
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (j : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) : ℂ :=
  let s := infraredScale D.shell j
  let phase (i : Fin f) := if (α i).1.val % 2 = 0 then
    (τ (infraredLabelFlavor (α i).1))⁻¹ else τ (infraredLabelFlavor (α i).1)
  ((s : ℂ) ^ jetWordOrder α) *
    (sourceRGSeedMixedRunningChild D g H V δ₀ j mask α x e * ∏ i, phase i (x i))

/-- With no marks the seed child is the canonical child of any planar kernel. -/
theorem hmsosSampledShell_seedWindingRescaledChild_empty_eq
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {f : ℕ} (mask : (Fin f → JetLeg) → Prop) :
    hmsosSampledShell_seedWindingRescaledChild D g H V δ₀ j τ mask
        (Fin.elim0 : Fin 0 → CoefficientRgEdge) =
      hmsosSampledShell_windingRescaledChild D g H V w j τ mask
        (Fin.elim0 : Fin 0 → CoefficientRgEdge) := by
  funext α x
  simp only [hmsosSampledShell_seedWindingRescaledChild, hmsosSampledShell_windingRescaledChild,
    sourceRGSeedMixedRunningChild, sourceRGMixedRunningChild, ite_true]

/-- Translating an unmarked seed child after the physical leg gauge is an exact equality. -/
theorem hmsosSampledShell_seedWindingRescaledChild_empty_translate
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (j : ℕ) (θ : AddChar (ℤ × ℤ) ℂ)
    {f : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (t : ℤ × ℤ) :
    let U := hmsosSampledShell_seedWindingRescaledChild D g H V δ₀ j
      (finiteVolumeBBFFlavorTwist D.shell.p θ) mask (Fin.elim0 : Fin 0 → CoefficientRgEdge)
    U α (fun i => x i + t) = U α x := by
  intro U
  have h := hmsosSampledShell_seedWindingRescaledChild_empty_eq D g H V δ₀ (fun _ _ => 0) j
    (finiteVolumeBBFFlavorTwist D.shell.p θ) mask
  simp only [U, h]
  exact hmsosSampledShell_windingRescaledChild_empty_translate D g H V _ j θ mask α x t

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- For the native seed and a nonempty tuple, the weighted norm of the rescaled child is the
native fixed row. -/
theorem seedWindingChild_mass_eq_fixedRow (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (κ : ℝ) {f m : ℕ} (hm : m ≠ 0) (mask : (Fin f → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge)
    (hA : ∀ (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ),
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f α x) 0)
    (z : Fin f → JetLeg × (ℤ × ℤ)) :
    let K := hmsosSampledShell_seedWindingRescaledChild T.native T.shells T.prescription
      T.compensated T.seed j τ mask e
    let src (i : Fin m) := selectedPatchFourierCoord (e i).1
    ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * jetPositionWeight κ (infraredScale T.native.shell j)
      (Fin.append src (Prod.snd ∘ z)) = T.runningSourceFixedRow j κ mask e z := by
  intro K src
  let Fr := Set.range (fun i : Fin f => rgIntegerDisplacement (z i).2)
  let Sr := Set.range (fun i : Fin m => rgIntegerDisplacement (src i))
  have hRange :
      Set.range (fun i => rgIntegerDisplacement (Fin.append src (Prod.snd ∘ z) i)) = Fr ∪ Sr := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro i
        simp only [Fin.append_left]
        exact Or.inr (Set.mem_range_self i)
      · intro i
        simp only [Fin.append_right]
        exact Or.inl (Set.mem_range_self i)
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.natAdd m i, by simp only [Fin.append_right, Function.comp_apply]⟩
      · exact ⟨Fin.castAdd f i, by simp only [Fin.append_left]⟩
  have hPhase (i : Fin f) :
      ‖(if (z i).1.1.val % 2 = 0 then (τ (infraredLabelFlavor (z i).1.1))⁻¹
        else τ (infraredLabelFlavor (z i).1.1)) (z i).2‖ = 1 := by
    split_ifs <;> simp only [AddChar.inv_apply', norm_inv, hτ, inv_one]
  have hRead :
      coefficientRgSourceTupleReadout (fun E A =>
        T.runningSourceInput j E A f (fun k => (z k).1) (fun k => (z k).2)) e =
      coefficientRgSourceTupleReadout (fun E A =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f (fun k => (z k).1) (fun k => (z k).2)) e :=
    T.runningSourceInput_taylorReadout_eq_fieldDifference (Nat.pos_of_ne_zero hm) _ j f _ _
      (hA _ _ _)
  have hs : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  by_cases hmask : mask (fun k => (z k).1)
  · have hmask' : mask (Prod.fst ∘ z) := hmask
    simp only [K, hmsosSampledShell_seedWindingRescaledChild, sourceRGSeedMixedRunningChild,
      ite_eq_left hmask', ite_eq_right hm, jetPositionWeight, jetKernelOneStep_diameter_eq_range, hRange,
      runningSourceFixedRow, ite_eq_left hmask, sourceRGFixedMarkOutgoingWeight, hRead, norm_mul,
      norm_prod, Function.comp_apply, hPhase, Finset.prod_const_one, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [mul_right_comm]
    rfl
  · have hmask' : ¬ mask (Prod.fst ∘ z) := hmask
    simp only [K, hmsosSampledShell_seedWindingRescaledChild, sourceRGSeedMixedRunningChild,
      ite_eq_right hmask', runningSourceFixedRow, ite_eq_right hmask, zero_mul, mul_zero, norm_zero]

/-- **Native counterpart of the profile consumer of `windingInputBudgetsAt`.** For the native
seed, the canonical winding child-profile bound holds with the native fixed rows: anchored
profiles are summable, and the total mass is the unmarked degree norm (no marks) or the native
fixed-row mass (marks). -/
theorem nativeWindingChildProfile_le_of_fixedRows (T : Packet8NativeTrajectoryAt hb hx w d)
    (j degree : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    {κ κWide ρ : ℝ} (hκ : κ ≤ κWide) (hκWide : 0 ≤ κWide) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κWide ρ (infraredScale T.native.shell j))
    {f m : ℕ} (hf : f = degree + 2) (mask : (Fin f → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) (pivot : Fin f)
    (hA : ∀ (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ),
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f α x) 0)
    (hWord : m ≠ 0 → Summable (T.runningSourceFixedRow j κWide mask e)) :
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let child := hmsosSampledShell_seedWindingRescaledChild T.native T.shells T.prescription
      T.compensated T.seed j τ mask e
    let src (i : Fin m) := selectedPatchFourierCoord (e i).1
    let R := {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}
    let profile (z : R) := hmsosSampledShell_windingChildProfile κ s src child z.val
    let mass (z : R) := if m = 0 then profile z 0 else ∑' t, profile z t
    (m ≠ 0 → ∀ z, Summable (profile z)) ∧ Summable mass ∧
      (∑' z, mass z) ≤ if m = 0 then
        ((degree + 2).factorial : ℝ) *
          (U.maskedDegreeNorm κWide s degree (fun α => mask (α ∘ Fin.cast hf))).toReal
      else ∑' z, T.runningSourceFixedRow j κWide mask e z := by
  subst f
  intro U s child src R profile mass
  by_cases hm : m = 0
  · subst m
    have he : e = (Fin.elim0 : Fin 0 → CoefficientRgEdge) := Subsingleton.elim _ _
    subst e
    have hChild : child = hmsosSampledShell_windingRescaledChild T.native T.shells T.prescription
        T.compensated (fun _ _ => 0) j τ mask (Fin.elim0 : Fin 0 → CoefficientRgEdge) :=
      hmsosSampledShell_seedWindingRescaledChild_empty_eq _ _ _ _ _ _ j τ mask
    have h := hmsosSampledShell_windingChildProfile_le_of_wordBudgets T.native T.shells
      T.prescription T.compensated (fun _ _ => 0) j degree τ hτ hκ hκWide hρ hU rfl mask
      (Fin.elim0 : Fin 0 → CoefficientRgEdge) pivot (fun h => (h rfl).elim)
    dsimp only [mass, profile]
    rw [hChild]
    exact h
  · have hEq (z : Fin (degree + 2) → JetLeg × (ℤ × ℤ)) :
        ‖child (Prod.fst ∘ z) (Prod.snd ∘ z)‖ *
          jetPositionWeight κWide s (Fin.append src (Prod.snd ∘ z)) =
          T.runningSourceFixedRow j κWide mask e z :=
      T.seedWindingChild_mass_eq_fixedRow j τ hτ κWide hm mask e hA z
    have hnonneg (k : ℝ) (z : R) (t : ℤ × ℤ) :
        0 ≤ hmsosSampledShell_windingChildProfile k s src child z.val t :=
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    let wide (z : R) := hmsosSampledShell_windingChildProfile κWide s src child z.val
    have hle (z : R) (t : ℤ × ℤ) : profile z t ≤ wide z t := by
      unfold profile wide hmsosSampledShell_windingChildProfile jetPositionWeight
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))) (norm_nonneg _)
    obtain ⟨hEach, hAll, hExact⟩ :=
      hmsosSampledShell_windingMarkedProfile_summable pivot κWide s src child
        ((hWord hm).congr (fun z => (hEq z).symm))
    have hSmall (z : R) : Summable (profile z) :=
      (hEach z).of_nonneg_of_le (hnonneg κ z) (hle z)
    have hDom (z : R) : (∑' t, profile z t) ≤ ∑' t, wide z t :=
      (hSmall z).tsum_le_tsum (hle z) (hEach z)
    have hMass := hAll.of_nonneg_of_le (fun z => tsum_nonneg (hnonneg κ z)) hDom
    refine ⟨fun _ => hSmall, ?_, ?_⟩
    · simpa only [mass, ite_eq_right hm] using hMass
    · simp only [mass, ite_eq_right hm]
      exact (hMass.tsum_le_tsum hDom hAll).trans_eq (hExact.trans (tsum_congr hEq))

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

