-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingChildProfiles
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkDegree
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPinnedImages
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import Mathlib.Tactic

/-! # The physical running child in the winding lift norms -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

/-- The complete child uses its physical leg gauge and derivative
normalization before the marked winding estimate. -/
@[expose] noncomputable def hmsosSampledShell_windingRescaledChild
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) : ℂ :=
  let s := infraredScale D.shell j
  let phase (i : Fin f) := if (α i).1.val % 2 = 0 then
    (τ (infraredLabelFlavor (α i).1))⁻¹ else τ (infraredLabelFlavor (α i).1)
  ((s : ℂ) ^ jetWordOrder α) *
    (sourceRGMixedRunningChild D g H V w j mask α x e * ∏ i, phase i (x i))

/-- Translation of a source-free child after applying the physical
leg gauge is an exact signed equality, as required by the long-lift
coordinate equivalence (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingRescaledChild_empty_translate
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (θ : AddChar (ℤ × ℤ) ℂ)
    {f : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (t : ℤ × ℤ) :
    let U := hmsosSampledShell_windingRescaledChild D g H V w j
      (finiteVolumeBBFFlavorTwist D.shell.p θ) mask (Fin.elim0 : Fin 0 → CoefficientRgEdge)
    U α (fun i => x i + t) = U α x := by
  intro U
  classical
  by_cases hm : mask α
  · by_cases hb : InfraredBalancedLabels (fun i => (α i).1)
    · have h := congrArg (((infraredScale D.shell j : ℝ) : ℂ) ^ jetWordOrder α * ·)
        (finiteVolumeBBF_gaugedBulkInput_translate (sourceRGSourceFreeInput D g H V j) θ α hb x t)
      simpa only [U, hmsosSampledShell_windingRescaledChild, sourceRGMixedRunningChild, hm,
        ite_true] using h
    · have hz := (sourceRGSourceFreeInput D g H V j).support f α (fun h => hb h.2.2)
      simp only [U, hmsosSampledShell_windingRescaledChild, sourceRGMixedRunningChild, hm,
        ite_true, hz, zero_mul, mul_zero]
  · simp only [U, hmsosSampledShell_windingRescaledChild, sourceRGMixedRunningChild,
      ite_eq_right hm, zero_mul, mul_zero]

/-- In the norm of the marked child, the physical phase has modulus
one and the tuple diameter is exactly the position weight of the
original field and source slots (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingRescaledChild_mass_eq_fixedMark
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (κ : ℝ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (z : Fin f → JetLeg × (ℤ × ℤ)) :
    let K := hmsosSampledShell_windingRescaledChild D g H V w j τ mask e
    let src (i : Fin m) := selectedPatchFourierCoord (e i).1
    ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * jetPositionWeight κ (infraredScale D.shell j)
      (Fin.append src (Prod.snd ∘ z)) =
      sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e z := by
  intro K src
  let F := Set.range (fun i : Fin f => rgIntegerDisplacement (z i).2)
  let S := Set.range (fun i : Fin m => rgIntegerDisplacement (src i))
  have hRange :
      Set.range (fun i => rgIntegerDisplacement (Fin.append src (Prod.snd ∘ z) i)) = F ∪ S := by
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
  simp only [K, hmsosSampledShell_windingRescaledChild, jetPositionWeight,
    jetKernelOneStep_diameter_eq_range, hRange, sourceRGMixedRunningFixedMarkRow,
    norm_mul, norm_prod, Function.comp_apply, hPhase, Finset.prod_const_one, mul_one]
  rfl

/-- Relative profiles at all absolute anchors charge exactly the
weighted mass of the original marked child. The reindexing uses the
same original pivot for every label, irrespective of repeated sites
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingMarkedProfile_summable
    {f m : ℕ} (pivot : Fin f) (κ s : ℝ) (src : Fin m → ℤ × ℤ)
    (K : (Fin f → JetLeg) → (Fin f → ℤ × ℤ) → ℂ) :
    let X := Fin f → JetLeg × (ℤ × ℤ)
    let R := {z : X // (z pivot).2 = 0}
    let profile (z : R) := hmsosSampledShell_windingChildProfile κ s src K z.val
    let mass (z : X) := ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖ *
      jetPositionWeight κ s (Fin.append src (Prod.snd ∘ z))
    Summable mass →
    (∀ z, Summable (profile z)) ∧
      Summable (fun z => ∑' t, profile z t) ∧
      (∑' z, ∑' t, profile z t) = ∑' z, mass z := by
  intro X R profile mass h
  let e : X ≃ R × (ℤ × ℤ) :=
    { toFun := fun z => (⟨fun i => ((z i).1, (z i).2 - (z pivot).2), sub_self _⟩, (z pivot).2)
      invFun := fun z i => ((z.1.val i).1, (z.1.val i).2 + z.2)
      left_inv := fun z => funext fun i => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := by
        intro z
        have hPivot : (z.1.val pivot).2 = 0 := z.1.property
        apply Prod.ext
        · apply Subtype.ext
          funext i
          change (_, (z.1.val i).2 + z.2 - ((z.1.val pivot).2 + z.2)) = _
          rw [hPivot, zero_add, add_sub_cancel_right]
        · change (z.1.val pivot).2 + z.2 = z.2
          rw [hPivot, zero_add] }
  have hEq (z : R × (ℤ × ℤ)) : profile z.1 z.2 = mass (e.symm z) := rfl
  have hS : Summable (fun z : R × (ℤ × ℤ) => profile z.1 z.2) :=
    (e.symm.summable_iff.mpr h).congr fun z => (hEq z).symm
  have hNonneg (z : R × (ℤ × ℤ)) : 0 ≤ profile z.1 z.2 :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  exact ⟨(summable_prod_of_nonneg hNonneg).mp hS |>.1,
    (summable_prod_of_nonneg hNonneg).mp hS |>.2,
    hS.tsum_prod.symm.trans ((tsum_congr hEq).trans (e.symm.tsum_eq mass))⟩

end TiltedIsing.Impl.Transfer

end
