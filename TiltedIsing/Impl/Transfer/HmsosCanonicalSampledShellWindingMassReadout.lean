-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingEndpoints
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Tactic

/-! # Normalize the absolute mass of each signed winding atom -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed history with rescaled child coefficients and unit-Gram
covariances. The pre-image source positions, actual tree and original
retained word remain visible (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_normalizedWindingHistory
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (k : ℕ) (cGram : ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let pins := Finset.univ.image owner
    let root := owner 0
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let X := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    HmsosSampledShellWindingPart → X → Image → ℂ :=
  fun part z δ =>
    let pins := Finset.univ.image owner
    let s := infraredScale D.shell k
    let child (i : Fin (r + 1)) :=
      let t (j : Fin (d.family.words i).length) := z ((d.family.words i).get j)
      let F := {j : Fin (m + 1) // owner j = i}
      let label := (Fintype.equivFin F).symm
      hmsosSampledShell_windingRescaledChild D g H V w k τ (d.mask i) (fun j => e (label j).val)
        (fun j => (t j).1) (fun j => (t j).2 - (δ.val i).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g k)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
    let Z (i : Fin (d.pairs + d.pairs)) := z (Fin.castAdd d.external i)
    let C := jetKernelOneStepCovariance J (fun i => ((Z i).1, ((Z i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G Z
    let I (M : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let V₀ := (∏ i, child i) * contractionCovarianceProduct C₀ h.2.val
    match part with
      | .principal => if δ.val = 0 then V₀ * (I C - I C₀) else 0
      | .long => if ∃ i ∈ pins, δ.val i ≠ 0 then V₀ * I C else 0

set_option backward.isDefEq.respectTransparency false in
/-- On each complete occurrence table, restoring the signed physical
coefficient puts the Gram power on its fast pairs and cancels the
retained derivative power from the rescaled input. The complete
input and connected-order factorials remain explicit. -/
theorem hmsosSampledShell_windingTaylorHistory_norm_eq_rescaled
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (k : ℕ) {cGram : ℝ} (hGram : 0 < cGram)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let pins := Finset.univ.image owner
    let root := owner 0
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let X := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    ∀ (part : HmsosSampledShellWindingPart) (z : X) (δ : Image),
    let s := infraredScale D.shell k
    let child (i : Fin (r + 1)) :=
      let t (j : Fin (d.family.words i).length) := z ((d.family.words i).get j)
      let F := {j : Fin (m + 1) // owner j = i}
      let label := (Fintype.equivFin F).symm
      hmsosSampledShell_windingRescaledChild D g H V w k τ (d.mask i) (fun j => e (label j).val)
        (fun j => (t j).1) (fun j => (t j).2 - (δ.val i).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g k)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
    let Z (i : Fin (d.pairs + d.pairs)) := z (Fin.castAdd d.external i)
    let C := jetKernelOneStepCovariance J (fun i => ((Z i).1, ((Z i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G Z
    let I (M : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let V₀ := (∏ i, child i) * contractionCovarianceProduct C₀ h.2.val
    let n := jetWordOrder (fun i : Fin d.external => (z (Fin.natAdd (d.pairs + d.pairs) i)).1)
    (s ^ n) * ‖hmsosSampledShell_windingTaylorHistory Γ D g H V w τ k cGram
      d h e owner part z δ‖ =
      ((cGram * s) ^ d.pairs / ((r + 1).factorial : ℝ) /
        (∏ i, ((d.family.words i).length.factorial : ℝ))) * ‖hmsosSampledShell_normalizedWindingHistory Γ D g H V w τ k cGram
          d h e owner part z δ‖ := by
  intro pins root Image X part z δ s child G J Z C C₀ I V₀ n
  let τleg (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
    else τ (infraredLabelFlavor a.1)
  let U (i : Fin (r + 1)) :=
    let t (j : Fin (d.family.words i).length) := z ((d.family.words i).get j)
    let β i' := (t i').1
    let x i' := (t i').2 - (δ.val i).val
    let F := {j : Fin (m + 1) // owner j = i}
    let label := (Fintype.equivFin F).symm
    (∏ j, (τleg (β j)) (x j)) *
      sourceRGMixedRunningChild D g H V w k (d.mask i) β x (fun j => e (label j).val)
  let fast := jetWordOrder (Prod.fst ∘ Z)
  let ord (j : Fin (d.pairs + d.pairs + d.external)) := (z j).1.2.order
  let di (i : Fin (r + 1)) := jetWordOrder (fun j => (z ((d.family.words i).get j)).1)
  let fact (i : Fin (r + 1)) := ((d.family.words i).length.factorial : ℝ)
  let lines := contractionCovarianceProduct C₀ h.2.val
  let pref : ℂ := (((r + 1).factorial : ℂ)⁻¹ * (((cGram * s : ℝ) : ℂ) ^ d.pairs)) *
    ((s : ℂ) ^ fast * sourceRGWickHistorySign d.family h)
  let p := (cGram * s) ^ d.pairs / ((r + 1).factorial : ℝ) / (∏ i, fact i)
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hChild (i : Fin (r + 1)) : child i = (s : ℂ) ^ di i * U i := by
    dsimp only [child, U, di, hmsosSampledShell_windingRescaledChild, Function.comp_def, τleg, s]
    rw [mul_comm (sourceRGMixedRunningChild ..)]
  have hOrd : (∑ i, di i) = fast + n := by
    have h := jetKernelOneStep_sum_occurrences d.family ord
    change (∑ i, di i) = ∑ j, ord j at h
    rw [h, Fin.sum_univ_add]
    rfl
  have hF (i : Fin (r + 1)) : 0 ≤ fact i := Nat.cast_nonneg _
  have hFactor (J₀ : ℂ) :
      s ^ n * ‖pref * (∏ i, (((d.family.words i).length.factorial : ℂ)⁻¹ * U i)) * lines * J₀‖ =
        p * ‖V₀ * J₀‖ := by
    have hPref : ‖pref‖ = (((r + 1).factorial : ℝ)⁻¹ * (cGram * s) ^ d.pairs) * s ^ fast := by
      simp only [pref, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hGram.le hs.le), Real.norm_of_nonneg hs.le,
        norm_sourceRGWickHistorySign, mul_one]
    have hD : ‖∏ i, (((d.family.words i).length.factorial : ℂ)⁻¹ * U i)‖ =
        (∏ i, fact i)⁻¹ * ∏ i, ‖U i‖ := by
      simp only [norm_prod, norm_mul, norm_inv, Complex.norm_natCast, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, fact]
    have hv : ‖V₀‖ = (s ^ (fast + n) * ∏ i, ‖U i‖) * ‖lines‖ := by
      dsimp only [V₀]
      simp_rw [hChild]
      simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hOrd, lines]
    simp only [norm_mul, hPref, hD, hv, pow_add, p, div_eq_mul_inv]
    ring
  cases part with
  | principal =>
    by_cases hδ : δ.val = 0
    · simpa only [hmsosSampledShell_windingTaylorHistory, hmsosSampledShell_normalizedWindingHistory, V₀, child, ite_eq_left hδ,
        pref, U, τleg, fast, Z, G, C, C₀, I, J, p, fact, lines, s, mul_assoc] using hFactor (I C - I C₀)
    · simp only [hmsosSampledShell_windingTaylorHistory, hmsosSampledShell_normalizedWindingHistory, V₀, child, ite_eq_right hδ, norm_zero, mul_zero]
  | long =>
    by_cases hδ : ∃ i ∈ pins, δ.val i ≠ 0
    · simpa only [hmsosSampledShell_windingTaylorHistory, hmsosSampledShell_normalizedWindingHistory, V₀, child, ite_eq_left hδ,
        pref, U, τleg, fast, Z, G, C, C₀, I, J, p, fact, lines, pins, s, mul_assoc] using hFactor (I C)
    · simp only [hmsosSampledShell_windingTaylorHistory, hmsosSampledShell_normalizedWindingHistory, V₀, child, pins, ite_eq_right hδ, norm_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The complete wide input masses bound the winding profiles at the
spatial exponent used to pay the lift. At zero source order the pivot
is fixed. At positive source order the same profile is summed over
its absolute anchor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingChildProfile_le_of_wordBudgets
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j degree : ℕ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    {κ κWide ρ : ℝ} (hκ : κ ≤ κWide) (hκWide : 0 ≤ κWide) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κWide ρ (infraredScale D.shell j))
    {f m : ℕ} (hf : f = degree + 2) (mask : (Fin f → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) (pivot : Fin f)
    (hWord : m ≠ 0 → Summable (sourceRGMixedRunningFixedMarkRow D g H V w j κWide mask e)) :
    let U := sourceRGSourceFreeInput D g H V j
    let s := infraredScale D.shell j
    let child := hmsosSampledShell_windingRescaledChild D g H V w j τ mask e
    let src (i : Fin m) := selectedPatchFourierCoord (e i).1
    let R := {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}
    let profile (z : R) := hmsosSampledShell_windingChildProfile κ s src child z.val
    let mass (z : R) := if m = 0 then profile z 0 else ∑' t, profile z t
    (m ≠ 0 → ∀ z, Summable (profile z)) ∧ Summable mass ∧
      (∑' z, mass z) ≤ if m = 0 then
        ((degree + 2).factorial : ℝ) * (U.maskedDegreeNorm κWide s degree (fun α => mask (α ∘ Fin.cast hf))).toReal
      else ∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κWide mask e z := by
  subst f
  intro U s child src R profile mass
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  let wide (z : R) := hmsosSampledShell_windingChildProfile κWide s src child z.val
  have hnonneg (k : ℝ) (z : R) (t : ℤ × ℤ) :
      0 ≤ hmsosSampledShell_windingChildProfile k s src child z.val t :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hle (z : R) (t : ℤ × ℤ) : profile z t ≤ wide z t := by
    unfold profile wide hmsosSampledShell_windingChildProfile jetPositionWeight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))) (norm_nonneg _)
  by_cases hm : m = 0
  · subst m
    have he : e = (Fin.elim0 : Fin 0 → CoefficientRgEdge) := Subsingleton.elim _ _
    subst e
    have h := sourceRGMixedRunningChild_empty_mass_le_of_finiteAt D g H V w j degree pivot mask
      hκWide hρ hU
    have hEq (z : R) : wide z 0 =
        ‖(s : ℂ) ^ jetWordOrder (fun i => (z.val i).1) * sourceRGMixedRunningChild
          D g H V w j mask (fun i => (z.val i).1) (fun i => (z.val i).2)
          (Fin.elim0 : Fin 0 → CoefficientRgEdge)‖ *
          Real.exp (κWide * Real.sqrt (s * Metric.diam (Set.range fun i => rgIntegerDisplacement (z.val i).2))) := by
      have hz := hmsosSampledShell_windingRescaledChild_mass_eq_fixedMark D g H V w j τ hτ κWide
        mask (Fin.elim0 : Fin 0 → CoefficientRgEdge) z.val
      simpa only [wide, hmsosSampledShell_windingChildProfile, add_zero, src, child,
        sourceRGMixedRunningFixedMarkRow, Set.range_eq_empty, Set.union_empty,
        s, Function.comp_def] using hz
    have hWide : Summable (fun z : R => wide z 0) := h.1.congr fun z => (hEq z).symm
    have hMass := hWide.of_nonneg_of_le (fun z => hnonneg κ z 0) (fun z => hle z 0)
    refine ⟨fun h => (h rfl).elim, ?_, ?_⟩
    · simpa only [mass, ite_true] using hMass
    · simp only [mass, ite_true, Fin.cast_eq_self, Function.comp_id]
      exact (hMass.tsum_le_tsum (fun z => hle z 0) hWide).trans ((tsum_congr hEq).trans_le h.2)
  · have hEq (z : Fin (degree + 2) → JetLeg × (ℤ × ℤ)) :
        ‖child (Prod.fst ∘ z) (Prod.snd ∘ z)‖ *
          jetPositionWeight κWide s (Fin.append src (Prod.snd ∘ z)) =
          sourceRGMixedRunningFixedMarkRow D g H V w j κWide mask e z :=
      hmsosSampledShell_windingRescaledChild_mass_eq_fixedMark D g H V w j τ hτ κWide mask e z
    obtain ⟨hEach, hAll, hExact⟩ := hmsosSampledShell_windingMarkedProfile_summable pivot κWide s src child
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

end TiltedIsing.Impl.Transfer

end
