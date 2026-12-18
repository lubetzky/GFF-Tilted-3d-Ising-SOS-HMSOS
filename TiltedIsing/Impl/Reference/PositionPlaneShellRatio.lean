-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimmedSubsetRatio
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PositionPlaneTrimRatio
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

/-! # Plane shell comparison in the ratio and contact parameters -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The weighted plane mass satisfies the triangle inequality on the
same ordered coefficient labels. -/
theorem nativeJetPlaneFamilyMass_sub_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V W : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ρ s r dirs (U - W) ≤
      nativeJetPlaneFamilyMass f κ ρ s r dirs (U - V) +
        nativeJetPlaneFamilyMass f κ ρ s r dirs (V - W) := by
  unfold nativeJetPlaneFamilyMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  rw [← mul_add, ← lintegral_add_measure]
  refine mul_le_mul' le_rfl (lintegral_mono' ?_ le_rfl)
  simp only [Pi.sub_apply]
  rw [show U l - W l = (U l - V l) + (V l - W l) by abel]
  exact VectorMeasure.variation_add_le

/-- For fixed incoming words, varying the incoming ratio, reciprocal outgoing
divisor and finite local contact coordinates gives a signed comparison of the
ordinary plane shells. The Wick tuple envelope is taken at the working degree
weight before the two histories vary. -/
theorem selectedPositionPlaneOrdinaryShell_tendsto_of_ratio_comparison_and_envelopes
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      [Fintype (C 0)] (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 0 ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤) →
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
        (g g' : ι → ℂ) (a a' : ι → ∀ n, C n → ℂ),
      (∀ L, ‖nativeStepRatio D (g L) j‖ ≤ 1/2) →
      (∀ L, ‖nativeStepRatio D (g' L) j‖ ≤ 1/2) →
      (∀ L, ‖(nativeDivisor D (g L) (j+1))⁻¹‖ ≤ 2) →
      (∀ L, ‖(nativeDivisor D (g' L) (j+1))⁻¹‖ ≤ 2) →
      Tendsto (fun L => ‖nativeStepRatio D (g L) j - nativeStepRatio D (g' L) j‖) l (𝓝 0) →
      Tendsto (fun L => ‖(nativeDivisor D (g L) (j+1))⁻¹ -
        (nativeDivisor D (g' L) (j+1))⁻¹‖) l (𝓝 0) →
      (∀ lab, Tendsto (fun L => a L 0 lab - a' L 0 lab) l (𝓝 0)) →
      let out := nativePositionShellWordLabels labels contacts
      let w (L : ι) (lab : NativePositionShellLabel labels (C := C) 0) :=
        nativeJetPlaneFamilyMass (fun _ : Unit => out.degree 0 lab) κ ρ (R/2) (R/2)
          (fun _ => out.directions 0 lab) (fun _ =>
            nativePositionShellRowsP labels contacts D (g L) j V (a L) 0 lab -
              nativePositionShellRowsP labels contacts D (g' L) j V (a' L) 0 lab)
      ∀ (N : ∀ r, NativePositionShellTuple I 0 r → ℝ≥0∞),
        (∑' r, ∑' p, N r p) < ⊤ →
        (∀ᶠ L in l, ∀ r (p : NativePositionShellTuple I 0 r),
          (∑' k : NativePositionWickBranch labels 0 p,
            w L (.wick r p k.1.val k.1.property k.2)) ≤ N r p) →
        Tendsto (fun L => ∑' lab, w L lab) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hWick⟩ := selectedPositionRetainedSubset_planeTrimmedVariation_tendsto_of_ratio_sub P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j I C labels contacts V _ κ ρ hκ hCap hρ D R hPlaneMass hDirs hMass
    ι l _ _ g g' a a' hz hz' hζ hζ' hRatio hDiv hContacts out w N hN hW
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let ζ (L : ι) := nativeDivisor D (g L) (j+1)
  let ζ' (L : ι) := nativeDivisor D (g' L) (j+1)
  have hFin (n : Fin 2) (a : I n) : IsFiniteMeasure (V n a).variation := by
    let : Nonempty (Fin (labels.degree n a) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n a⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hMass n a)
  let C₀ := (32 : ℝ≥0∞) * ENNReal.ofReal
    (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let e (lab : I 0) := nativeJetPlaneFamilyMass (fun _ : Unit => labels.degree 0 lab)
    κ ρ R R (fun _ => labels.directions 0 lab) (fun _ => V 0 lab)
  let M (lab : I 0) := (C₀+C₀) * e lab
  have hM : (∑' a, M a) < ⊤ := by
    unfold M
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (by dsimp [C₀]; finiteness) ?_
    simpa only [e, nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _),
      Fintype.sum_unique] using hPlaneMass
  have hCar : ∀ᶠ L in l, ∀ lab, (∑' k, w L (.carry lab k)) ≤ M lab := by
    refine Eventually.of_forall fun L lab => ?_
    let tr (_ : Unit) := nativePositionCarryTrim labels lab
    have h (z : ℂ) (hz : ‖z⁻¹‖ ≤ 2) :=
      nativePositionPlaneCarry_trimmedMass_le tr (fun _ => labels.positive 0 lab)
        (fun _ => labels.even 0 lab) κ ρ R hκ hρ hR 1 z (by simpa only [mul_one] using hz)
        (fun _ => V 0 lab) (fun _ => hFin 0 lab)
    have hBound (z : ℂ) (hz : ‖z⁻¹‖ ≤ 2) :
        (∑' k : (nativePositionCarryTrim labels lab).Branch,
          nativeJetPlaneFamilyMass (fun _ : Unit => labels.degree 0 lab) κ ρ (R/2) (R/2)
            (fun _ => (nativePositionCarryTrim labels lab).directions k)
            (fun _ => z⁻¹^(labels.degree 0 lab/2) •
              (nativePositionCarryTrim labels lab).measure nativePositionTrimGeometryP (V 0 lab) k)) ≤ C₀ * e lab := by
      have h' := h z hz
      simp only [nativeJetPlaneFamilyMass, nativePositionTrimFamily, ENNReal.tsum_sigma',
        tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique, one_pow, one_smul] at h' ⊢
      simpa only [tr, C₀, e, nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _),
        Fintype.sum_unique] using h'
    let pay (z : ℂ) (k : (nativePositionCarryTrim labels lab).Branch) :=
      nativeJetPlaneFamilyMass (fun _ : Unit => labels.degree 0 lab) κ ρ (R/2) (R/2)
        (fun _ => (nativePositionCarryTrim labels lab).directions k)
        (fun _ => z⁻¹^(labels.degree 0 lab/2) •
          (nativePositionCarryTrim labels lab).measure nativePositionTrimGeometryP (V 0 lab) k)
    refine (ENNReal.tsum_le_tsum (g := fun k => pay (ζ L) k + pay (ζ' L) k) fun k => ?_).trans ?_
    · simp only [w, pay, nativeJetPlaneFamilyMass, nativePositionShellRowsP,
        nativePositionShellCoefficients, nativePositionShellWordLabels,
        nativePositionPlaneOutputDivisor_eq, ite_true, one_pow, one_smul,
        tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique, ζ, ζ']
      rw [← mul_add, ← lintegral_add_measure]
      exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
    · rw [ENNReal.tsum_add]
      change _ ≤ (C₀+C₀) * e lab
      rw [add_mul]
      exact add_le_add (hBound (ζ L) (hζ L)) (hBound (ζ' L) (hζ' L))
  apply nativePositionShellLabel_tsum_tendsto_of_rowLimits_and_envelopes labels 0 w M N hM hN hCar hW
  intro lab
  let X := (Fin (out.degree 0 lab) ⊕ Fin 0) → ℝ × ℝ
  let S (L : ι) :=
    ∫⁻ x : X, referencePlanar_steinerWeight κ ((R/2) • x)
      ∂(nativePositionShellRowsP labels contacts D (g L) j V (a L) 0 lab -
        nativePositionShellRowsP labels contacts D (g' L) j V (a' L) 0 lab).variation
  suffices hS : Tendsto S l (𝓝 0) by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (ρ^(out.degree 0 lab) *
      (Real.sqrt (R/2))^(out.degree 0 lab) *
        (R/2)^(ordinaryJetOrder (out.directions 0 lab)) / (R/2)^2)) hS (Or.inr ENNReal.ofReal_ne_top)
    simpa only [w, nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _),
      Fintype.sum_unique, S, Fin.val_zero, add_zero, mul_zero] using h
  cases lab with
  | carry lab k =>
    letI : ∀ _ : ι, IsFiniteMeasure (V 0 lab).variation := fun _ => hFin 0 lab
    have hZero : Tendsto (fun _ : ι =>
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V 0 lab - V 0 lab).variation) l (𝓝 0) := by
      simpa only [sub_self, VectorMeasure.variation_zero, lintegral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))
    have h := (nativePositionCarryTrim labels lab).planeMeasure_sub_tendsto_of_comparison
      k (labels.positive 0 lab) R κ hR hκ (fun _ => V 0 lab) (fun _ => V 0 lab)
      (Eventually.of_forall fun _ => hMass 0 lab) _ (hMass 0 lab).ne
      (Eventually.of_forall fun _ => le_rfl) hZero
      (fun L => (ζ L)⁻¹) (fun L => (ζ' L)⁻¹) hζ hζ' hDiv
    simp only [S, X, out, nativePositionShellRowsP, nativePositionShellCoefficients,
      nativePositionShellWordLabels, nativePositionPlaneOutputDivisor_eq, ite_true, one_pow, one_smul, ζ, ζ']
    exact h
  | wick r p K _ k =>
    letI (b : Fin (r+1)) : IsFiniteMeasure (V _ (p b)).variation := hFin _ _
    have h := hWick i j K 0 (fun b => labels.directions _ (p b)) (fun b x => hDirs _ _ x)
      (nativePositionTupleSource (m := 0) (r := r))
      (fun b => ⟨.inl ⟨0, labels.positive _ (p b)⟩⟩)
      (nativePositionSourceDegree_le 0) (fun b => V _ (p b)) (fun _ => 1)
      (((r+1 : ℕ) : ℂ)⁻¹) k κ hκ hCap (fun b => hMass _ _) g g' ζ ζ' hz hz' hζ hζ' hRatio hDiv
    have hZero (b : Fin (r+1)) : nativePositionTupleSector 0 b = 0 := by
      cases b using Fin.cases <;> rfl
    simp only [S, X, out, nativePositionShellRowsP, nativePositionShellCoefficients,
      nativePositionShellWordLabels, nativePositionPlaneOutputDivisor_eq, D, R, ζ, ζ', ite_true, hZero]
    exact h
  | contact lab =>
    have h := (hContacts lab).enorm
    rw [enorm_zero] at h
    refine h.congr fun L => ?_
    let : Nonempty (Fin (contacts.degree 0 lab) ⊕ Fin (0 : Fin 2).val) :=
      ⟨.inl ⟨0, contacts.positive 0 lab⟩⟩
    let X := (Fin (contacts.degree 0 lab) ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ
    change _ = ∫⁻ x : X, referencePlanar_steinerWeight κ ((R/2) • x)
      ∂(VectorMeasure.dirac (0 : X) (a L 0 lab) - VectorMeasure.dirac 0 (a' L 0 lab)).variation
    rw [show VectorMeasure.dirac (0 : X) (a L 0 lab) - VectorMeasure.dirac 0 (a' L 0 lab) =
        VectorMeasure.dirac 0 (a L 0 lab - a' L 0 lab) by
      ext E hE : 1
      rw [sub_apply]
      by_cases h₀ : (0 : X) ∈ E
      · simp only [VectorMeasure.dirac_apply_of_mem hE h₀]
      · simp only [VectorMeasure.dirac_apply_of_notMem h₀, sub_zero]]
    have hMeas : Measurable (fun x : X => referencePlanar_steinerWeight κ ((R/2) • x)) :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
    have hWeight : referencePlanar_steinerWeight κ (0 : X) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      rw [show (0 : X) = fun _ => (0 : ℝ × ℝ) from rfl, Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas,
      smul_zero, hWeight, smul_eq_mul, mul_one]

end TiltedIsing.Impl.Reference.Packet7R1
