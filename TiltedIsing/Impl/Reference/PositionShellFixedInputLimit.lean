-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellMassLimit
public import TiltedIsing.Impl.Reference.PositionTrimmedSubsetLimit
public import TiltedIsing.Impl.Reference.PositionShellInstances
import TiltedIsing.Impl.Reference.PositionCarryEnvelope
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import Mathlib.Tactic

/-! # Period comparison for the two shell geometries on a common input -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The common-input shell difference converges once the Wick block
bounds are summable and the supplied signed local contacts converge. The row limits are those of the actual torus and plane
constructors, including the common outgoing field division. -/
theorem selectedPositionShellRows_fixedInput_tendsto_of_envelopes_and_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      (aT : Ioi (0 : ℝ) → ∀ n, C n → ℂ) (aP : ∀ n, C n → ℂ)
      (m : Fin 2) [Fintype (C m)] (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      let out := nativePositionShellWordLabels labels contacts
      let w (L : Ioi (0 : ℝ)) (a : NativePositionShellLabel labels (C := C) m) :=
        let T := (packet7InitialRadius D/2)*L.val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        nativeJetMass T κ ρ (R/2) (R/2) (out.directions m a)
          (nativePositionShellRowsT labels contacts D g j L.val V (aT L) m a -
            nativePositionShellRowsP labels contacts D g j V aP m a)
      0 ≤ ρ → ‖ζ⁻¹ * d m‖ ≤ 2 →
      nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (V m) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤) →
      (∀ a, Tendsto (fun L => aT L m a) l (𝓝 (aP m a))) →
      ∀ (N : ∀ r, NativePositionShellTuple I m r → ℝ≥0∞),
        (∑' r, ∑' p, N r p) < ⊤ →
        (∀ᶠ L in l, ∀ r (p : NativePositionShellTuple I m r),
          (∑' k : NativePositionWickBranch labels m p,
            w L (.wick r p k.1.val k.1.property k.2)) ≤ N r p) →
        Tendsto (fun L => ∑' a, w L a) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hWick⟩ := selectedPositionRetainedSubset_trimmedVariation_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz I C labels contacts V aT aP m _ κ ρ hκ hCap D R l d ζ out w
    hρ hDiv hPlaneMass hDirs hMass hContacts N hN hW
  let Side := Ioi (0 : ℝ)
  let t (L : Side) : Side := ⟨(packet7InitialRadius D/2)*L.val,
    mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hFin (n : Fin 2) (a : I n) : IsFiniteMeasure (V n a).variation := by
    let : Nonempty (Fin (labels.degree n a) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n a⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hMass n a)
  let K := 32 * (ENNReal.ofReal (nativePositionTorusTrimCost κ) +
    ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2))
  let M (a : I m) := K * nativeJetPlaneFamilyMass (fun _ : Unit => labels.degree m a)
    κ ρ R R (fun _ => labels.directions m a) (fun _ => V m a)
  have hM : (∑' a, M a) < ⊤ := by
    unfold M
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (by dsimp [K]; finiteness) ?_
    simpa only [nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _),
      Fintype.sum_unique] using hPlaneMass
  have hCar : ∀ᶠ L in l, ∀ a, (∑' k, w L (.carry a k)) ≤ M a := by
    refine Eventually.of_forall fun L a => ?_
    letI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    letI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    letI : IsFiniteMeasure (V m a).variation := hFin m a
    exact (nativePositionCarryTrim labels a).carryDifference_mass_le_plane
      (labels.positive m a) (labels.even m a) (t L).val κ ρ R hκ hρ hR (d m) ζ hDiv (V m a)
  apply nativePositionShellLabel_tsum_tendsto_of_rowLimits_and_envelopes
    labels m w M N hM hN hCar hW
  intro a
  let Trow (L : Side) :=
    haveI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    nativePositionShellRowsT labels contacts D g j L.val V (aT L) m
  let Prow := nativePositionShellRowsP labels contacts D g j V aP m
  let S (a : NativePositionShellLabel labels (C := C) m) (L : Side) :=
    haveI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(Trow L a - Prow a).variation
  suffices hS : Tendsto (S a) l (𝓝 0) by
    let A := ENNReal.ofReal (ρ^(out.degree m a) * (Real.sqrt (R/2))^(out.degree m a) *
      (R/2)^(ordinaryJetOrder (out.directions m a) + m.val) / (R/2)^2)
    have h := ENNReal.Tendsto.const_mul (a := A) hS (Or.inr ENNReal.ofReal_ne_top)
    change Tendsto (fun L : Side => A * S a L) l (𝓝 0)
    simpa only [mul_zero] using h
  have ht : Tendsto (fun L : Side => (t L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hScale {A : Side → ℝ≥0∞} (c : ℂ) (h : Tendsto A l (𝓝 0)) :
      Tendsto (fun L => ‖c‖ₑ * A L) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr (enorm_lt_top (x := c)).ne)
  cases a with
  | carry a k =>
    letI : Nonempty (Fin (labels.degree m a) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m a⟩⟩
    let μ := (d m ^ (labels.degree m a/2)) • V m a
    have hμ : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation) < ⊤ := by
      dsimp only [μ]
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hMass m a)
    letI : IsFiniteMeasure μ.variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt hμ
    have hT (L : Side) :
        haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
        (∫⁻ x, referenceUV_torusSteinerWeight (R*(t L).val) κ (R • x) ∂μ.variation) < ⊤ := by
      letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
      exact (lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar
        (R*(t L).val) κ hκ.le (R • x))).trans_lt hμ
    have hZero : Tendsto (fun L : Side =>
        haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(t L).val) κ (R • x) ∂(μ-μ).variation)
        l (𝓝 0) := by
      simpa only [sub_self, VectorMeasure.variation_zero, lintegral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0))
    have h := hScale (ζ⁻¹ ^ (labels.degree m a/2))
      ((nativePositionCarryTrim labels a).weightedVariation_tendsto_of_input t ht R κ hR hκ
        (fun _ => μ) μ hμ (Eventually.of_forall hT) hZero k)
    convert h using 1
    funext L
    letI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    letI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    let MT := (nativePositionCarryTrim labels a).measure (nativePositionTrimGeometryT (t L).val R hR) μ k
    let MP := (nativePositionCarryTrim labels a).measure nativePositionTrimGeometryP μ k
    let c := ζ⁻¹ ^ (labels.degree m a/2)
    change (∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(c • MT - c • MP).variation) =
        ‖c‖ₑ * ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
          ∂(MT - MP).variation
    rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul]
    rfl
  | wick r p K _ k =>
    letI (a : Fin (r+1)) : IsFiniteMeasure (V _ (p a)).variation := hFin _ _
    exact hWick i g j hz K 0 (fun a => labels.directions _ (p a))
      (fun a z => hDirs _ _ z) nativePositionTupleSource
      (fun a => ⟨.inl ⟨0, labels.positive _ (p a)⟩⟩) (fun a => labels.even _ (p a))
      (nativePositionSourceDegree_le m) (fun a => V _ (p a))
      (fun a => d (nativePositionTupleSector m a))
      (if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1) ζ k κ hκ hCap (fun a => hMass _ _)
  | contact a =>
    let X := (Fin (contacts.degree m a) ⊕ Fin m.val) → ℝ × ℝ
    letI : Nonempty (Fin (contacts.degree m a) ⊕ Fin m.val) := ⟨.inl ⟨0, contacts.positive m a⟩⟩
    have h : Tendsto (fun L => ‖aT L m a - aP m a‖ₑ) l (𝓝 0) := by
      simpa only [sub_self, enorm_zero] using ((hContacts a).sub (tendsto_const_nhds (x := aP m a))).enorm
    convert h using 1
    funext L
    letI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    change (∫⁻ x : X, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(VectorMeasure.dirac (0 : X) (aT L m a) - VectorMeasure.dirac 0 (aP m a)).variation) = _
    rw [show VectorMeasure.dirac (0 : X) (aT L m a) - VectorMeasure.dirac 0 (aP m a) =
        VectorMeasure.dirac 0 (aT L m a-aP m a) by
      ext E hE : 1
      rw [VectorMeasure.sub_apply]
      by_cases h0 : (0 : X) ∈ E
      · simp only [VectorMeasure.dirac_apply_of_mem hE h0]
      · simp only [VectorMeasure.dirac_apply_of_notMem h0, sub_zero]]
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, smul_zero,
      referenceUV_torusSteinerWeight_zero]
    exact mul_one _

end TiltedIsing.Impl.Reference.Packet7R1
