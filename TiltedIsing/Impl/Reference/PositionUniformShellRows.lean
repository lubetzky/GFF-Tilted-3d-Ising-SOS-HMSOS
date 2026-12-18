-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellFixedInputLimit
import TiltedIsing.Impl.Reference.PositionUniformTrimmedSubset
import TiltedIsing.Impl.Reference.PositionUniformTrimBranch
import TiltedIsing.Impl.Reference.PositionCarryEnvelope
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import Mathlib.Tactic

/-! # Uniform common-input shell comparison from the Wick envelopes -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Sum the common-input ordinary shell comparison in the outgoing
weighted mass, using the rooted Wick envelope and the signed contact limit. -/
theorem selectedPositionOrdinaryShellRows_fixedInput_tendsto_of_varyingCoupling_and_envelopes
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      [Fintype (C 0)] (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(V n a).variation) < ⊤) →
      ∀ {Side : Type} {l : Filter Side} [l.IsCountablyGenerated] [l.NeBot]
        (side : Side → Ioi (0 : ℝ)) (g : Side → ℂ)
        (aT aP : Side → ∀ n, C n → ℂ),
      Tendsto (fun L => (side L).val) l atTop →
      (∀ L, ‖nativeStepRatio D (g L) j‖ ≤ 1/2) →
      (∀ L, ‖(nativeDivisor D (g L) (j+1))⁻¹‖ ≤ 2) →
      (∀ a, Tendsto (fun L => aT L 0 a - aP L 0 a) l (𝓝 0)) →
      let out := nativePositionShellWordLabels labels contacts
      let w (L : Side) (a : NativePositionShellLabel labels (C := C) 0) :=
        let T := (packet7InitialRadius D/2)*(side L).val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) (side L).property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        nativeJetMass T κ ρ (R/2) (R/2) (out.directions 0 a)
          (nativePositionShellRowsT labels contacts D (g L) j (side L).val V (aT L) 0 a -
            nativePositionShellRowsP labels contacts D (g L) j V (aP L) 0 a)
      ∀ (N : ∀ r, NativePositionShellTuple I 0 r → ℝ≥0∞),
        (∑' r, ∑' p, N r p) < ⊤ →
        (∀ᶠ L in l, ∀ r (p : NativePositionShellTuple I 0 r),
          (∑' k : NativePositionWickBranch labels 0 p,
            w L (.wick r p k.1.val k.1.property k.2)) ≤ N r p) →
        Tendsto (fun L => ∑' a, w L a) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hWick⟩ := selectedPositionRetainedSubset_trimmedVariation_tendsto_of_varyingCoupling P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j I C labels contacts V _ κ κ' ρ hκ hReserve hCap hρ D R
    hPlaneMass hDirs hStrong Side l _ _ side g aT aP hSide hz hDiv hContacts out w N hN hW
  let m : Fin 2 := 0
  let ζ (L : Side) := nativeDivisor D (g L) (j+1)
  let t (L : Side) : Ioi (0 : ℝ) := ⟨(packet7InitialRadius D/2)*(side L).val,
    mul_pos (packet7InitialRadius_half_pos D) (side L).property⟩
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hMass (n : Fin 2) (a : I n) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤ := by
    let : Nonempty (Fin (labels.degree n a) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n a⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hReserve.le
      (R • x)).trans_lt (hStrong n a)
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
      (labels.positive m a) (labels.even m a) (t L).val κ ρ R hκ hρ hR 1 (ζ L) (by simpa only [mul_one] using hDiv L) (V m a)
  apply nativePositionShellLabel_tsum_tendsto_of_rowLimits_and_envelopes
    labels m w M N hM hN hCar hW
  intro a
  let Trow (L : Side) :=
    haveI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    nativePositionShellRowsT labels contacts D (g L) j (side L).val V (aT L) m
  let Prow (L : Side) := nativePositionShellRowsP labels contacts D (g L) j V (aP L) m
  let S (a : NativePositionShellLabel labels (C := C) m) (L : Side) :=
    haveI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(Trow L a - Prow L a).variation
  suffices hS : Tendsto (S a) l (𝓝 0) by
    let A := ENNReal.ofReal (ρ^(out.degree m a) * (Real.sqrt (R/2))^(out.degree m a) *
      (R/2)^(ordinaryJetOrder (out.directions m a) + m.val) / (R/2)^2)
    have h := ENNReal.Tendsto.const_mul (a := A) hS (Or.inr ENNReal.ofReal_ne_top)
    change Tendsto (fun L : Side => A * S a L) l (𝓝 0)
    simpa only [mul_zero] using h
  have ht : Tendsto (fun L : Side => (t L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 hSide
  cases a with
  | carry a k =>
    let : Nonempty (Fin (labels.degree m a) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m a⟩⟩
    letI : ∀ _ : Side, IsFiniteMeasure (V m a).variation := fun _ => hFin m a
    have hT (L : Side) :
        haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
        (∫⁻ x, referenceUV_torusSteinerWeight (R*(t L).val) κ (R • x) ∂(V m a).variation) < ⊤ := by
      letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
      exact (lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar
        (R*(t L).val) κ hκ.le (R • x))).trans_lt (hMass m a)
    have hZero : Tendsto (fun L : Side =>
        haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(t L).val) κ (R • x)
          ∂(V m a - V m a).variation) l (𝓝 0) := by
      simpa only [sub_self, VectorMeasure.variation_zero, lintegral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0))
    let tr := nativePositionCarryTrim labels a
    let error (L : Side) :=
      haveI : Fact (0 < (t L).val) := ⟨(t L).property⟩
      haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
      haveI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
        ∂(tr.measure (nativePositionTrimGeometryT (t L).val R hR) (V m a) k -
          tr.measure nativePositionTrimGeometryP (V m a) k).variation
    have hErr : Tendsto error l (𝓝 0) :=
      tr.weightedVariation_tendsto_of_input_and_spatialReserve t ht R κ hR hκ
        (fun _ => V m a) (fun _ => V m a) κ' hReserve _ (hStrong m a).ne
        (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall hT) hZero k
    let B := ENNReal.ofReal ((2 : ℝ)^(labels.degree m a/2))
    have hBound := ENNReal.Tendsto.const_mul (a := B) hErr (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
      (fun _ => zero_le) (fun L => ?_)
    letI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    letI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    let MT := tr.measure (nativePositionTrimGeometryT (t L).val R hR) (V m a) k
    let MP := tr.measure nativePositionTrimGeometryP (V m a) k
    let c := (ζ L)⁻¹ ^ (labels.degree m a/2)
    simp only [S, Trow, Prow, nativePositionShellRowsT, nativePositionShellRowsP,
      nativePositionShellCoefficients, nativePositionPlaneOutputDivisor_eq, m, ite_true,
      one_pow, one_smul]
    change (∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(c • MT - c • MP).variation) ≤ B * error L
    rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    change ‖c‖ₑ ≤ B
    rw [← ofReal_norm, norm_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hDiv L) _)
  | wick r p K _ k =>
    letI (a : Fin (r+1)) : IsFiniteMeasure (V _ (p a)).variation := hFin _ _
    have h := hWick i j K 0 (fun a => labels.directions _ (p a)) (fun a z => hDirs _ _ z)
      (nativePositionTupleSource (m := 0) (r := r))
      (fun a => ⟨.inl ⟨0, labels.positive _ (p a)⟩⟩) (fun a => labels.even _ (p a))
      (nativePositionSourceDegree_le m) (fun a => V _ (p a)) (fun _ => 1)
      (((r+1 : ℕ) : ℂ)⁻¹) k κ κ' hκ hReserve hCap (fun a => hStrong _ _)
      side g ζ hSide hz hDiv
    have hZero (a : Fin (r+1)) : nativePositionTupleSector 0 a = 0 := by
      cases a using Fin.cases <;> rfl
    simp only [S, Trow, Prow, nativePositionShellRowsT, nativePositionShellRowsP,
      nativePositionShellCoefficients, nativePositionPlaneOutputDivisor_eq,
      nativePositionShellWordLabels, m, t, ζ, D, R, ite_true, hZero]
    exact h
  | contact a =>
    let X := (Fin (contacts.degree m a) ⊕ Fin m.val) → ℝ × ℝ
    letI : Nonempty (Fin (contacts.degree m a) ⊕ Fin m.val) := ⟨.inl ⟨0, contacts.positive m a⟩⟩
    have h : Tendsto (fun L => ‖aT L m a - aP L m a‖ₑ) l (𝓝 0) := by
      simpa only [enorm_zero] using (hContacts a).enorm
    convert h using 1
    funext L
    letI : Fact (0 < (R/2)*(t L).val) := ⟨mul_pos (half_pos hR) (t L).property⟩
    change (∫⁻ x : X, referenceUV_torusSteinerWeight ((R/2)*(t L).val) κ ((R/2) • x)
      ∂(VectorMeasure.dirac (0 : X) (aT L m a) - VectorMeasure.dirac 0 (aP L m a)).variation) = _
    rw [show VectorMeasure.dirac (0 : X) (aT L m a) - VectorMeasure.dirac 0 (aP L m a) =
        VectorMeasure.dirac 0 (aT L m a-aP L m a) by
      ext E hE : 1
      rw [VectorMeasure.sub_apply]
      by_cases h0 : (0 : X) ∈ E
      · simp only [VectorMeasure.dirac_apply_of_mem hE h0]
      · simp only [VectorMeasure.dirac_apply_of_notMem h0, sub_zero]]
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, smul_zero,
      referenceUV_torusSteinerWeight_zero]
    exact mul_one _

end TiltedIsing.Impl.Reference.Packet7R1
