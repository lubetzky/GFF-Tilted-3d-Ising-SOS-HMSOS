-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RatioRestricted
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ContractedObservation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity
import Mathlib.Tactic

/-! # Observation and the marked incoming field divisor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A carry readout bound and the contracted-row estimate control the
whole ordinary observation. The trimmed carry is a positive subfamily
of the fixed-trim mass already supplied by the wide prefix. -/
theorem KernelChart.item4_ordinaryObservation_of_carry_and_pretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ L : ℝ, 0 < L ∧ ∀ {j : ℕ} (U : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p)
        (b m a p : ℝ), 1 ≤ b → 0 ≤ m → 0 ≤ a → 0 ≤ p →
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let O := U.contract g
        let I := (JetKernelOneStepCanonicalSelfIndex × U.Ix) ⊕
          ((n : ℕ) × JetKernelOneStepColorDatum (n + 2) × (Fin (n + 2) → U.Ix))
        (∑' i, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t) ≤ ENNReal.ofReal m →
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((U.term i).localReadout t)‖) ≤ ENNReal.ofReal a →
        (∑' i : I, (wickJoinedReweight (O.term (.inr i)) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal p →
        (∑' i, D.item4OutputActivity (j + 1) κ b (O.term i)) ≤ ENNReal.ofReal (m + a + L * p) := by
  obtain ⟨cap, hcap, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨L, hL, hOut⟩ := hOut κ hκ hk
  refine ⟨L, hL, ?_⟩
  intro j U g b m a p hb hm ha hp hv s t O I hTrim hCarry hPre
  have hCon := hOut b hb (j + 1) hv (fun i : I => O.term (.inr i)) p hp hPre
  have hRest : (∑' i : I, ENNReal.ofReal ‖jetFlowLocalEncode ((O.term (.inr i)).localReadout t)‖) ≤
      ENNReal.ofReal (L * p) := (ENNReal.tsum_le_tsum fun _ => le_add_of_nonneg_left bot_le).trans hCon
  simp only [KernelChart.item4OutputActivity, ENNReal.tsum_add]
  have he : (∑' i : O.Ix, ENNReal.ofReal ‖jetFlowLocalEncode ((O.term i).localReadout t)‖) =
      (∑' i : U.Ix, ENNReal.ofReal ‖jetFlowLocalEncode ((U.term i).localReadout t)‖) +
      (∑' i : I, ENNReal.ofReal ‖jetFlowLocalEncode ((O.term (.inr i)).localReadout t)‖) :=
    ENNReal.summable.tsum_sum ENNReal.summable
  rw [he]
  exact (add_le_add hTrim (add_le_add hCarry hRest)).trans_eq (by
    rw [← ENNReal.ofReal_add ha (mul_nonneg hL.le hp), ← ENNReal.ofReal_add hm (by positivity)]
    exact congrArg ENNReal.ofReal (by ring))

/-- At a positive birth the derivative in the incoming ratio is a
degree multiplier on the ordinary observation, at the same literal
root address. In the tagged restriction the coefficient retains the
tagged ordinary activity. -/
theorem KernelChart.item4_positiveRatioBirthMass_of_wideObservation (D : KernelChart)
    (κ b B : ℝ) (hb : 0 < b) (hbB : b < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
      (j : ℕ) (x v : Item4EndpointCoordinates D.p Q J) (a m : ℝ),
      0 ≤ a → 0 ≤ m →
      let p := x.pencil P.activity P.relativeActivity P.ratio
      let d := v.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + p.history
      let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
      let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let ζ := 1 + (u (j + 1)).2
      let z := (d.history (j + 1)).2
      let O := D.item4AddressedOut V u g (j + 1)
      let K := P.seed x v (j + 1) .endpoint
      1 / 2 ≤ ‖ζ‖ →
      (∑' i, D.item4OutputActivity (j + 1) κ B (O.term i)) ≤ ENNReal.ofReal a →
      (∑' i : {i : O.Ix // O.initialR i = true}, D.item4OutputActivity (j + 1) κ B (O.term i.val)) ≤
        ENNReal.ofReal m →
      (∑' i : Item4RootIx (j + 1), D.item4OutputActivity (j + 1) κ b (K.term (.inr i))) ≤
        ENNReal.ofReal (C * ‖z‖ * a) ∧
      (∑' i : {i : Item4SeedIx D.loc (j + 1) .endpoint // K.initialR i = true},
        D.item4OutputActivity (j + 1) κ b (K.term i.val)) ≤ ENNReal.ofReal (C * ‖z‖ * m) := by
  obtain ⟨C, hC, hMass⟩ := D.item4_ratioBirth_activity_of_wide b B hb hbB
  refine ⟨C, hC, ?_⟩
  intro J Q P j x v a m ha hm p d u g V ζ z O K hζ hA hM
  let Z := Item4RootIx (j + 1)
  let f (n : ℕ) := -(n : ℂ) * z / ζ
  have hTerm (i : Z) : K.term (.inr i) = (O.term i).degreeMultiply f := rfl
  have hCoe : 0 ≤ C * ‖z‖ := mul_nonneg hC.le (norm_nonneg _)
  have hFull := (hMass (j + 1) κ O.term z ζ hζ).trans (mul_le_mul_right hA _)
  have hTag := (hMass (j + 1) κ (fun i : {i : Z // O.initialR i = true} => O.term i.val) z ζ hζ).trans
    (mul_le_mul_right hM _)
  constructor
  · simp_rw [hTerm]
    exact hFull.trans_eq (ENNReal.ofReal_mul hCoe).symm
  · let I := {i : Item4SeedIx D.loc (j + 1) .endpoint // K.initialR i = true}
    let T := {i : Z // O.initialR i = true}
    let e : I ≃ T :=
      { toFun := fun i => match i with
          | ⟨.inl _, hi⟩ => Bool.noConfusion hi
          | ⟨.inr i, hi⟩ => ⟨i, hi⟩
        invFun := fun i => ⟨.inr i.val, i.property⟩
        left_inv := by rintro ⟨i, hi⟩; cases i with
          | inl i => exact Bool.noConfusion hi
          | inr i => rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑' i : T, D.item4OutputActivity (j + 1) κ b ((O.term i.val).degreeMultiply f) := by
        rw [← e.tsum_eq]
        apply tsum_congr
        rintro ⟨i, hi⟩
        cases i with
        | inl i => exact Bool.noConfusion hi
        | inr i => rfl
      _ ≤ _ := hTag.trans_eq (ENNReal.ofReal_mul hCoe).symm

end TiltedIsing.Impl.RG.Packet3
