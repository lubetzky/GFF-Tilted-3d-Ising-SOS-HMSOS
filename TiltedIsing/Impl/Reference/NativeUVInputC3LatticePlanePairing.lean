-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # The signed lattice pairing of the limiting labelled C.3 coefficients

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The anchor of the canonical coefficient
is mapped to the root of the physical lattice row. The other slots
retain their field and source labels under the same relabelling.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The first field slot is the anchor of a positive-field coefficient. -/
@[expose] def nativeUVC3LatticeSlots (f m : ℕ) (hf : 2 ≤ f) :
    Fin (f+m-1+1) ≃ (Fin f ⊕ Fin m) :=
  (finCongr (by omega : f+m-1+1 = f+m)).trans finSumFinEquiv.symm

/-- The sampled root is the canonical first field slot. -/
theorem nativeUVC3LatticeSlots_zero (f m : ℕ) (hf : 2 ≤ f) :
    nativeUVC3LatticeSlots f m hf 0 = .inl ⟨0, by omega⟩ := by
  apply finSumFinEquiv.injective
  rw [nativeUVC3LatticeSlots, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem latticeSlots_pin (f m : ℕ) (hf : 2 ≤ f)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hpin : ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0) :
    let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ nativeUVC3LatticeSlots f m hf
    ∀ᵐ x ∂(W.map R).variation, x 0 = 0 := by
  intro R
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  refine ae_mono VectorMeasure.variation_map_le
    ((ae_map_iff hR.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton 0))).mpr ?_)
  simpa only [R, Function.comp_apply, nativeUVC3LatticeSlots_zero, Set.mem_singleton_iff] using hpin

/-- The signed labelled coefficient has the same conserved Fourier
pairing after sampling at the physical lattice positions. This
specializes to each pinned coefficient of the plane UV limit. -/
theorem packet7C3PlaneCoefficient_fourier
    (G : AdaptedInfraredCutoffData) (f m : ℕ) (hf : 2 ≤ f)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure W.variation]
    (hpin : ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G 0)
    (hzero : ∑ i, q i = 0) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let E := nativeUVC3LatticeSlots f m hf
    let e := (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos G)).symm
    let ν := (W.map (fun x => x ∘ E)).map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell 0
    let F (y : RGAnchoredPositionTuple (f+m-1)) := referencePlanar_sampledValue k ν y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable F ∧ (∑' y, F y) =
      ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q i)) (x (E i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; W] := by
  intro P s E e ν k F
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ E
  let U := W.map R
  letI : IsFiniteMeasure U.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  let test (x : Fin (f+m-1+1) → ℝ × ℝ) :=
    ∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q i)) (x i)
  have ht : Continuous test :=
    continuous_finsetProd _ fun i _ => (o4WardSamplingPhase_continuous _).comp (continuous_apply i)
  have htR : W.Integrable (test ∘ R) := by
    refine Integrable.of_bound (ht.measurable.comp hR).aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    simp [test, norm_prod, o4WardSamplingPhase_norm]
  obtain ⟨hF,h⟩ := packet7C3PlaneSample_fourier G s (packet7C3PositionScale_pos G)
    0 (f+m-1) q hq hzero U (latticeSlots_pin f m hf W hpin)
  refine ⟨hF,h.trans ?_⟩
  exact VectorMeasure.integral_map hR ht.measurable.aestronglyMeasurable htR

/-- The labelled sample has the same weighted row estimate before
and after putting the prescribed anchor first. -/
theorem packet7C3PlaneCoefficient_weighted_le :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (G : AdaptedInfraredCutoffData) (A κ κ' : ℝ), 1 ≤ A →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A →
        0 ≤ κ → κ ≤ c → Real.sqrt A * κ ≤ κ' →
      ∀ (f m : ℕ) (hf : 2 ≤ f) (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure W.variation],
        (∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0) →
        let s := packet7InitialRadius G / 2
        let σ := infraredScale G.shell 0
        let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) s
          (packet7C3PositionScale_pos G)).symm
        let U := (W.map (fun x => x ∘ nativeUVC3LatticeSlots f m hf)).map (fun x => e ∘ x)
        let k := (jetF54SamplingKernel G).kernel G.shell 0
        (∑' y : RGAnchoredPositionTuple (f+m-1),
          referencePlanar_steinerWeight κ (fun i => σ • rgIntegerDisplacement (y.val i)) *
            ‖referencePlanar_sampledValue k U y.val‖ₑ) ≤
          B^(f+m) * (ENNReal.ofReal (A^2) * ∫⁻ x, referencePlanar_steinerWeight κ' x ∂W.variation) := by
  classical
  obtain ⟨B,hB,c,hc,H⟩ := packet7C3PlaneSample_weighted_le
  refine ⟨B,hB,c,hc,?_⟩
  intro G A κ κ' hA hnorm hκ hκc hκ' f m hf W hW hpin s σ e U k
  let E := nativeUVC3LatticeSlots f m hf
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ E
  let V := W.map R
  letI : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have hρ : (∫⁻ x, referencePlanar_steinerWeight κ' x ∂V.variation) ≤
      ∫⁻ x, referencePlanar_steinerWeight κ' x ∂W.variation := by
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨E 0⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ') hR]
    refine le_of_eq (lintegral_congr fun x => ?_)
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
    rw [show Finset.univ.image (R x) = Finset.univ.image x from finset_univ_image_comp_equiv x E]
  have h := H G A κ κ' hA hnorm hκ hκc hκ' (f+m-1) V (latticeSlots_pin f m hf W hpin)
  rw [show B^(f+m-1+1) = B^(f+m) by rw [show f+m-1+1 = f+m by omega]] at h
  exact h.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hρ))

end TiltedIsing.Impl.Reference
