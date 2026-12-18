-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceCarry
public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderJetRealization
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import Mathlib.Tactic

/-! # Transporting a centered source bilinear as first derivatives -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private abbrev SourcePair := (ℝ × ℝ) × (ℝ × ℝ)
private abbrev Coordinate := Bool × Bool

/-- The displacement coordinate of the marked leg in the chosen direction. -/
@[expose] def continuumSourceJetComponent (i : Bool × Bool) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if i.1 then (if i.2 then x.2.2 else x.2.1) else (if i.2 then x.1.2 else x.1.1)

/-- The coordinate direction charged to one of the two ordered source
legs. The first index chooses the leg and the second the spatial axis. -/
@[expose] def continuumSourceJetDirection (i : Bool × Bool) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i.1 then (0, if i.2 then (0, 1) else (1, 0)) else
    (if i.2 then (0, 1) else (1, 0), 0)

private theorem coordinate_sum (x : SourcePair) : ∑ i, continuumSourceJetComponent i x • continuumSourceJetDirection i = x := by
  ext <;> simp [Fintype.sum_prod_type, continuumSourceJetComponent, continuumSourceJetDirection, Prod.smul_mk, smul_eq_mul]

private theorem component_continuous (i : Coordinate) : Continuous (continuumSourceJetComponent i) := by
  rcases i with ⟨_|_, _|_⟩ <;> unfold continuumSourceJetComponent <;> dsimp <;> fun_prop

private theorem component_norm_le (i : Coordinate) (x : SourcePair) :
    ‖continuumSourceJetComponent i x‖ ≤ ‖x.1‖ + ‖x.2‖ := by
  rcases i with ⟨_|_, _|_⟩ <;> simp only [continuumSourceJetComponent, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact (norm_fst_le _).trans (le_add_of_nonneg_right (norm_nonneg _))
    | exact (norm_snd_le _).trans (le_add_of_nonneg_right (norm_nonneg _))
    | exact (norm_fst_le _).trans (le_add_of_nonneg_left (norm_nonneg _))
    | exact (norm_snd_le _).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The signed displacement measure on the segment from the contact
to the two retained fermion positions relative to the source. -/
@[expose] noncomputable def continuumSourceJetMeasure
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) (i : Bool × Bool) :
    VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ :=
  referencePlanar_p115_taylorJetMeasure 0 μ id (continuumSourceJetComponent i)

/-- Apply a test to the signed source subtraction by differentiating
the entire test along the displacement. In a receiving history the
test includes the contracted lines and the retained probes together
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem continuumSource_centered_pair_eq_jet
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) [IsFiniteMeasure μ.variation]
    (hm : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => ‖x.1‖ + ‖x.2‖) μ.variation)
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 1 F) (hFi : μ.Integrable F)
    (K : ℝ) (hK : ∀ y, ‖fderiv ℝ F y‖ ≤ K) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; centeredSourceMeasure μ 0]) =
      ∑ i : Bool × Bool, ∫ᵛ y, fderiv ℝ F y (continuumSourceJetDirection i)
        ∂[ContinuousLinearMap.mul ℝ ℂ; continuumSourceJetMeasure μ i] := by
  rw [centeredSourceMeasure_pair μ 0 hFi]
  have hmi (i : Coordinate) : Integrable (continuumSourceJetComponent i) μ.variation :=
    hm.mono' (component_continuous i).aestronglyMeasurable
      (ae_of_all _ (component_norm_le i))
  exact referencePlanar_p115_firstOrderRemainder_eq_jetPairings_of_coordinates μ id measurable_id
    continuumSourceJetDirection
    (by rintro ⟨_|_, _|_⟩ <;> norm_num [continuumSourceJetDirection, Prod.norm_def])
    continuumSourceJetComponent
    (fun i => (component_continuous i).measurable) hmi coordinate_sum F hF K hK

/-- Spatial weight on the relative fermion pair together with its pinned
source, at the incoming or receiving momentum radius. -/
@[expose] noncomputable def continuumSourceJetWeight (κ s : ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (referenceUV_steinerTupleWeight κ
    (fun i : Fin 2 ⊕ Fin 1 => s • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) i))

private theorem continuumSourceJetWeight_measurable (κ s : ℝ) :
    Measurable (continuumSourceJetWeight κ s) := by
  let V (x : SourcePair) (i : Fin 2 ⊕ Fin 1) :=
    s • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) i
  have hV : Continuous V := by
    apply continuous_pi
    intro i
    rcases i with j | j
    · fin_cases j
      · change Continuous (fun x : SourcePair => s • x.1)
        exact (continuous_fst : Continuous (fun x : SourcePair => x.1)).const_smul s
      · change Continuous (fun x : SourcePair => s • x.2)
        exact (continuous_snd : Continuous (fun x : SourcePair => x.2)).const_smul s
    · change Continuous (fun _ : SourcePair => s • (0 : ℝ × ℝ))
      exact continuous_const
  exact ((referenceUV_steinerTupleWeight_continuous κ).comp hV).measurable.ennreal_ofReal

/-- The signed derivative measure pays only the first displacement
moment at the same spatial exponent. Contacts contribute zero to this
budget. Multiplying by the shell radius gives the dimensionless source
remainder weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem continuumSourceJetMeasure_weighted_le
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) [IsFiniteMeasure μ.variation]
    {κ s : ℝ} (hκ : 0 ≤ κ) (i : Bool × Bool) :
    (∫⁻ y, continuumSourceJetWeight κ s y ∂(continuumSourceJetMeasure μ i).variation) ≤
      ∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) * continuumSourceJetWeight κ s x ∂μ.variation := by
  let V (x : SourcePair) (i : Fin 2 ⊕ Fin 1) :=
    s • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) i
  have hW : Measurable (continuumSourceJetWeight κ s) :=
    (continuumSourceJetWeight_measurable κ s)
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le 0 μ id measurable_id
    (continuumSourceJetComponent i) (component_continuous i).measurable (continuumSourceJetWeight κ s) hW ?_).trans ?_
  · intro x t ht
    have hVt : V (t • x) = fun j => t • V x j := by
      funext j
      rcases j with j | j
      · fin_cases j <;> exact smul_comm _ _ _
      · simp [V]
    change ENNReal.ofReal (referenceUV_steinerTupleWeight κ (V (t • x))) ≤
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (V x))
    rw [hVt]
    exact referencePlanar_p115_steinerWeight_smul_le t κ ht.1.le ht.2 hκ (V x)
  · apply lintegral_mono
    intro x
    simp only [id_eq]
    rw [← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (component_norm_le i x)) le_rfl

private theorem sourceJetWeight_relativePair (κ s : ℝ)
    (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
    continuumSourceJetWeight κ s (sourceRelativePair x) =
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i)) := by
  have hx (i : Fin 2 ⊕ Fin 1) :
      s • Sum.elim (Fin.cons (sourceRelativePair x).1 (Fin.cons (sourceRelativePair x).2 Fin.elim0))
        (fun _ => (0 : ℝ × ℝ)) i = -(s • x (.inr 0)) + s • x i := by
    rcases i with p | p
    · fin_cases p <;> simp [sourceRelativePair, sub_eq_add_neg, add_comm]
    · have hp : p = 0 := Subsingleton.elim _ _
      subst p
      simp
  simp only [continuumSourceJetWeight, hx]
  have htranslate (dec : DecidableEq (ℝ × ℝ)) :
      @referenceUV_steinerTupleWeight (Fin 2 ⊕ Fin 1) _ _ _ dec κ
          (fun i => -(s • x (.inr 0)) + s • x i) =
        @referenceUV_steinerTupleWeight (Fin 2 ⊕ Fin 1) _ _ _ dec κ (fun i => s • x i) := by
    rw [Subsingleton.elim dec (Classical.decEq (ℝ × ℝ))]
    exact referencePlanar_steinerTupleWeight_translate κ (-(s • x (.inr 0))) (fun i => s • x i)
  exact congrArg ENNReal.ofReal (htranslate _)

/-- After reanchoring the signed incoming bilinear at its marked source,
one derivative on the receiving history spends exactly the incoming
dimensionless first-moment budget. The factor s is the derivative's
extra shell power (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem continuumSourceJetMeasure_scaled_mass_le
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (i : Bool × Bool) :
    ENNReal.ofReal s * (∫⁻ y, continuumSourceJetWeight κ s y
        ∂(continuumSourceJetMeasure (μ.map sourceRelativePair) i).variation) ≤
      ∫⁻ x, continuumSourceRemainderWeight κ s (k := 0) x ∂μ.variation := by
  let W (y : SourcePair) := ENNReal.ofReal (‖y.1‖ + ‖y.2‖) * continuumSourceJetWeight κ s y
  have hmap : Measurable sourceRelativePair := by unfold sourceRelativePair; fun_prop
  have hW : Measurable W := (by fun_prop : Measurable (fun y : SourcePair =>
    ENNReal.ofReal (‖y.1‖ + ‖y.2‖))).mul
    (continuumSourceJetWeight_measurable κ s)
  have : IsFiniteMeasure ((μ.map sourceRelativePair).variation) :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  calc
    _ ≤ ENNReal.ofReal s * (∫⁻ y, W y ∂(μ.map sourceRelativePair).variation) :=
      mul_le_mul' le_rfl (continuumSourceJetMeasure_weighted_le _ hκ i)
    _ ≤ ENNReal.ofReal s * (∫⁻ x, W (sourceRelativePair x) ∂μ.variation) := by
      apply mul_le_mul' le_rfl
      exact (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq (lintegral_map hW hmap)
    _ = _ := by
      have hWr : Measurable (fun x => W (sourceRelativePair x)) := hW.comp hmap
      rw [← lintegral_const_mul (μ := μ.variation) (ENNReal.ofReal s) hWr]
      apply lintegral_congr
      intro x
      simp only [W, sourceJetWeight_relativePair, continuumSourceRemainderWeight, pow_zero,
        ENNReal.ofReal_one, one_mul, ite_true]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hs, mul_comm]
      rfl

end TiltedIsing.Impl.Reference.Packet7R1
