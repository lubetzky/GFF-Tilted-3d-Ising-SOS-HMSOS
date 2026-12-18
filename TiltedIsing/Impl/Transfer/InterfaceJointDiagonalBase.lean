-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderProbability
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
import TiltedIsing.Impl.Transfer.InterfaceDecoderCovariance

/-! # The base input to the actual interface joint diagonal limit -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Sos
open scoped InterfaceDiscreteMeasurable ENNReal

/-- The base marginal of the joint coupling is the orientation encoding of the
perturbed image measure (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceJointLaw_baseMarginal_largeBeta {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)),
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).map Prod.snd =
        (interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn).map
          interfaceJointBaseField := by
  obtain ⟨β₁, hcoe⟩ := interfaceJointLaw_coe_of_large_beta U
  obtain ⟨β₂, hbudget⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ Θ n hn => ?_⟩
  rw [hcoe β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn]
  classical
  let μ := interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
  have hsum : ∀ (E : Set ((ℤ × ℤ) → InterfaceJointLimitBase)), MeasurableSet E →
      ∀ M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2,
      ((interfaceCompleteHistoryMeasure U β hn M).map (interfaceJointEncode U β M))
          (Prod.snd ⁻¹' E) = (Measure.dirac (interfaceJointBaseField M)) E := by
    intro E hE M
    have hb := hbudget β ((le_max_right _ _).trans hβ)
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      hn M.1 M.2
    let : IsProbabilityMeasure (interfaceCompleteHistoryMeasure U β hn M) :=
      interfaceCompleteHistoryMeasure_isProbabilityMeasure U β hn M hb.1 hb.2.1
    rw [Measure.map_apply (measurable_interfaceJointEncode U β M) (measurable_snd hE),
      Measure.dirac_apply' _ hE]
    change (interfaceCompleteHistoryMeasure U β hn M)
      {X : InterfaceHistoryOf M | interfaceJointBaseField M ∈ E} = _
    by_cases hM : interfaceJointBaseField M ∈ E <;> simp [hM]
  ext E hE
  rw [Measure.map_apply measurable_snd hE, interfaceJointMeasure,
    Measure.sum_apply _ (measurable_snd hE)]
  simp_rw [Measure.smul_apply, hsum E hE]
  have hbase : Measurable (interfaceJointBaseField
      (n := n) (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2)) := measurable_from_top
  change (∑' M, μ {M} • Measure.dirac (interfaceJointBaseField M) E) =
    μ.map interfaceJointBaseField E
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.map_apply hbase hE, Measure.sum_apply _ (hbase hE)]
  simp_rw [Measure.smul_apply, Measure.dirac_apply' _ hE,
    Measure.dirac_apply' _ (hbase hE), Set.indicator_apply, Set.mem_preimage, Pi.one_apply]

private def interfaceBaseShift (z : JointDiagonalShift)
    (x : (ℤ × ℤ) → Fin 3) : (ℤ × ℤ) → Fin 3 :=
  fun p => x (p + z.toAdd)

private theorem interfaceBaseShift_measurable (z : JointDiagonalShift) :
    Measurable (interfaceBaseShift z) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem interfaceBaseShift_observe (z : JointDiagonalShift)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    interfaceBaseShift z (interfaceBlackOrientationField M) =
      interfaceBlackOrientationField (TiltedIsing.Impl.Dimers.translatePlaneMatching (-z.toAdd) M) := by
  rw [interfaceBlackOrientationField_translate]
  rfl

private theorem interfaceBaseEventMixing (L : StationaryErgodicLozengeLaw)
    (hmix : HmsosMixingLozengeLaw L) (E F : Set ((ℤ × ℤ) → Fin 3))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    let μ := interfaceLozengeBaseLaw L
    Tendsto (fun z : JointDiagonalShift => μ.real (E ∩ interfaceBaseShift z ⁻¹' F)) cofinite
      (𝓝 (μ.real E * μ.real F)) := by
  dsimp only [interfaceLozengeBaseLaw]
  have hm := measurable_interfaceBlackOrientationField
  have ht := (hmix (interfaceBlackOrientationField ⁻¹' E)
    (interfaceBlackOrientationField ⁻¹' F) (hm hE) (hm hF)).comp
    ((neg_injective.comp Multiplicative.toAdd.injective : Function.Injective
      (fun z : JointDiagonalShift => -z.toAdd)).tendsto_cofinite)
  rw [map_measureReal_apply hm hE, map_measureReal_apply hm hF]
  apply ht.congr
  intro z
  rw [map_measureReal_apply hm (hE.inter (interfaceBaseShift_measurable z hF))]
  have heq : interfaceBlackOrientationField ⁻¹' (E ∩ interfaceBaseShift z ⁻¹' F) =
      (interfaceBlackOrientationField ⁻¹' E) ∩
        translatePlaneMatching (-z.toAdd) ⁻¹' (interfaceBlackOrientationField ⁻¹' F) := by
    ext M
    simp only [Set.mem_preimage, Set.mem_inter_iff, interfaceBaseShift_observe]
  rw [heq]
  rfl

/-- The base mixing input of the joint-limit criterion follows from source
mixing of the tiling image (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The orientation
window is finite, so expand both observables in its atoms as in
`hmsosJointReferenceBaseMixing`. -/
theorem interfaceJointDiagonal_baseMixing_of_lozengeMixing (L : StationaryErgodicLozengeLaw)
    (hmix : HmsosMixingLozengeLaw L) :
    @JointLimitBaseMixing JointDiagonalShift (ℤ × ℤ) (Fin 3) _
      jointDiagonalSiteAction _ (interfaceLozengeBaseLaw L) := by
  classical
  let μ := interfaceLozengeBaseLaw L
  have hν : IsProbabilityMeasure μ := by
    let : IsProbabilityMeasure L.measure := L.probability
    exact (Measure.isProbabilityMeasure_map_iff
      measurable_interfaceBlackOrientationField.aemeasurable).2 inferInstance

  intro f g
  let E (a : f.window → Fin 3) : Set ((ℤ × ℤ) → Fin 3) := f.window.restrict ⁻¹' {a}
  let F (b : g.window → Fin 3) : Set ((ℤ × ℤ) → Fin 3) := g.window.restrict ⁻¹' {b}
  have he (a) : MeasurableSet (E a) :=
    (measurableSet_singleton _).preimage (Finset.measurable_restrict f.window)
  have hf (b) : MeasurableSet (F b) :=
    (measurableSet_singleton _).preimage (Finset.measurable_restrict g.window)
  have hpres (z : JointDiagonalShift) (b) : μ.real (interfaceBaseShift z ⁻¹' F b) = μ.real (F b) := by
    have hm := measurable_interfaceBlackOrientationField
    dsimp only [μ, interfaceLozengeBaseLaw]
    rw [map_measureReal_apply hm (interfaceBaseShift_measurable z (hf b)), map_measureReal_apply hm (hf b)]
    unfold Measure.real
    congr 1
    have hpre : interfaceBlackOrientationField ⁻¹' (interfaceBaseShift z ⁻¹' F b) =
        translatePlaneMatching (-z.toAdd) ⁻¹' (interfaceBlackOrientationField ⁻¹' F b) := by
      ext M
      simp only [Set.mem_preimage, interfaceBaseShift_observe]
    rw [hpre, L.stationary_set z.toAdd _ (hm (hf b))]
  let : IsProbabilityMeasure μ := hν
  let I (A : Set ((ℤ × ℤ) → Fin 3)) := A.indicator (fun _ => (1 : ℝ))
  have hint (A : Set ((ℤ × ℤ) → Fin 3)) (hA : MeasurableSet A) : Integrable (I A) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hval (k : JointLimitCylinder (ℤ × ℤ) (Fin 3)) (x : (ℤ × ℤ) → Fin 3) :
      k.eval x = ∑ a : k.window → Fin 3, k.value a * I (k.window.restrict ⁻¹' {a}) x := by
    rw [Finset.sum_eq_single (k.window.restrict x)]
    · simp [I, JointLimitCylinder.eval]
    · intro a _ ha
      simp [I, Ne.symm ha]
    · simp
  have hcov (z : JointDiagonalShift) :
      jointLimitCovariance μ f.eval (g.eval ∘ interfaceBaseShift z) =
        ∑ a : f.window → Fin 3, ∑ b : g.window → Fin 3,
          f.value a * g.value b *
            (μ.real (E a ∩ interfaceBaseShift z ⁻¹' F b) - μ.real (E a) * μ.real (F b)) := by
    have h₁ : f.eval = fun x => ∑ a : f.window → Fin 3, f.value a * I (E a) x :=
      funext (hval f)
    have h₂ : g.eval ∘ interfaceBaseShift z =
        fun x => ∑ b : g.window → Fin 3, g.value b * I (interfaceBaseShift z ⁻¹' F b) x := by
      funext x
      exact hval g (interfaceBaseShift z x)
    have hmul (a : f.window → Fin 3) (b : g.window → Fin 3) (x : (ℤ × ℤ) → Fin 3) :
        (f.value a * I (E a) x) * (g.value b * I (interfaceBaseShift z ⁻¹' F b) x) =
          (f.value a * g.value b) * I (E a ∩ interfaceBaseShift z ⁻¹' F b) x := by
      by_cases h₁ : x ∈ E a <;> by_cases h₂ : x ∈ interfaceBaseShift z ⁻¹' F b <;>
        simp [I, h₁, h₂]
    have hI (A : Set ((ℤ × ℤ) → Fin 3)) (hA : MeasurableSet A) (c : ℝ) :
        (∫ x, c * I A x ∂μ) = c * μ.real A := by
      rw [integral_const_mul]
      exact congrArg (c * ·) (integral_indicator_one hA)
    have hmeanF : (∫ x, f.eval x ∂μ) =
        ∑ a : f.window → Fin 3, f.value a * μ.real (E a) := by
      rw [h₁, integral_finsetSum _ (fun a _ => (hint _ (he a)).const_mul _)]
      exact Finset.sum_congr rfl fun a _ => hI _ (he a) _
    have hmeanG : (∫ x, (g.eval ∘ interfaceBaseShift z) x ∂μ) =
        ∑ b : g.window → Fin 3, g.value b * μ.real (F b) := by
      rw [h₂, integral_finsetSum _
        (fun b _ => (hint _ (interfaceBaseShift_measurable z (hf b))).const_mul _)]
      apply Finset.sum_congr rfl
      intro b _
      rw [hI _ (interfaceBaseShift_measurable z (hf b)), hpres]
    have hprod : (∫ x, f.eval x * (g.eval ∘ interfaceBaseShift z) x ∂μ) =
        ∑ a : f.window → Fin 3, ∑ b : g.window → Fin 3,
          (f.value a * g.value b) * μ.real (E a ∩ interfaceBaseShift z ⁻¹' F b) := by
      rw [h₁, h₂]
      simp_rw [Finset.sum_mul, Finset.mul_sum, hmul]
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
        (hint _ ((he a).inter (interfaceBaseShift_measurable z (hf b)))).const_mul _)]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ =>
        (hint _ ((he a).inter (interfaceBaseShift_measurable z (hf b)))).const_mul _)]
      exact Finset.sum_congr rfl fun b _ => hI _ ((he a).inter (interfaceBaseShift_measurable z (hf b))) _
    unfold jointLimitCovariance
    rw [hprod, hmeanF, hmeanG]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  change Tendsto (fun z : JointDiagonalShift => jointLimitCovariance μ f.eval
    (fun x => g.eval (fun p => x (p - (z⁻¹).toAdd)))) cofinite (𝓝 0)
  simp only [toAdd_inv, sub_neg_eq_add]
  change Tendsto (fun z : JointDiagonalShift => jointLimitCovariance μ f.eval (g.eval ∘ interfaceBaseShift z))
    cofinite (𝓝 0)
  simp_rw [hcov]
  have ht (a : f.window → Fin 3) (b : g.window → Fin 3) :
      Tendsto (fun z : JointDiagonalShift => f.value a * g.value b *
        (μ.real (E a ∩ interfaceBaseShift z ⁻¹' F b) - μ.real (E a) * μ.real (F b))) cofinite (𝓝 0) := by
    have h₀ : Tendsto (fun z : JointDiagonalShift => μ.real (E a ∩ interfaceBaseShift z ⁻¹' F b))
        cofinite (𝓝 (μ.real (E a) * μ.real (F b))) := interfaceBaseEventMixing L hmix _ _ (he a) (hf b)
    have h := (h₀.sub (tendsto_const_nhds (x := μ.real (E a) * μ.real (F b)))).const_mul
      (f.value a * g.value b)
    simpa only [sub_self, mul_zero] using h
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => ht a b)

/-- At fixed periods the base field determines the finite-volume tiling.
Every white triangle has a mate among the black triangles, whose orientations
are already recorded. -/
theorem interfaceJointBaseField_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (interfaceJointBaseField (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) := by
  intro M N h
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M.1
  let Q := physicalMatchingEquiv n Θ₁ Θ₂ N.1
  have hblack (p : ℤ × ℤ) : P.val (blackVertex p) = Q.val (blackVertex p) :=
    congrFun h p
  apply Subtype.ext
  apply (physicalMatchingEquiv n Θ₁ Θ₂).injective
  apply Subtype.ext
  change P.val = Q.val
  funext v
  rcases v with ⟨p, b⟩
  cases b
  · change P.val (whiteVertex p) = Q.val (whiteVertex p)
    let u := lozengeNeighbor (whiteVertex p) (P.val (whiteVertex p))
    have hu : u = blackVertex u.1 := rfl
    have hPQ : P.val u = Q.val u := by
      simpa only [← hu] using hblack u.1
    have hP : P.val u = P.val (whiteVertex p) := P.property.2 (whiteVertex p)
    have hv : lozengeNeighbor u (Q.val u) = whiteVertex p := by
      rw [← hPQ, hP]
      exact lozengeNeighbor_involutive _ _
    have hQ := Q.property.2 u
    rw [hv] at hQ
    exact hP.symm.trans (hPQ.trans hQ.symm)
  · exact hblack p

/-- At a positive-mass reference tiling the conditional law of any measurable
surface observation is its law under the corresponding complete history
measure (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointLaw_condDistrib_at_base_largeBeta {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
      interfaceImageMeasure U β hn {M} ≠ 0 →
      ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
        (read : ((ℤ × ℤ) → InterfaceJointLimitSurface) → Y), Measurable read →
        condDistrib (fun p : InterfaceJointLimitConfiguration => read p.1) Prod.snd
            (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
            (interfaceJointBaseField M) =
          (interfaceCompleteHistoryMeasure U β hn M).map
            (fun X => read (interfaceJointEncode U β M X).1) := by
  obtain ⟨β₁, hcoe⟩ := interfaceJointLaw_coe_of_large_beta U
  obtain ⟨β₂, hbase⟩ := interfaceJointLaw_baseMarginal_largeBeta U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ θ₁ θ₂ Θ n hn M hM Y mY bY neY read hread
  classical
  let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
  let μ := interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
  let J := interfaceJointBaseField (n := n) (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2)
  have hJinj := interfaceJointBaseField_injective n (Θ n).1 (Θ n).2
  have hJ : Measurable J := measurable_from_top
  have hR : Measurable (fun p : InterfaceJointLimitConfiguration => read p.1) :=
    hread.comp measurable_fst
  have hmass : P.map Prod.snd {J M} = μ {M} := by
    rw [show P.map Prod.snd = μ.map J from hbase β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ n hn,
      Measure.map_apply hJ (measurableSet_singleton _)]
    congr 1
    ext N
    exact hJinj.eq_iff
  have hne : P.map Prod.snd {J M} ≠ 0 := hmass ▸ hM
  let : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
  have htop : μ {M} ≠ ∞ := hmass ▸ measure_ne_top (P.map Prod.snd) {J M}
  refine Measure.ext fun E hE => ?_
  rw [condDistrib_apply_of_ne_zero measurable_snd hR (J M) hne E, hmass]
  let S : Set InterfaceJointLimitConfiguration := {p | p.2 = J M ∧ read p.1 ∈ E}
  have hS : MeasurableSet S :=
    (measurable_snd (measurableSet_singleton _)).inter (hR hE)
  rw [Measure.map_apply (measurable_snd.prodMk hR) ((measurableSet_singleton _).prod hE)]
  change (μ {M})⁻¹ * P S = _
  have hPS : P S = μ {M} *
      ((interfaceCompleteHistoryMeasure U β hn M).map
        (fun X => read (interfaceJointEncode U β M X).1)) E := by
    rw [show P = interfaceJointMeasure U β hn from
      hcoe β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn,
      interfaceJointMeasure, Measure.sum_apply _ hS, tsum_eq_single M]
    · let obs (X : InterfaceHistoryOf M) := read (interfaceJointEncode U β M X).1
      have hobs : Measurable obs := hR.comp (measurable_interfaceJointEncode U β M)
      have hpre : interfaceJointEncode U β M ⁻¹' S = obs ⁻¹' E := by
        ext X
        change (J M = J M ∧ obs X ∈ E) ↔ obs X ∈ E
        simp
      change _ = μ {M} * ((interfaceCompleteHistoryMeasure U β hn M).map obs) E
      rw [Measure.smul_apply, Measure.map_apply (measurable_interfaceJointEncode U β M) hS,
        Measure.map_apply hobs hE, hpre]
      rfl
    · intro N hN
      rw [Measure.smul_apply, Measure.map_apply (measurable_interfaceJointEncode U β N) hS]
      have hempty : interfaceJointEncode U β N ⁻¹' S = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun X hX =>
          hN (hJinj (show J N = J M from hX.1))
      simp [hempty]
  rw [hPS, ← mul_assoc, ENNReal.inv_mul_cancel hM htop, one_mul]

end TiltedIsing.Impl.Transfer
