-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRawKineticBudget
public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore

/-! # Stability of the raw kinetic test on moving prepared rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem pairedJetWord_sub_with_directions {f : ℕ}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U V : VM f 0) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeSuccessorPairedJetWord c L T a β dirs (U - V) =
      nativeSuccessorPairedJetWord c L T a β dirs U - nativeSuccessorPairedJetWord c L T a β dirs V := by
  unfold nativeSuccessorPairedJetWord
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sub_smul]
  congr 1
  let F (y : Pos f 0) := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
    β (fun k => (dirs k).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
  have hF := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a ((basis _).coord u)
    β (fun k => (dirs k).map ![(1,0),(0,1)])
  obtain ⟨M,hM⟩ := hF.2
  have hInt (A : VM f 0) [IsFiniteMeasure A.variation] :
      (referenceUV_restoreCoefficient T A).Integrable F := by
    let : IsFiniteMeasure (referenceUV_restoreCoefficient T A).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T A)
    exact Integrable.of_bound
      (hF.1.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).aestronglyMeasurable
      M (Eventually.of_forall fun y => hM (y ∘ Sum.inl))
  simp only [nativeSuccessorPairedJetCoord, referenceUV_restoreCoefficient_sub]
  exact VectorMeasure.integral_sub_vectorMeasure (hInt U) (hInt V)

/-- At one fixed depth, weighted variation of the raw ordinary rows
controls the difference of the four-mode tests on the same auxiliary
geometry. The raw field units are kept throughout. -/
theorem nativePositionRawKinetic_sub_tendsto_of_weightedVariation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    {f : ℕ} (hf : 0 < f) (he : Even f) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (U V : {B : ℝ // 0 < B} → VM f 0)
    [∀ B, IsFiniteMeasure (U B).variation] [∀ B, IsFiniteMeasure (V B).variation] :
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let T (B : {B : ℝ // 0 < B}) := c/2*B.val
    let hT (B : {B : ℝ // 0 < B}) : Fact (0 < T B) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    let l : Filter {B : ℝ // 0 < B} := comap Subtype.val atTop
    let a : ℂ := ((Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ)
    let M (B : {B : ℝ // 0 < B}) :=
      letI : Fact (0 < R*T B) := ⟨mul_pos hR (hT B).out⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T B) κ (R • x) ∂(U B - V B).variation
    let read (B : {B : ℝ // 0 < B}) (A : VM f 0) :=
      letI := hT B
      nativeKineticTestTwo c B.val (nativeSuccessorPairedJetWord c B.val (T B) a β dirs A)
    Tendsto M l (𝓝 0) → Tendsto (fun B => read B (U B) - read B (V B)) l (𝓝 0) := by
  intro c R hR T hT l a M read hM
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  let Δ := (packet7C3Parameters D).sqrtDisc
  let C := ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
    ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2)
  have hC : C ≠ ⊤ := by
    dsimp only [C]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
        by norm_num⟩)) ENNReal.ofReal_ne_top
  have hLim : Tendsto (fun B => C * M B) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hM (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => zero_le) ?_
  have hSize : ∀ᶠ B in l, (2 * Real.pi / c) * 2^j ≤ B.val := tendsto_comap.eventually_ge_atTop _
  have hPeriod : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hFine : ∀ᶠ B in l, Real.pi / T B ≤ R/2/2 := by
    filter_upwards [hPeriod.eventually_ge_atTop (Real.pi / (R/2/2))] with B hB
    exact (div_le_iff₀ (hT B).out).2 (by
      have h := (div_le_iff₀ (half_pos (half_pos hR))).1 hB
      simpa only [mul_comm] using h)
  have hMfin : ∀ᶠ B in l, M B < ⊤ := hM.eventually (gt_mem_nhds (by simp))
  filter_upwards [hSize,hFine,hMfin] with B hB hFineB hFin
  letI := hT B
  letI : Fact (0 < R*T B) := ⟨mul_pos hR (hT B).out⟩
  letI : Fact (0 < (R/2)*T B) := ⟨mul_pos (half_pos hR) (hT B).out⟩
  have hc : 0 < c := by
    have h : 0 < c/2 := packet7InitialRadius_half_pos D
    linarith
  have hModes (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∃ hn : n ∈ irModes c B.val, irEquiv c B.val (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c B.val j := by
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      hc B.property j hB n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  let : IsFiniteMeasure (U B - V B).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have h := trim.kinetic_enorm_le_of_rawMass D B.property j R κ hR hR1 hκ
    hFineB hModes hf he β (U B - V B) hFin
  change ‖read B (U B - V B)‖ₑ ≤ _ at h
  have hsub : read B (U B - V B) = read B (U B) - read B (V B) := by
    dsimp only [read]
    rw [pairedJetWord_sub_with_directions, map_sub]
  rw [hsub] at h
  refine h.trans_eq ?_
  simp only [nativeJetMass, C, M, one_pow, one_mul, add_zero, mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
