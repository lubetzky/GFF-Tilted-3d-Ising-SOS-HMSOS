-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryDecomposition
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw

/-! # The SOS diagonal component law on physical height atoms, and §6.4 [`sec:sos-physical-limit`].
The change of index preserves the complete two-stage weight and every
decoration defined on the actual marked history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Each physical height atom in a matching fiber is the image of a
complete periodic history, via the canonical defect decomposition of
its two actual sorting stages. -/
theorem sosPhysicalMatchingFiberOfHistory_surjective
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    Function.Surjective (sosPhysicalMatchingFiberOfHistory M) := by
  intro S
  let φ := sosPhysicalImageReference M
  let F := occupiedCubeConfiguration S.1.1
  let H := tetris 1 F
  obtain ⟨K,hK⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1.1 S.1.2
  have hm := sosPhysicalImageReference_monotone M
  have hf : AntitoneIn 2 F := by
    intro c
    change decide (c.2.2 + 1 < S.1.1 (c.1,c.2.1)) ≤ decide (c.2.2 < S.1.1 (c.1,c.2.1))
    by_cases hc : c.2.2 + 1 < S.1.1 (c.1,c.2.1)
    · simp [hc, show c.2.2 < S.1.1 (c.1,c.2.1) by omega]
    · simp [hc]
  have hx := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K F hK
  have hfix := tetris_eq_self_of_antitone 2 F (hx 2) hf
  have hs := successive_images_periodic_without_energy n Θ₁ Θ₂ K F hK
  rw [hfix] at hs
  have hp : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K := hs.2.1.1
  have hH : IsHMSOSSurface H := hs.2.2.2.2.1
  have hH₁ : AntitoneIn 1 H := tetris_antitone_in 1 F (hx 1)
  have hH₂ : AntitoneIn 2 H := tetris_preserves_monotone 1 2 (by decide) F (hx 1) hf
  have hφ : tetris 0 H = φ.1 := by
    have h := (SosSorting.physicalSosSorting_configurations n Θ₁ Θ₂ S.1.1 S.1.2).2
    change occupiedCubeConfiguration (physicalSosFinalHeight S.1.1) = tetris 0 H at h
    rw [S.2] at h
    exact h.symm.trans (diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂ M.1 M.2).symm
  obtain ⟨O,ho,hoN,hoP⟩ := sosPeriodicStage_exists_defectFamily 0 φ.2 ⟨K,hp⟩ hm.2.2 hH₂
    (tetris_eq_self_of_antitone 0 φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ φ.2.choose_spec 0) hm.1) hφ
  obtain ⟨I,hi,hiN,hiP⟩ := sosPeriodicStage_exists_defectFamily 1 ⟨K,hp⟩ ⟨K,hK⟩ hH₂ hf
    (tetris_eq_self_of_antitone 1 H (hs.2.1.2 1) hH₁) rfl
  let history : twoStepHistory n Θ₁ Θ₂ φ hm :=
    ⟨O,hoN,ho,H,⟨K,hp⟩,hH,hoP,hφ,I,hiN,hi,F,⟨K,hK⟩,hf,hiP,rfl⟩
  refine ⟨history, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply physicalSosHeight_eq_of_graph_eq
  exact (sosPhysicalMatchingFiberOfHistory_spins M history).1

/-- The complete matching fiber, including all wrapping histories, is
equivalent to its unordered two-step history carrier. -/
def sosPhysicalMatchingFiberHistoryEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) ≃ PhysicalSosMatchingFiber n Θ₁ Θ₂ M :=
  Equiv.ofBijective (sosPhysicalMatchingFiberOfHistory M)
    ⟨sosPhysicalMatchingFiberOfHistory_injective M, sosPhysicalMatchingFiberOfHistory_surjective M⟩

/-- Reindex complete enriched diagonal histories as physical height orbits. -/
def sosPhysicalDiagonalHistoryEquiv (n Θ₁ Θ₂ : ℕ+) :
    SosPhysicalDiagonalHistory n Θ₁ Θ₂ ≃ PhysicalSosDiagonalOrbit n Θ₁ Θ₂ :=
  (Equiv.sigmaCongrRight sosPhysicalMatchingFiberHistoryEquiv).trans
    ((physicalSosMatchingFiberEquiv n Θ₁ Θ₂).symm.trans (physicalSosDiagonalStripEquiv n Θ₁ Θ₂))

/-- The diagonal orbit has exactly the original two-stage Gibbs weight. -/
theorem sosPhysicalDiagonalHistoryEquiv_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) :
    physicalSosDiagonalWeight β (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂ a) =
      Real.exp (-β * a.2.excess) := by
  change physicalSosHeightWeight β (sosPhysicalMatchingFiberOfHistory a.1 a.2).1 = _
  exact sosPhysicalMatchingFiberOfHistory_weight a.1 β a.2

/-- The diagonal joint Gibbs law with an arbitrary observable of the
complete history, written directly as the Boltzmann sum of those histories. -/
theorem sosPhysicalDiagonalMeasure_eq_historySum
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (decorate : SosPhysicalDiagonalHistory n Θ₁ Θ₂ → Decoration) :
    sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂).symm) =
      (ENNReal.ofReal (∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂,
        Real.exp (-β * a.2.excess)))⁻¹ •
      Measure.sum (fun a : SosPhysicalDiagonalHistory n Θ₁ Θ₂ =>
        ENNReal.ofReal (Real.exp (-β * a.2.excess)) • Measure.dirac
          (sosPhysicalDiagonalObservation
            (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂).symm)
            (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂ a))) := by
  let e := sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂
  have h := (physicalSosDiagonalStripEquiv n Θ₁ Θ₂).tsum_eq (physicalSosDiagonalWeight β)
  rw [← e.tsum_eq (physicalSosDiagonalWeight β)] at h
  have hw (u : PhysicalSosDiagonalStrip n Θ₁ Θ₂) :
      physicalSosDiagonalWeight β ((physicalSosDiagonalStripEquiv n Θ₁ Θ₂) u) =
        physicalSosHeightWeight β u.1 := rfl
  simp_rw [hw] at h
  have hz : physicalSosDiagonalPartition β n Θ₁ Θ₂ =
      ∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂, Real.exp (-β * a.2.excess) := by
    change (∑' a : PhysicalSosDiagonalStrip n Θ₁ Θ₂, physicalSosHeightWeight β a.1) = _
    calc
      _ = ∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂,
          physicalSosDiagonalWeight β (e a) := h
      _ = _ := tsum_congr (sosPhysicalDiagonalHistoryEquiv_weight β)
  unfold sosPhysicalDiagonalMeasure
  rw [hz, ← Measure.sum_comp_equiv e]
  congr 1
  apply congrArg Measure.sum
  funext a
  simp only [Function.comp_apply]
  have hw' : physicalSosDiagonalWeight β (e a) = Real.exp (-β * a.2.excess) :=
    sosPhysicalDiagonalHistoryEquiv_weight β a
  rw [hw']

/-- The periodic enlarged-component event is the same event in the
decorated physical diagonal Gibbs law. -/
theorem sosPhysicalComponentTailProbability_eq_diagonalMeasure
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hβ : 0 < β)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    sosPhysicalComponentTailProbability B x s =
      (sosPhysicalDiagonalMeasure β
        ((fun a : SosPhysicalDiagonalHistory n Θ₁ Θ₂ =>
          decide (sosPhysicalComponentTailEvent B a.2 x s)) ∘
          (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂).symm)).real
        {u : PhysicalPalmDiagonalData Bool | u.2 = true} := by
  let e := sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂
  let d (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) :=
    decide (sosPhysicalComponentTailEvent B a.2 x s)
  let E : Set (PhysicalPalmDiagonalData Bool) := {u | u.2 = true}
  have hE : MeasurableSet E := measurable_snd (measurableSet_singleton true)
  let w (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) := Real.exp (-β * a.2.excess)
  let v (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) := if d a then w a else 0
  have hw : Summable w := by
    apply ((physicalSosDiagonalWeight_sum β hβ n Θ₁ Θ₂).1.comp_injective e.injective).congr
    exact sosPhysicalDiagonalHistoryEquiv_weight β
  have hn (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) : 0 ≤ v a := by
    unfold v
    split_ifs <;> simp [w, Real.exp_nonneg]
  have hv := hw.of_nonneg_of_le hn
    (fun a => by unfold v; split_ifs <;> simp [w, Real.exp_nonneg])
  have hm (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) :
      ENNReal.ofReal (w a) *
        Measure.dirac (sosPhysicalDiagonalObservation (d ∘ e.symm) (e a)) E =
          ENNReal.ofReal (v a) := by
    rw [Measure.dirac_apply' _ hE]
    have hmem : sosPhysicalDiagonalObservation (d ∘ e.symm) (e a) ∈ E ↔ d a = true := by
      change d (e.symm (e a)) = true ↔ d a = true
      rw [e.symm_apply_apply]
    by_cases hd : d a = true
    · rw [Set.indicator_of_mem (hmem.mpr hd)]
      simp [v, hd]
    · rw [Set.indicator_of_notMem (fun h => hd (hmem.mp h))]
      simp [v, hd]
  change sosPhysicalComponentTailProbability B x s = (sosPhysicalDiagonalMeasure β (d ∘ e.symm)).real E
  rw [Measure.real, sosPhysicalDiagonalMeasure_eq_historySum, Measure.smul_apply,
    Measure.sum_apply _ hE]
  change _ = ((ENNReal.ofReal (∑' a, w a))⁻¹ * ∑' a,
    ENNReal.ofReal (w a) * Measure.dirac (sosPhysicalDiagonalObservation (d ∘ e.symm) (e a)) E).toReal
  simp_rw [hm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hv, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (tsum_nonneg (fun a => Real.exp_nonneg _)),
    ENNReal.toReal_ofReal (tsum_nonneg hn)]
  unfold sosPhysicalComponentTailProbability
  simp only [v, d, decide_eq_true_eq, w]
  ring

end
end TiltedIsing.Impl.Transfer
end
