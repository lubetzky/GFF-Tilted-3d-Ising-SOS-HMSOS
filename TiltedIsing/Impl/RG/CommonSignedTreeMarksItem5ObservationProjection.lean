-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionMassLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedProductionAssembly

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import Mathlib.Tactic

/-! # Production projections of the signed finite reads -/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5Observation

private theorem kernel_norm_mono (f g : Item5Observation → ℂ)
    (h : ∀ o, ‖f o‖ ≤ ‖g o‖) (i : Fin 3) (e : SourceWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖kernel f i e n a x‖ ≤ ‖kernel g i e n a x‖ := by
  fin_cases i
  · cases e with
    | nil => exact le_rfl
    | cons e es =>
      by_cases hn : n = 0
      · subst n
        exact h (.scalar (e, es))
      · simp [kernel, sourceRGRawSector, hn]
  · cases e with
    | nil => exact le_rfl
    | cons e es => exact h (.remainder (e, es) n a x)
  · cases e with
    | nil => exact le_rfl
    | cons e es =>
      cases es with
      | nil => exact item5_sourceLocal_norm_mono e _ _ (fun v w => h (.bilinear e v w)) n a x
      | cons f fs => exact le_rfl

private theorem kernel_tendsto (f : Item5Cutoff → Item5Observation → ℂ)
    (g : Item5Observation → ℂ)
    (h : ∀ o, (∀ k e v w v' w', o ≠ .unit k e v w v' w') →
      Tendsto (fun F => f F o) Item5Cutoff.exhaustion (𝓝 (g o)))
    (i : Fin 3) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Tendsto (fun F => kernel (f F) i e n a x) Item5Cutoff.exhaustion (𝓝 (kernel g i e n a x)) := by
  fin_cases i
  · cases e with
    | nil => exact tendsto_const_nhds
    | cons e es =>
      by_cases hn : n = 0
      · subst n
        exact h (.scalar (e, es)) (fun _ _ _ _ _ _ h => by cases h)
      · simpa [kernel, sourceRGRawSector, hn] using
          (tendsto_const_nhds : Tendsto (fun _ : Item5Cutoff => (0 : ℂ)) Item5Cutoff.exhaustion (𝓝 0))
  · cases e with
    | nil => exact tendsto_const_nhds
    | cons e es => exact h (.remainder (e, es) n a x) (fun _ _ _ _ _ _ h => by cases h)
  · cases e with
    | nil => exact tendsto_const_nhds
    | cons e es =>
      cases es with
      | cons f fs => exact tendsto_const_nhds
      | nil =>
        change Tendsto (fun F => sourceLocal e (fun v w => f F (.bilinear e v w)) n a x)
          Item5Cutoff.exhaustion (𝓝 (sourceLocal e (fun v w => g (.bilinear e v w)) n a x))
        by_cases hn : n = 2
        · subst n
          by_cases hs : (fun i => (a i).2) = (fun _ => JetMultiIndex.zero) ∧ x = (fun _ => anchor e)
          · rw [hs.2]
            simp only [sourceLocal_onSite e _ a (congrFun hs.1)]
            split_ifs
            · exact h (.bilinear e _ _) (fun _ _ _ _ _ _ h => by cases h)
            · exact (h (.bilinear e _ _) (fun _ _ _ _ _ _ h => by cases h)).neg
            · exact tendsto_const_nhds
          · simp only [item5_sourceLocal_eq_zero_of_unsupported e _ a x hs]
            exact tendsto_const_nhds
        · simpa [sourceLocal, liftBilinear, sourceRGRawSector, hn] using
            (tendsto_const_nhds : Tendsto (fun _ : Item5Cutoff => (0 : ℂ)) Item5Cutoff.exhaustion (𝓝 0))

private theorem jointSectorMass_le_of_entry_norm_le (K L : SourceWord → Raw)
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) (n m : ℕ)
    (h : ∀ e k a x, ‖K e k a x‖ ≤ ‖L e k a x‖) :
    jointSectorMass K κ b s n m ≤ jointSectorMass L κ b s n m := by
  unfold jointSectorMass
  refine iSup_mono fun u => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x =>
      ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h _ _ _ _) (by positivity))
        (Real.rpow_nonneg hs _))
      (pow_nonneg hs _))
    (Real.exp_nonneg _)

end Item5Observation

namespace Item5PrescribedExpansion

/-- Once the finite readouts converge on the common cutoff, their four
mass estimates give the actual production-observation inequalities. The
pointwise comparison uses the signed chronological identity before
taking absolute values. -/
theorem observationBounds_of_finiteMarkedBounds_and_limits {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (κ b C η : ℝ) (m j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) (hb : 0 ≤ b)
    (hfinite : X.FiniteMarkedBounds Y hValid κ b C η m j aIn a)
    (hlimit : ∀ o, (∀ k e v w v' w', o ≠ Item5Observation.unit k e v w v' w') ∨ o.atOrder m j →
      Tendsto (fun F : Item5Cutoff =>
        Item5Observation.finite Y.toPrimitive F.1 F.2 j o -
          Item5Observation.finite X.toPrimitive F.1 F.2 j o) Item5Cutoff.exhaustion
        (𝓝 (Item5Observation.production Y.toPrimitive j o - Item5Observation.production X.toPrimitive j o))) :
    X.ObservationBounds Y κ b C η m j aIn a := by
  open Item5Observation in
  let S (F : Item5Cutoff) (o : Item5Observation) :=
    finite Y.toPrimitive F.1 F.2 j o - finite X.toPrimitive F.1 F.2 j o
  open Item5Observation in
  let P (o : Item5Observation) := production Y.toPrimitive j o - production X.toPrimitive j o
  open Item5Observation in
  let M (F : Item5Cutoff) (o : Item5Observation) :=
    (expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o).mass
  open Item5Observation in
  have hnorm (F : Item5Cutoff) (o : Item5Observation) : ‖S F o‖ ≤ M F o := by
    unfold S M
    rw [← value_expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o]
    exact norm_sum_le _ _
  open Item5Observation in
  have hMF (F : Item5Cutoff) (i : Fin 3) (n : ℕ) :
      jointSectorMass (kernel (S F) i) κ b (infraredScale D.shell (j + 1)) n (m - 1) ≤
        jointSectorMass (finiteMassKernel X.toPrimitive Y.toPrimitive F.1 F.2 hValid j i)
          κ b (infraredScale D.shell (j + 1)) n (m - 1) := by
    apply jointSectorMass_le_of_entry_norm_le _ _ _ _ _ hb (div_pos D.shell.dStar.property (by positivity)).le
    apply kernel_norm_mono
    intro o
    rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hnorm F o))]
    exact hnorm F o
  open Item5Observation in
  have hP (i : Fin 3) (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun F => kernel (S F) i e n l x) Item5Cutoff.exhaustion (𝓝 (kernel P i e n l x)) :=
    kernel_tendsto S P (fun o ho => hlimit o (.inl ho)) i e n l x
  have hKR : Item5Observation.kernel P 1 =
      item5Difference (Y.sourcedRemainder j) (X.sourcedRemainder j) := by
    funext e n l x
    cases e with
    | nil => simp [Item5Observation.kernel, item5Difference, sourcedRemainder, Item5Expansion.positiveWords]
    | cons e es => rfl
  have hKB : Item5Observation.kernel P 2 =
      item5Difference (Y.positiveBeta j) (X.positiveBeta j) := by
    funext e n l x
    cases e with
    | nil => simp [Item5Observation.kernel, item5Difference, positiveBeta, Item5PrimitivePrefix.positiveBeta]
    | cons e es =>
      cases es with
      | cons f fs => simp [Item5Observation.kernel, item5Difference, positiveBeta_cons_cons]
      | nil => exact item5_sourceLocal_sub e _ _ n l x
  -- Sector zero is evaluated on a positive word in the joint norm.
  have hScalar :
      jointSectorMass (Item5Observation.kernel P 0) κ b (infraredScale D.shell (j + 1)) 0 (m - 1) =
        jointSectorMass (item5Difference (Y.connectedOutput j) (X.connectedOutput j))
          κ b (infraredScale D.shell (j + 1)) 0 (m - 1) := by
    unfold jointSectorMass
    congr 1
    funext u
    apply tsum_congr
    intro e
    apply tsum_congr
    intro l
    apply tsum_congr
    intro x
    cases he : List.ofFn e.val with
    | nil =>
      have h := congrArg List.length he
      simp at h
    | cons a es => rfl
  unfold ObservationBounds
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hScalar]
    exact item5_jointSectorMass_le_of_pointwise_limit _ _ _ _ _ _ _
      (fun F => (hMF F 0 0).trans (hfinite F.1 F.2).1) (hP 0)
  · rw [← hKR]
    exact item5_sum_jointSectorMass_le_of_pointwise_limit _ _ _ _ _ _
      (fun F => (ENNReal.tsum_le_tsum (hMF F 1)).trans (hfinite F.1 F.2).2.1) (hP 1)
  · rw [← hKB]
    exact item5_jointSectorMass_le_of_pointwise_limit _ _ _ _ _ _ _
      (fun F => (hMF F 2 2).trans (hfinite F.1 F.2).2.2.1) (hP 2)
  · intro hm k hk e v w v' w'
    let o := Item5Observation.unit k e v w v' w'
    letI : Item5Cutoff.exhaustion.NeBot := Item5Cutoff.exhaustion_neBot
    exact le_of_tendsto (hlimit o (.inr ⟨hm, hk⟩)).norm
      (Eventually.of_forall (fun F => (hnorm F o).trans ((hfinite F.1 F.2).2.2.2 hm k hk e v w v' w')))

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
