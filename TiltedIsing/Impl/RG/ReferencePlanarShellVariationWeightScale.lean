-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlanarHistoryIdentity
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # Recovering weighted variation from the tested block comparison -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Bounds on the tested torus–planar differences of the actual incoming
blocks sum to a bound in weighted variation for the fixed-cutoff shell
increment. The planar increment is gauged and pinned on the same output
chart as the torus increment. -/
theorem referencePlanar_p115_shellIncrement_weightedVariation_le_of_blockBounds_at_weightScale
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (κ σw : ℝ) (hσw : 0 < σw)
    (budget : referenceUV_incomingFamilies (r := r) (q := q) → ℝ≥0∞) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let L := w * R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < σw*L) := ⟨mul_pos hσw hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    let torus := referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h N j
    let plane := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j -
      referencePlanar_widthCoefficient (r := r) w χ α h N j
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let weight (x : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (σw*L) κ (fun i => σw • x i)
    let block (l : ℤ) (a : ℕ) (S : A) :=
      referenceUV_torusShellBlockContraction L hL M l a N v S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α
    let mul := ContinuousLinearMap.mul ℝ ℂ
    (∀ S : A, ∀ F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ, Measurable F →
      (∀ x, ‖F x‖ₑ ≤ weight x) →
      ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[mul; wrap (wrap (block (h-1) 1 S - block h 0 S))]) -
        referencePlanar_p115_blockHistoryPair w h N S.val
          (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
          (referencePlanar_incomingFamily_nonempty S) χ u α j L F‖ₑ ≤ budget S) →
    (∫⁻ x, weight x ∂(torus - wrap plane).variation) ≤ ∑ S ∈ A.attach, budget S := by
  classical
  intro A L hL v torus plane wrap weight block mul hbudget
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < σw*L) := ⟨mul_pos hσw hL⟩
  have : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous v := (hpot R hR hR₁).continuous
  have hfin (l : ℤ) (a : ℕ) (hla : l + (a : ℤ) ≤ M) :
      IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α l a j).variation := by
    have hlim := referencePlanar_widthCoefficient_tendsto (r := r) w hw M l a hla χ α j
    obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
    let Rk := referencePlanar_side k / w
    have hRk := div_pos (referencePlanar_side_pos k) hw
    let Lk := w * Rk
    have hLk : 0 < Lk := mul_pos hw hRk
    let Tk := referenceUV_torusCoefficient (r := r) Lk hLk
      (referencePlanar_widthTorusPotential Rk w hRk hw) χ α M l a j
    let P := referencePlanar_widthCoefficient (r := r) w χ α l a j
    have : IsFiniteMeasure (P - Tk).variation := ⟨hk⟩
    have : IsFiniteMeasure Tk.variation :=
      referenceUV_torusCoefficient_finiteVariation _ _ _ _ _ _ _ _ _
    change IsFiniteMeasure P.variation
    rw [← sub_add_cancel P Tk]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have : IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j).variation :=
    hfin _ _ (by omega)
  have : IsFiniteMeasure (referencePlanar_widthCoefficient (r := r) w χ α h N j).variation := hfin _ _ hh
  have : IsFiniteMeasure plane.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (wrap plane).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j plane)
  have : IsFiniteMeasure (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j).variation :=
    referenceUV_torusCoefficient_finiteVariation _ _ _ _ _ _ _ _ _
  have : IsFiniteMeasure (referenceUV_torusCoefficient (r := r) L hL v χ α M h N j).variation :=
    referenceUV_torusCoefficient_finiteVariation _ _ _ _ _ _ _ _ _
  have : IsFiniteMeasure torus.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (torus - wrap plane).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  refine referencePlanar_scaledTorusVariation_le_of_complexTests L σw κ _ _ ?_
  intro F hF hFw
  obtain ⟨K, hK, hW⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin u.card ⊕ Fin q) (σw*L) κ
  have hFb (x) : ‖F x‖ ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [ofReal_norm]
    exact (hFw x).trans (hW _)
  have hIt : torus.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall hFb)
  have hIp : (wrap plane).Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall hFb)
  have hwrap : wrap torus = torus := by
    change wrap (_ - _) = _
    rw [map_sub, ← referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M (h-1) (1+N) j j,
      ← referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h N j j]
  have ht := referencePlanar_torusShellIncrement_wrappedPair_eq_sum (r := r)
    L hL M h N hh v hv χ u α j L F hF K hFb
  have hp := referencePlanar_p115_shellIncrement_wrappedPair_eq_histories (r := r)
    w hw M h N hh χ u α j L F hF K hK hFb
  change ‖∫ᵛ x, F x ∂[mul; torus - wrap plane]‖ₑ ≤ _
  rw [VectorMeasure.integral_sub_vectorMeasure hIt hIp, ← hwrap, ht, hp, ← Finset.sum_sub_distrib]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => hbudget S F hF hFw)

end TiltedIsing.Impl.RG
