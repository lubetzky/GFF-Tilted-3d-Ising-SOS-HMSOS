-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBareWinding
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopBareWinding
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderShellCancellation
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopInternalTail
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootMovingLimit
import Mathlib.Tactic

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem referenceUV_circleCellLift_eq_of_small (L : ℝ) [Fact (0 < L)]
    (x : ℝ) (hx : |x| < L/2) :
    referenceUV_circleCellLift L (x : AddCircle L) = x := by
  have hm : x ∈ Ioc (-L/2) (-L/2+L) :=
    ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) hm)

private theorem wrap_eq_self_on_small {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (j : Fin f ⊕ Fin q) (x : (Fin f ⊕ Fin q) → ℝ × ℝ)
    (hj : x j = 0) (hx : ∀ i, ‖x i‖ < L/2) :
    referenceUV_wrapReanchor L j x = x ∧ x ∈ referenceUV_positiveWrap L j := by
  have hw : referenceUV_wrapReanchor L j x = x := by
    funext i
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i-x j)) = x i
    rw [hj, sub_zero]
    apply Prod.ext
    · have h₁ : |(x i).1| ≤ ‖x i‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (x i)
      exact referenceUV_circleCellLift_eq_of_small L _ (h₁.trans_lt (hx i))
    · have h₂ : |(x i).2| ≤ ‖x i‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (x i)
      exact referenceUV_circleCellLift_eq_of_small L _ (h₂.trans_lt (hx i))
  refine ⟨hw, ?_⟩
  have hi : referenceUV_wrapImages L j x = 0 := by
    funext i
    change referenceUV_liftImageIndex L (x i-x j) (referenceUV_wrapReanchor L j x i) = 0
    rw [hw, hj, sub_zero]
    simp [referenceUV_liftImageIndex]
  change referenceUV_liftSign (referenceUV_wrapImages L j x) = 1
  simp [hi, referenceUV_liftSign, referenceDensityTorusImageSign]

/-- Removing the wrap of a pinned plane coefficient pays one spatial
reserve on its noncentral part. The signed wrap is used throughout. -/
theorem nativeUV_torusWeight_wrap_sub_plane_le {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (j : Fin f ⊕ Fin q) (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hpin : ∀ᵐ x ∂ν.variation, x j = 0) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_wrappedCoefficientReanchor L j ν - ν).variation) ≤
      ENNReal.ofReal (2 * Real.exp (-2*η*√(L/2))) *
        ∫⁻ x, referencePlanar_steinerWeight (κ+η) x ∂ν.variation := by
  classical
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  let S : Set X := {x | x j = 0 ∧ ∀ i, ‖x i‖ < L/2}
  let W := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  let τ := ν.restrict Sᶜ
  let e := ENNReal.ofReal (Real.exp (-2*η*√(L/2)))
  have hS : MeasurableSet S := by
    have hzero : MeasurableSet {x : X | x j = 0} :=
      (measurable_pi_apply j) (measurableSet_singleton 0)
    have hsmall : MeasurableSet (⋂ i : Fin f ⊕ Fin q, {x : X | ‖x i‖ < L/2}) :=
      MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i).norm measurable_const
    have he : S = {x : X | x j = 0} ∩ (⋂ i : Fin f ⊕ Fin q, {x : X | ‖x i‖ < L/2}) := by
      ext x
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact hzero.inter hsmall
  have hwrap : wrap (ν.restrict S) = ν.restrict S := by
    let H := referenceUV_positiveWrap L j
    have hH : MeasurableSet H := referenceUV_positiveWrap_measurable L j
    have hsub : S ⊆ H := fun x hx => (wrap_eq_self_on_small L j x hx.1 hx.2).2
    change ((ν.restrict S).restrict H - (ν.restrict S).restrict Hᶜ).map
      (referenceUV_wrapReanchor L j) = _
    rw [VectorMeasure.restrict_restrict _ hH hS, VectorMeasure.restrict_restrict _ hH.compl hS,
      inter_eq_right.mpr hsub, show Hᶜ ∩ S = ∅ from
        eq_empty_iff_forall_notMem.mpr (fun x hx => hx.1 (hsub hx.2)),
      VectorMeasure.restrict_empty, sub_zero]
    ext A hA
    rw [VectorMeasure.map_apply _ (referenceUV_wrapReanchor_measurable L j) hA,
      VectorMeasure.restrict_apply _ hS ((referenceUV_wrapReanchor_measurable L j) hA),
      VectorMeasure.restrict_apply _ hS hA]
    congr 1
    ext x
    by_cases hx : x ∈ S
    · simp only [mem_inter_iff, mem_preimage, (wrap_eq_self_on_small L j x hx.1 hx.2).1, hx]
    · simp [hx]
  have hsub : wrap ν - ν = wrap τ - τ := by
    nth_rw 1 2 [← ν.restrict_add_restrict_compl hS]
    rw [map_add, hwrap]
    abel
  have hτ : (∫⁻ x, W x ∂τ.variation) ≤
      e * ∫⁻ x, referencePlanar_steinerWeight (κ+η) x ∂ν.variation := by
    rw [VectorMeasure.variation_restrict hS.compl, ← lintegral_const_mul' e _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ x in Sᶜ, e * referencePlanar_steinerWeight (κ+η) x ∂ν.variation := by
        apply lintegral_mono_ae
        filter_upwards [ae_mono Measure.restrict_le_self hpin, ae_restrict_mem hS.compl]
          with x hroot hFar
        have hLong : ∃ i, L/2 ≤ ‖x i‖ := by
          by_contra! hshort
          exact hFar ⟨hroot, hshort⟩
        obtain ⟨i, hi⟩ := hLong
        have hi' : L/2 ≤ dist (x i) (x j) := by rw [hroot, dist_zero_right]; exact hi
        refine (referencePlanar_torusSteinerWeight_le_planar L κ hκ x).trans ?_
        simpa only [referencePlanar_steinerWeight, Function.comp_id] using
          retainedWeight_le_full_of_long x id i j (L/2) κ η hi' hκ hη
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hsub]
  calc
    _ ≤ ∫⁻ x, W x ∂((wrap τ).variation + τ.variation) :=
      lintegral_mono' VectorMeasure.variation_sub_le le_rfl
    _ ≤ _ := by
      rw [lintegral_add_measure, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine (add_le_add (referenceUV_wrappedCoefficientReanchor_weighted_le L κ j τ) le_rfl).trans ?_
      rw [← two_mul, mul_assoc, ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl hτ

private theorem ae_variation_finsetSum {X ι : Type*} [MeasurableSpace X]
    (S : Finset ι) (U : ι → VectorMeasure X ℂ) {p : X → Prop}
    (hU : ∀ u ∈ S, ∀ᵐ x ∂(U u).variation, p x) :
    ∀ᵐ x ∂(∑ u ∈ S, U u).variation, p x := by
  refine ae_mono (VectorMeasure.variation_finsetSum_le S U) ?_
  have h : ∀ᵐ x ∂∑ i ∈ S, (U i).variation, p x :=
    (ae_finsetSum_measure_iff (p := p)).mpr hU
  exact h

private theorem nativeUVC3TopPlaneCoefficient_ae_pin {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w : ℝ) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j).variation, x j = 0 := by
  classical
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  have hScale (U : VectorMeasure X ℂ) (c : ℂ) (k : Fin f ⊕ Fin q)
      (hU : ∀ᵐ x ∂U.variation, x k = 0) :
      ∀ᵐ x ∂(c • U).variation, x k = 0 := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure hU _
  have hPin (k : Fin f ⊕ Fin q) : MeasurableSet {x : X | x k = 0} :=
    (measurable_pi_apply k) (measurableSet_singleton 0)
  unfold nativeUVC3TopPlaneCoefficient referenceUV_symmetrizeCoefficient
  apply hScale
  apply ae_variation_finsetSum
  intro p _
  apply ae_variation_finsetSum
  intro u _
  let e := p.sumCongr u
  apply hScale
  refine ae_mono VectorMeasure.variation_map_le ?_
  have he : Measurable (fun x : X => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  apply (ae_map_iff he.aemeasurable (hPin j)).2
  change ∀ᵐ x ∂(nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M (χ ∘ u.symm)
    (α ∘ p.symm) (e j)).variation, x (e j) = 0
  unfold nativeUVC3TopPlaneOrderedCoefficient
  apply hScale
  apply ae_variation_finsetSum
  intro s _
  refine ae_mono VectorMeasure.variation_map_le ?_
  have hkeep : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ referenceUV_bareOutputSite s) :=
    Measurable.of_eval fun i => measurable_pi_apply (referenceUV_bareOutputSite s i)
  apply (ae_map_iff ((referenceUV_reanchor_measurable (e j)).comp hkeep).aemeasurable (hPin (e j))).2
  exact ae_of_all _ (fun x => sub_self _)

/-- At order one the signed native finite-size defect against the
unwrapped fixed plane coefficient costs only its exterior spatial tail. -/
theorem nativeUVC3Top_firstOrder_weighted_sub_plane_le {f : ℕ}
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    let ν := nativeUVC3TopPlaneCoefficient (r := 1) t w h M Fin.elim0 α j
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j-ν).variation) ≤
      ENNReal.ofReal (2 * Real.exp (-2*η*√(L/2))) *
        ∫⁻ x, referencePlanar_steinerWeight (κ+η) x ∂ν.variation := by
  intro L hL ν
  let : Fact (0 < L) := ⟨hL⟩
  have hMatch := nativeUVC3Top_sourceFree_firstOrder_eq_wrapped w R hw hR hR₁ t h M hh α j
  change nativeUVC3TopCoefficient L w hL hw t h M 1 Fin.elim0 α j =
    referenceUV_wrappedCoefficientReanchor L j ν at hMatch
  rw [hMatch]
  exact nativeUV_torusWeight_wrap_sub_plane_le L κ η hκ hη j ν
    (nativeUVC3TopPlaneCoefficient_ae_pin t w h M Fin.elim0 α j)

private theorem planeFirstOrder_eq_of_cutoffs {f : ℕ} (w : ℝ) (hw : 0 < w)
    (t : NativeUVC3TopDilation) (M : ℕ) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    nativeUVC3TopPlaneCoefficient (r := 1) t w 0 M Fin.elim0 α j =
      nativeUVC3TopPlaneCoefficient (r := 1) t w 0 0 Fin.elim0 α j := by
  by_cases h₂ : f = 2
  · subst f
    let R : ℝ := 1
    have hR : 0 < R := zero_lt_one
    let L := w*R
    have hL : 0 < L := mul_pos hw hR
    let : Fact (0 < L) := ⟨hL⟩
    let : Fact (0 < R) := ⟨hR⟩
    obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
    have hv : Continuous (nativeUVTorusPotential L w hL hw) :=
      (nativePotential_eq_widthTorus w R hw hR) ▸ (hpot R hR le_rfl).continuous
    rw [(nativeFirstOrderQuadratic_eq_zero L w hL hw hv t 0 M (Nat.zero_le _) α j).2,
      (nativeFirstOrderQuadratic_eq_zero L w hL hw hv t 0 0 le_rfl α j).2]
  by_cases h₄ : f = 4
  · subst f
    rw [nativePlane_bareQuartic_eq_reference, nativePlane_bareQuartic_eq_reference]
    exact referencePlanar_p115_planarBareQuartic_eq_of_cutoffs w M 0 0 0 α j
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty ↥(referenceUV_bareSelections 1 0 f) := ⟨fun s => by
    have hs := referenceUV_bareSelectedCoefficient_count 1 (fun _ => 0) Fin.elim0 s j
    omega⟩
  simp [nativeUVC3TopPlaneCoefficient, referenceUV_symmetrizeCoefficient, nativeUVC3TopPlaneOrderedCoefficient]

/-- The order-one estimate applies to the prescribed cutoff and volume
limits of the positive-order family, with the unwrapped plane norm. -/
theorem nativeUVC3Top_firstOrderLimit_weighted_sub_plane_le {f : ℕ}
    (w : ℝ) (hw : 0 < w) (t : NativeUVC3TopDilation)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (U : {R : ℝ // 1 ≤ R} → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ R : {R : ℝ // 1 ≤ R}, Tendsto (fun M : ℕ =>
      let hL := mul_pos hw (zero_lt_one.trans_le R.property)
      letI : Fact (0 < w*R.val) := ⟨hL⟩
      VectorMeasure.etvDist (U R)
        (nativeUVC3TopCoefficient (w*R.val) w hL hw t 0 M 1 Fin.elim0 α j)) atTop (𝓝 0))
    (hV : Tendsto (fun R => VectorMeasure.etvDist V (U R)) atTop (𝓝 0)) :
    ∀ (R : {R : ℝ // 1 ≤ R}) (κ η : ℝ), 0 ≤ κ → 0 ≤ η →
      let L := w*R.val
      letI : Fact (0 < L) := ⟨mul_pos hw (zero_lt_one.trans_le R.property)⟩
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U R-V).variation) ≤
        ENNReal.ofReal (2 * Real.exp (-2*η*√(L/2))) *
          ∫⁻ x, referencePlanar_steinerWeight (κ+η) x ∂V.variation := by
  let Side := {R : ℝ // 1 ≤ R}
  let C (R : Side) (M : ℕ) :=
    let hL := mul_pos hw (zero_lt_one.trans_le R.property)
    letI : Fact (0 < w*R.val) := ⟨hL⟩
    nativeUVC3TopCoefficient (w*R.val) w hL hw t 0 M 1 Fin.elim0 α j
  let Q := nativeUVC3TopPlaneCoefficient (r := 1) t w 0 0 Fin.elim0 α j
  have hConst (R : Side) (M : ℕ) : C R M = C R 0 := by
    have hp := zero_lt_one.trans_le R.property
    have hk := nativeUVC3Top_sourceFree_firstOrder_eq_wrapped w R hw hp R.property
      t 0 M (Nat.zero_le _) α j
    have hk' := nativeUVC3Top_sourceFree_firstOrder_eq_wrapped w R hw hp R.property
      t 0 0 le_rfl α j
    dsimp only [C]
    rw [hk, hk', planeFirstOrder_eq_of_cutoffs w hw t M α j]
  have hExact (R : Side) : U R = C R 0 := by
    have h := hU R
    change Tendsto (fun M => VectorMeasure.etvDist (U R) (C R M)) atTop (𝓝 0) at h
    simp_rw [hConst R] at h
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds h)
  have hVol : Tendsto (fun R : Side => VectorMeasure.etvDist Q (C R 0)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨L₀, hVol⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := 1) hw le_rfl
      t 0 0 le_rfl Fin.elim0 α j ε hε
    let lo : Side := ⟨max 1 (L₀/w), le_max_left _ _⟩
    filter_upwards [eventually_ge_atTop lo] with R hR
    have hsize : L₀ ≤ w*R.val := by
      rw [mul_comm]
      exact (div_le_iff₀ hw).mp ((le_max_right 1 (L₀/w)).trans hR)
    have hL := mul_pos hw (zero_lt_one.trans_le R.property)
    let : Fact (0 < w*R.val) := ⟨hL⟩
    exact (hVol _ hL hsize w ⟨le_rfl, le_rfl⟩).le
  have hVQ : V = Q := by
    have h := hV
    simp_rw [hExact] at h
    have hTri (R : Side) : VectorMeasure.etvDist V Q ≤
        VectorMeasure.etvDist V (C R 0) + VectorMeasure.etvDist Q (C R 0) := by
      rw [VectorMeasure.etvDist_comm Q (C R 0)]
      exact VectorMeasure.etvDist_triangle _ _ _
    have ht := h.add hVol
    rw [zero_add] at ht
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp
      (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hTri)) bot_le)
  intro R κ η hκ hη L
  rw [hExact R, hVQ]
  exact nativeUVC3Top_firstOrder_weighted_sub_plane_le w R hw (zero_lt_one.trans_le R.property)
    R.property t 0 0 le_rfl κ η hκ hη α j

end TiltedIsing.Impl.Reference
