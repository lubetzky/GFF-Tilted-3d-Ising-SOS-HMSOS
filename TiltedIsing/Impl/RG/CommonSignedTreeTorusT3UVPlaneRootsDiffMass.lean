-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumContractionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfIncidence
import Mathlib.Tactic

/-! # The roots of the ordered field summand: carry, self contractions and branching

For `e ≥ 2` external legs, order bound `K` and two restricted families of children `Ka`, `Kb`, the
order-summed weighted pinned mass of the sum over `OrderedFieldRoot` of the norms of the difference
of the tagged roots (`uvPlaneRootsDiffMass`) is at most the mass of the carry roots plus the series
`∑' R, ∑' k, ∑ d : UVPlaneDatum e R k, ((R+1)!)⁻¹ * uvPlaneRootDatumMass d` of the masses of the
colour data (`uvPlaneRootsDiffMass_le`). The self roots are the data with one child, the branching
roots with `r + 2` children are the data with `R + 1 = r + 2` children, and the root factor of
the branching roots is `((r+2)!)⁻¹`. A datum of arity other than `e`, or without a Wick history,
has zero mass.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ENNReal

/-- A tagged colour contraction vanishes at an arity different from the external count. -/
theorem uvPlaneTaggedColor_eq_zero_of_ne {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : ℕ → SourceRGRawKernel) (k n : ℕ)
    (hn : n ≠ d.external) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedColor g d U k n a x = 0 := by
  unfold physicalT3NativeUVPlanarTaggedColor
  refine Finset.sum_eq_zero fun z _ => ?_
  unfold sourceRGRawColorContraction sourceRGRawSector
  exact dite_eq_right hn

/-- A restricted tagged colour contraction vanishes when the datum has fewer pairs than selected
lines of its tree, since then it has no Wick history. -/
theorem uvPlaneTaggedColor_restrict_eq_zero_of_pairs_lt {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (V : Finset Pt) (Kf : ℕ → SourceRGRawKernel) (k : ℕ) (hlt : d.pairs < r)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    physicalT3NativeUVPlanarTaggedColor g d
      (fun z m α z' => if ∀ t, z' t ∈ V then Kf z m α z' else 0) k d.external a x = 0 := by
  have hE : IsEmpty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
    ⟨fun h => absurd (uvPlaneCorrectionHistory_arity_le_pairs d h) (not_le.mpr hlt)⟩
  unfold physicalT3NativeUVPlanarTaggedColor
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [uvPlaneDatum_contraction_restrict_eq_sum g d V (fun i => Kf (z i).val) a x]
  simp

/-- The order-summed weighted pinned mass of the difference of the tagged colour contractions of a
datum, at arity `e`. -/
@[expose] noncomputable def uvPlaneRootDatumMass {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e)
    (x₀ : Pt) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K+1), ∑' y : {y : Fin e → JetLeg × Pt // (y pin).2 = x₀},
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
      jetPositionWeight κ s (Prod.snd ∘ y.val)) *
      ‖physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k e
          (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
        physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k e
          (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ

/-- The order-summed weighted pinned mass of the difference of the carry roots. -/
@[expose] noncomputable def uvPlaneRootCarryMass (V : Finset Pt) (K : ℕ)
    (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e) (x₀ : Pt) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K+1), ∑' y : {y : Fin e → JetLeg × Pt // (y pin).2 = x₀},
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
      jetPositionWeight κ s (Prod.snd ∘ y.val)) *
      ‖(if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Kb k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
          else 0) -
        (if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Ka k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
          else 0)‖ₑ

/-- The order-summed weighted pinned mass of the sum over `OrderedFieldRoot` of the norms of the
difference of the tagged roots. -/
@[expose] noncomputable def uvPlaneRootsDiffMass {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel)
    (κ s : ℝ) {e : ℕ} (pin : Fin e) (x₀ : Pt) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K+1), ∑' y : {y : Fin e → JetLeg × Pt // (y pin).2 = x₀},
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
      jetPositionWeight κ s (Prod.snd ∘ y.val)) *
      ∑' u : OrderedFieldRoot,
        ‖physicalT3NativeUVPlanarTaggedRoot g
            (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k u e
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedRoot g
            (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k u e
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ

/-- Exchange of the order sum, the pinned sum and a sum over an index type. -/
theorem uvPlane_sum_tsum_mul_tsum_comm {ι Y : Type*} (s : Finset ℕ) (W : Y → ℝ≥0∞)
    (F : ι → ℕ → Y → ℝ≥0∞) :
    ∑ k ∈ s, ∑' y, W y * ∑' i, F i k y = ∑' i, ∑ k ∈ s, ∑' y, W y * F i k y := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact ENNReal.tsum_comm

theorem uvPlane_enorm_natCast_factorial_inv (n : ℕ) :
    ‖((n.factorial : ℂ))⁻¹‖ₑ = ((n.factorial : ℝ≥0∞))⁻¹ := by
  rw [← ofReal_norm, norm_inv, Complex.norm_natCast,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos n), ENNReal.ofReal_natCast]

/-- The three kinds of roots: the sum over `OrderedFieldRoot` of the norms of the differences of
the tagged roots at fixed order, arity and word. -/
theorem uvPlane_roots_tsum_eq {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (Ua Ub : ℕ → SourceRGRawKernel) (k n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ∑' u : OrderedFieldRoot, ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u n a x -
        physicalT3NativeUVPlanarTaggedRoot g Ua k u n a x‖ₑ =
      ‖Ub k n a x - Ua k n a x‖ₑ +
        (∑' z : JetKernelOneStepCanonicalSelfIndex,
          ‖physicalT3NativeUVPlanarTaggedColor g z.datum Ub k n a x -
            physicalT3NativeUVPlanarTaggedColor g z.datum Ua k n a x‖ₑ +
        ∑' b : Σ r : ℕ, JetKernelOneStepColorDatum (r+2),
          ((b.1+2).factorial : ℝ≥0∞)⁻¹ *
            ‖physicalT3NativeUVPlanarTaggedColor g b.2 Ub k n a x -
              physicalT3NativeUVPlanarTaggedColor g b.2 Ua k n a x‖ₑ) := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rw [Summable.tsum_sum (f := fun u : JetKernelOneStepCanonicalSelfIndex ⊕
      (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) => _) ENNReal.summable ENNReal.summable]
  congr 1
  · rw [tsum_fintype, Fintype.sum_unique]
    rfl
  · congr 1
    refine tsum_congr fun b => ?_
    obtain ⟨r, d⟩ := b
    change ‖((r+2).factorial : ℂ)⁻¹ * physicalT3NativeUVPlanarTaggedColor g d Ub k n a x -
      ((r+2).factorial : ℂ)⁻¹ * physicalT3NativeUVPlanarTaggedColor g d Ua k n a x‖ₑ = _
    rw [← mul_sub, enorm_mul, uvPlane_enorm_natCast_factorial_inv]

/-- The self and the branching data embed disjointly into the data of all arities. -/
theorem uvPlane_selfBranch_le_tsum
    (F : (Σ R : ℕ, JetKernelOneStepColorDatum (R+1)) → ℝ≥0∞) :
    ∑' z : JetKernelOneStepCanonicalSelfIndex, F ⟨0, z.datum⟩ +
      ∑' b : Σ r : ℕ, JetKernelOneStepColorDatum (r+2), F ⟨b.1+1, b.2⟩ ≤ ∑' a, F a := by
  let emb : JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) →
      Σ R : ℕ, JetKernelOneStepColorDatum (R+1) :=
    Sum.elim (fun z => ⟨0, z.datum⟩) (fun b => ⟨b.1+1, b.2⟩)
  have hinj : Function.Injective emb := by
    rintro (z | b) (z' | b') h
    · exact congrArg Sum.inl (canonicalSelf_datum_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    · exact absurd (congrArg Sigma.fst h) (by simp [emb])
    · exact absurd (congrArg Sigma.fst h) (by simp [emb])
    · have h1 : b.1 = b'.1 := Nat.add_right_cancel (congrArg Sigma.fst h)
      exact congrArg Sum.inr (Sigma.ext h1 (Sigma.mk.inj_iff.mp h).2)
  have h2 := ENNReal.tsum_comp_le_tsum_of_injective hinj F
  have h3 : ∑' i, F (emb i) = ∑' z, F (emb (Sum.inl z)) + ∑' b, F (emb (Sum.inr b)) :=
    Summable.tsum_sum (f := fun i => F (emb i)) ENNReal.summable ENNReal.summable
  exact h3.symm.le.trans h2

/-- The sum over data of all arities, supported on those of `e` external legs and at least as many
pairs as selected lines, is at most the sum over the series `UVPlaneDatum e R k`. -/
theorem uvPlane_tsum_data_le_series (e : ℕ)
    (F : (Σ R : ℕ, JetKernelOneStepColorDatum (R+1)) → ℝ≥0∞)
    (hF : ∀ a : (Σ R : ℕ, JetKernelOneStepColorDatum (R+1)),
      ¬ (a.2.external = e ∧ a.1 ≤ a.2.pairs) → F a = 0) :
    ∑' a, F a ≤ ∑' R, ∑' k, ∑ d : UVPlaneDatum e R k, F ⟨R, d.val⟩ := by
  classical
  let J := Σ R : ℕ, Σ k : ℕ, UVPlaneDatum e R k
  let fits (a : Σ R : ℕ, JetKernelOneStepColorDatum (R+1)) : Prop :=
    a.2.external = e ∧ a.1 ≤ a.2.pairs
  let forget (d : J) : Σ R : ℕ, JetKernelOneStepColorDatum (R+1) := ⟨d.1, d.2.2.val⟩
  let embed (a : {a // fits a}) : J :=
    ⟨a.val.1, a.val.2.pairs - a.val.1, ⟨a.val.2, a.property.1,
      (Nat.add_sub_of_le a.property.2).symm⟩⟩
  have hInject : Function.Injective embed := fun a b hab =>
    Subtype.ext (congrArg forget hab)
  calc
    ∑' a, F a = ∑' a : {a // fits a}, F a.val :=
      (tsum_subtype_eq_of_support_subset (fun a ha => by
        by_contra h
        exact ha (hF a h))).symm
    _ ≤ ∑' j : J, F (forget j) :=
      ENNReal.tsum_comp_le_tsum_of_injective hInject (fun j => F (forget j))
    _ = _ := by simp only [J, forget, ENNReal.tsum_sigma', tsum_fintype]

/-- The mass of the roots is the carry mass plus the self and the branching masses. -/
theorem uvPlaneRootsDiffMass_eq {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e)
    (x₀ : Pt) :
    uvPlaneRootsDiffMass g V K Ka Kb κ s pin x₀ =
      uvPlaneRootCarryMass V K Ka Kb κ s pin x₀ +
        (∑' z : JetKernelOneStepCanonicalSelfIndex,
            uvPlaneRootDatumMass g z.datum V K Ka Kb κ s pin x₀ +
          ∑' b : Σ r : ℕ, JetKernelOneStepColorDatum (r+2),
            ((b.1+2).factorial : ℝ≥0∞)⁻¹ * uvPlaneRootDatumMass g b.2 V K Ka Kb κ s pin x₀) := by
  unfold uvPlaneRootsDiffMass
  simp_rw [uvPlane_roots_tsum_eq, mul_add, ENNReal.tsum_add, Finset.sum_add_distrib]
  congr 1
  rw [uvPlane_sum_tsum_mul_tsum_comm (Finset.range (K+1)) (fun y : {y : Fin e → JetLeg × Pt //
      (y pin).2 = x₀} => ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
        jetPositionWeight κ s (Prod.snd ∘ y.val))),
    uvPlane_sum_tsum_mul_tsum_comm (Finset.range (K+1)) (fun y : {y : Fin e → JetLeg × Pt //
      (y pin).2 = x₀} => ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
        jetPositionWeight κ s (Prod.snd ∘ y.val)))]
  congr 1
  refine tsum_congr fun b => ?_
  unfold uvPlaneRootDatumMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  ring

/-- A datum of arity other than `e`, or with fewer pairs than selected lines, has zero mass. -/
theorem uvPlaneRootDatumMass_eq_zero {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {R : ℕ} (d : JetKernelOneStepColorDatum (R+1)) (V : Finset Pt) (K : ℕ)
    (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e) (x₀ : Pt)
    (h : ¬ (d.external = e ∧ R ≤ d.pairs)) :
    uvPlaneRootDatumMass g d V K Ka Kb κ s pin x₀ = 0 := by
  unfold uvPlaneRootDatumMass
  refine Finset.sum_eq_zero fun k _ => ?_
  refine ENNReal.tsum_eq_zero.mpr fun y => ?_
  by_cases he : d.external = e
  · subst he
    have hlt : d.pairs < R := by
      by_contra hc
      exact h ⟨rfl, not_lt.mp hc⟩
    rw [uvPlaneTaggedColor_restrict_eq_zero_of_pairs_lt g d V Kb k hlt,
      uvPlaneTaggedColor_restrict_eq_zero_of_pairs_lt g d V Ka k hlt]
    simp
  · rw [uvPlaneTaggedColor_eq_zero_of_ne g d _ k e (Ne.symm he),
      uvPlaneTaggedColor_eq_zero_of_ne g d _ k e (Ne.symm he)]
    simp

/-- **The roots of the ordered field summand.** The order-summed weighted pinned mass of the sum
over `OrderedFieldRoot` of the norms of the differences of the tagged roots is at most the mass of
the carry roots plus the series of the masses of the colour data of `e` external legs, weighted by
the root factors `((R+1)!)⁻¹`. -/
theorem uvPlaneRootsDiffMass_le {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e)
    (x₀ : Pt) :
    uvPlaneRootsDiffMass g V K Ka Kb κ s pin x₀ ≤
      uvPlaneRootCarryMass V K Ka Kb κ s pin x₀ +
        ∑' R, ∑' k, ∑ d : UVPlaneDatum e R k,
          ((R+1).factorial : ℝ≥0∞)⁻¹ * uvPlaneRootDatumMass g d.val V K Ka Kb κ s pin x₀ := by
  rw [uvPlaneRootsDiffMass_eq]
  refine add_le_add le_rfl ?_
  let F (a : Σ R : ℕ, JetKernelOneStepColorDatum (R+1)) : ℝ≥0∞ :=
    ((a.1+1).factorial : ℝ≥0∞)⁻¹ * uvPlaneRootDatumMass g a.2 V K Ka Kb κ s pin x₀
  have h1 := uvPlane_selfBranch_le_tsum F
  have h2 := uvPlane_tsum_data_le_series e F (fun a ha => by
    simp only [F, uvPlaneRootDatumMass_eq_zero g a.2 V K Ka Kb κ s pin x₀ ha, mul_zero])
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  simp only [F, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]

end TiltedIsing.Impl.RG.Packet3
