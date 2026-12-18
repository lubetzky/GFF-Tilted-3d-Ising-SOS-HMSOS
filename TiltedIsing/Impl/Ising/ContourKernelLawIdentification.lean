-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContoursAEsupport

import Mathlib.Tactic

/-! # Finite-cutoff spin/contour law identity

The spin and contour observables are functions of one sampled compatible gas family. This
module records their exact finite-cutoff coupling, the identity that is later passed to local
limits (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators

namespace TiltedIsing.Impl.Ising

attribute [local instance] Classical.propDecidable

private theorem matchingSectorMeasureRealSingleton_hasSum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    HasSum (fun a => μ.real {a}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun a => μ.toPMF.apply_ne_top a), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

/-- Total variation on countable discrete spaces satisfies the triangle inequality. -/
theorem matchingSectorJointLimitTV_triangle {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν ξ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] :
    jointLimitTV μ ξ ≤ jointLimitTV μ ν + jointLimitTV ν ξ := by
  have hμν : Summable (fun a => |μ.real {a} - ν.real {a}|) :=
    ((matchingSectorMeasureRealSingleton_hasSum μ).summable.sub
      (matchingSectorMeasureRealSingleton_hasSum ν).summable).abs
  have hνξ : Summable (fun a => |ν.real {a} - ξ.real {a}|) :=
    ((matchingSectorMeasureRealSingleton_hasSum ν).summable.sub
      (matchingSectorMeasureRealSingleton_hasSum ξ).summable).abs
  have hμξ : Summable (fun a => |μ.real {a} - ξ.real {a}|) :=
    ((matchingSectorMeasureRealSingleton_hasSum μ).summable.sub
      (matchingSectorMeasureRealSingleton_hasSum ξ).summable).abs
  unfold jointLimitTV
  calc
    (∑' a, |μ.real {a} - ξ.real {a}|) ≤
        ∑' a, (|μ.real {a} - ν.real {a}| + |ν.real {a} - ξ.real {a}|) :=
      hμξ.tsum_le_tsum (fun a => abs_sub_le _ _ _) (hμν.add hνξ)
    _ = (∑' a, |μ.real {a} - ν.real {a}|) +
          (∑' a, |ν.real {a} - ξ.real {a}|) := by
      exact hμν.tsum_add hνξ

/-- Total variation contracts under a measurable deterministic map. -/
theorem matchingSectorJointLimitTV_map_le {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β) (hf : Measurable f) :
    jointLimitTV (μ.map f) (ν.map f) ≤ jointLimitTV μ ν := by
  have h := jointLimitTV_kernel_contraction μ ν (Kernel.deterministic f hf)
  rw [Measure.deterministic_comp_eq_map hf, Measure.deterministic_comp_eq_map hf] at h
  exact h

/-- Pass a uniform finite-cutoff total-variation bound through two local limits. -/
theorem matchingSectorJointLimitTV_limit_bound {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Y : ℕ → Measure α) [∀ m, IsProbabilityMeasure (X m)]
    [∀ m, IsProbabilityMeasure (Y m)] (δ : ℝ)
    (hX : Tendsto (fun m => jointLimitTV μ (X m)) atTop (𝓝 0))
    (hY : Tendsto (fun m => jointLimitTV (Y m) ν) atTop (𝓝 0))
    (hbound : ∀ m, jointLimitTV (X m) (Y m) ≤ δ) :
    jointLimitTV μ ν ≤ δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hXevent := hX.eventually
    (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  have hYevent := hY.eventually
    (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨m, hmX, hmY⟩ := (hXevent.and hYevent).exists
  have htri₁ := matchingSectorJointLimitTV_triangle μ (X m) ν
  have htri₂ := matchingSectorJointLimitTV_triangle (X m) (Y m) ν
  linarith [htri₁, htri₂, hbound m, hmX, hmY]

theorem matchingSectorJointLimitTV_symm {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : jointLimitTV μ ν = jointLimitTV ν μ := by
  unfold jointLimitTV
  apply tsum_congr
  intro a
  exact abs_sub_comm _ _

/-- The finite-filling parity reconstruction is measurable on the product contour-field
space. Its exceptional infinite-support branch is measurable because finiteness of the active
filling set is a countable union of exact finite-support cylinders. -/
theorem matchingSectorLimitSpinFromContours_measurable
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measurable (matchingSectorLimitSpinFromContours M reference) := by
  classical
  letI : Countable Cube := by
    dsimp [Cube]
    infer_instance
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    QuotientAddGroup.mk_surjective.countable
  letI : Countable (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by infer_instance
  letI : Countable (Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) := by
    infer_instance
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
    unfold MatchingSectorContour MatchingCylinder.Contour MatchingCylinder.IsContour
    infer_instance
  refine measurable_pi_iff.mpr ?_
  intro v
  let S (field : MatchingSectorContour n Θ₁ Θ₂ M → Bool) :
      Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true ∧ field γ = true}
  let exact (F : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
      Set (MatchingSectorContour n Θ₁ Θ₂ M → Bool) :=
    {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool | ∀ γ, γ ∈ F ↔
      MatchingCylinder.filling γ v = true ∧ field γ = true}
  have hexact (F : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) : MeasurableSet (exact F) := by
    change MeasurableSet {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool | ∀ γ, γ ∈ F ↔
      MatchingCylinder.filling γ v = true ∧ field γ = true}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro γ
    have hEval : Measurable (fun field : MatchingSectorContour n Θ₁ Θ₂ M → Bool => field γ) :=
      measurable_pi_apply γ
    by_cases hF : γ ∈ F <;> by_cases hfill : MatchingCylinder.filling γ v = true
    · convert hEval (MeasurableSet.singleton true) using 1
      ext field
      simp [hF, hfill]
    · simp [hF, hfill]
    · convert hEval (MeasurableSet.singleton false) using 1
      ext field
      simp [hF, hfill]
    · simp [hF, hfill]
  have hfiniteSet : MeasurableSet {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool |
      (S field).Finite} := by
    have heq : {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool | (S field).Finite} =
        ⋃ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M), exact F := by
      ext field
      constructor
      · intro hS
        refine Set.mem_iUnion.mpr ⟨hS.toFinset, ?_⟩
        intro γ
        simpa [exact, S] using hS.mem_toFinset (a := γ)
      · intro hF
        rcases Set.mem_iUnion.mp hF with ⟨F, hF⟩
        have hset : S field = (F : Set (MatchingSectorContour n Θ₁ Θ₂ M)) := by
          ext γ
          simpa [S] using (hF γ).symm
        change (S field).Finite
        rw [hset]
        exact F.finite_toSet
    rw [heq]
    exact MeasurableSet.iUnion hexact
  let oddExact : Set (MatchingSectorContour n Θ₁ Θ₂ M → Bool) :=
    ⋃ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M),
      if Bool.xor (reference v) (decide (F.card % 2 = 1)) = true then exact F else ∅
  have hoddExact : MeasurableSet oddExact := by
    unfold oddExact
    apply MeasurableSet.iUnion
    intro F
    split_ifs with h
    · exact hexact F
    · exact MeasurableSet.empty
  have hfiber : {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool |
      matchingSectorLimitSpinFromContours M reference field v = true} =
      (if reference v then {field | (S field).Infinite} else ∅) ∪ oddExact := by
    ext field
    by_cases hS : (S field).Finite
    · let F₀ : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := hS.toFinset
      have hF₀ : field ∈ exact F₀ := by
        intro γ
        simp [exact, F₀, S]
      have hsame : ∀ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M),
          field ∈ exact F → F = F₀ := by
        intro F hF
        apply Finset.ext
        intro γ
        have hγF₀ : γ ∈ F₀ ↔ γ ∈ S field := by
          simp [F₀]
        have hγF : γ ∈ F ↔ γ ∈ S field := by
          simpa [S] using hF γ
        exact hγF.trans hγF₀.symm
      have hodd : field ∈ oddExact ↔
          Bool.xor (reference v) (decide (F₀.card % 2 = 1)) = true := by
        constructor
        · intro h
          rcases Set.mem_iUnion.mp h with ⟨F, hF⟩
          split_ifs at hF with hp
          · have hEq := hsame F hF
            simpa [hEq] using hp
          · simp at hF
        · intro h
          apply Set.mem_iUnion.mpr
          refine ⟨F₀, ?_⟩
          simp [hF₀, h]
      simp [matchingSectorLimitSpinFromContours, S, hS, F₀, hodd]
    · have hnotOdd : field ∉ oddExact := by
        intro h
        rcases Set.mem_iUnion.mp h with ⟨F, hF⟩
        split_ifs at hF with hp
        · have hset : S field = (F : Set (MatchingSectorContour n Θ₁ Θ₂ M)) := by
            ext γ
            simpa [S] using (hF γ).symm
          exact hS (hset ▸ F.finite_toSet)
        · simp at hF
      have hInf : (S field).Infinite := hS
      simp [matchingSectorLimitSpinFromContours, S, hS, hInf, hnotOdd]
  have hinfiniteSet : MeasurableSet {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool |
      (S field).Infinite} := by
    convert hfiniteSet.compl using 1 <;> ext field <;> rfl
  have hcoord : Measurable (fun field : MatchingSectorContour n Θ₁ Θ₂ M → Bool =>
      matchingSectorLimitSpinFromContours M reference field v) := by
    apply measurable_to_bool
    change MeasurableSet {field : MatchingSectorContour n Θ₁ Θ₂ M → Bool |
      matchingSectorLimitSpinFromContours M reference field v = true}
    rw [hfiber]
    by_cases h : reference v
    · simpa [h] using hinfiniteSet.union hoddExact
    · simpa [h] using hoddExact
  exact hcoord

/-- The finite set of contours of mass at most `k` whose fillings meet a spin window. It is
finite by the filling-diameter estimate (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingSectorSmallFillingWindow
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  by
    classical
    exact A.biUnion fun v =>
      (matchingSectorSmallFillingContours_finite n Θ₁ Θ₂ M v k).toFinset

/-- Every contour of mass at most `k` whose filling meets `A` is retained in the finite window. -/
theorem matchingSectorSmallFillingWindow_contains
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ)
    {γ : MatchingSectorContour n Θ₁ Θ₂ M} {v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)}
    (hv : v ∈ A) (hfill : MatchingCylinder.filling γ v = true)
    (hmass : MatchingCylinder.mass γ ≤ k) :
    γ ∈ matchingSectorSmallFillingWindow M A k := by
  classical
  change γ ∈ A.biUnion fun w =>
    (matchingSectorSmallFillingContours_finite n Θ₁ Θ₂ M w k).toFinset
  apply Finset.mem_biUnion.mpr
  refine ⟨v, hv, ?_⟩
  exact (matchingSectorSmallFillingContours_finite n Θ₁ Θ₂ M v k).mem_toFinset.mpr
    ⟨hfill, hmass⟩

/-- Spin parity computed from a finite contour-indicator window. -/
@[expose] def matchingSectorTruncatedSpinWindow
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (η : B → Bool) : A → Bool :=
  fun v => Bool.xor (reference v.1)
    (decide (((B.attach.filter fun γ =>
      η γ = true ∧ MatchingCylinder.filling γ.1 v.1 = true).card % 2) = 1))

/-- On a finite cutoff, the full spin window agrees with the truncated parity window whenever
no large contour filling meets the queried sites. This is the deterministic part of the
finite-cutoff coupling used in the law-identification bridge. -/
theorem matchingSectorFiniteCutoffSpinWindow_eq_truncated
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (k : ℕ) (F : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hcontains : ∀ γ ∈ F, ∀ v ∈ A, MatchingCylinder.filling γ v = true →
      MatchingCylinder.mass γ ≤ k → γ ∈ B)
    (hsmall : ∀ γ ∈ F, ∀ v ∈ A, MatchingCylinder.filling γ v = true →
      MatchingCylinder.mass γ ≤ k) :
    contourWindowSpins reference A F =
      matchingSectorTruncatedSpinWindow M reference A B
        (contourFamilyIndicatorWindow B F) := by
  classical
  funext v
  have hcard : (F.filter fun γ => MatchingCylinder.filling γ v.1 = true).card =
      (B.attach.filter fun γ => decide (γ.1 ∈ F) = true ∧
        MatchingCylinder.filling γ.1 v.1 = true).card := by
    let S := F.filter fun γ => MatchingCylinder.filling γ v.1 = true
    let T := B.attach.filter fun γ => decide (γ.1 ∈ F) = true ∧
      MatchingCylinder.filling γ.1 v.1 = true
    have himage : T.image Subtype.val = S := by
      ext γ
      constructor
      · intro hγ
        rcases Finset.mem_image.mp hγ with ⟨δ, hδ, rfl⟩
        have hδT : δ ∈ T := by simpa [T] using hδ
        have hδ' := (Finset.mem_filter.mp hδT).2
        exact Finset.mem_filter.mpr ⟨of_decide_eq_true hδ'.1, hδ'.2⟩
      · intro hγ
        have hγ' := Finset.mem_filter.mp hγ
        have hB : γ ∈ B := by
          exact hcontains γ hγ'.1 v.1 v.property hγ'.2
            (hsmall γ hγ'.1 v.1 v.property hγ'.2)
        refine Finset.mem_image.mpr ⟨⟨γ, hB⟩, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨by simp, ?_⟩
        exact ⟨by simp [hγ'.1], hγ'.2⟩
    have hinj : Set.InjOn (Subtype.val : {γ // γ ∈ B} → _) (↑T) := by
      intro x hx y hy hxy
      exact Subtype.ext hxy
    calc
      S.card = (T.image Subtype.val).card := by rw [himage]
      _ = T.card := Finset.card_image_iff.mpr hinj
  have hcard' : (F.filter fun γ => MatchingCylinder.filling γ v.1 = true).card =
      (B.attach.filter fun γ => γ.1 ∈ F ∧
        MatchingCylinder.filling γ.1 v.1 = true).card := by
    simpa only [decide_eq_true_eq] using hcard
  simp only [contourWindowSpins, matchingSectorTruncatedSpinWindow,
    contourFamilyIndicatorWindow, decide_eq_true_eq]
  rw [hcard']

/-- Deterministic images of one probability law are close in countable total variation when
their maps agree outside an exceptional event. This is the coupling estimate used when
truncating contour parity to a finite set of filling contours. -/
theorem jointLimitTV_map_agree_except
    {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → β) (hf : Measurable f) (hg : Measurable g)
    (hE : MeasurableSet {x | f x ≠ g x}) :
    jointLimitTV (μ.map f) (μ.map g) ≤ 2 * μ.real {x | f x ≠ g x} := by
  classical
  have hdirac (x : α) :
      jointLimitTV (Measure.dirac (f x)) (Measure.dirac (g x)) =
        if f x = g x then 0 else 2 := by
    by_cases h : f x = g x
    · rw [h]
      simp [jointLimitTV]
    · have hterm (y : β) :
          |(Measure.dirac (f x)).real {y} - (Measure.dirac (g x)).real {y}| =
            if y = f x then 1 else if y = g x then 1 else 0 := by
        by_cases hyf : y = f x
        · subst y
          simp [Measure.real, h]
        · by_cases hyg : y = g x
          · subst y
            simp [Measure.real, h, hyf]
          · simp [Measure.real, hyf, hyg]
      unfold jointLimitTV
      simp_rw [hterm]
      rw [tsum_eq_sum (s := {f x, g x}) (fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        have hy₁ : y ≠ f x := fun heq => hy (Or.inl heq)
        have hy₂ : y ≠ g x := fun heq => hy (Or.inr heq)
        simp [hy₁, hy₂])]
      simp [h]
      norm_num
  have hcomp := jointLimitTV_comp_le_integral μ
    (Kernel.deterministic f hf) (Kernel.deterministic g hg)
  rw [Measure.deterministic_comp_eq_map hf,
    Measure.deterministic_comp_eq_map hg] at hcomp
  calc
    jointLimitTV (μ.map f) (μ.map g) ≤
        ∫ x, jointLimitTV (Measure.dirac (f x)) (Measure.dirac (g x)) ∂μ := by
          simpa only [Kernel.deterministic_apply] using hcomp
    _ = ∫ x, ({x | f x ≠ g x}).indicator (fun _ => (2 : ℝ)) x ∂μ := by
      congr 1
      funext x
      rw [hdirac]
      by_cases h : f x = g x <;> simp [h]
    _ = 2 * μ.real {x | f x ≠ g x} := by
      rw [MeasureTheory.integral_indicator_const 2 hE, smul_eq_mul]
      ring

/-- An event under the measure associated to a finite gas law has exactly its gas event mass.
The identity lets the cutoff coupling estimate be applied to `jointLimitTV_map_agree_except`.
-/
theorem contourGasFamilyEventMeasure_eq
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {S : Set G.Carrier}
    [MeasurableSingletonClass (GasAllowedFamily (G := G) S)]
    (π : Law z S) (E : GasAllowedFamily (G := G) S → Prop) :
    (lawPMF π).toMeasure {F | E F} = contourFamilyEventMass π E := by
  classical
  calc
    (lawPMF π).toMeasure {F | E F} =
        ∑' F, ({F | E F} : Set (GasAllowedFamily (G := G) S)).indicator
          (lawPMF π) F :=
      PMF.toMeasure_apply_eq_tsum (p := lawPMF π) (s := {F | E F})
    _ = contourFamilyEventMass π E := by
      unfold contourFamilyEventMass
      apply tsum_congr
      intro F
      simp [Set.indicator, Set.mem_setOf_eq]

/-- A finite union of gas-family events is bounded by the sum of their event masses. -/
theorem contourGasFamilyEventMass_biUnion_le
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {S : Set G.Carrier}
    [MeasurableSingletonClass (GasAllowedFamily (G := G) S)]
    (π : Law z S) {ι : Type*} (I : Finset ι)
    (P : ι → GasAllowedFamily (G := G) S → Prop) :
    contourFamilyEventMass π (fun F => ∃ i ∈ I, P i F) ≤
      ∑ i ∈ I, contourFamilyEventMass π (P i) := by
  classical
  let μ := (lawPMF π).toMeasure
  let E : Set (GasAllowedFamily (G := G) S) := {F | ∃ i ∈ I, P i F}
  have hsub : E ⊆ ⋃ i : {i // i ∈ I}, {F | P i.1 F} := by
    intro F hF
    rcases hF with ⟨i, hi, hPi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hPi⟩
  calc
    contourFamilyEventMass π (fun F => ∃ i ∈ I, P i F) = μ E := by
      symm
      exact contourGasFamilyEventMeasure_eq π _
    _ ≤ μ (⋃ i : {i // i ∈ I}, {F | P i.1 F}) := measure_mono hsub
    _ ≤ ∑' i : {i // i ∈ I}, μ {F | P i.1 F} := measure_iUnion_le _
    _ = ∑ i ∈ I, μ {F | P i F} := by
      letI : Fintype {i // i ∈ I} := Finset.Subtype.fintype I
      rw [tsum_fintype]
      simpa only [Finset.attach_eq_univ, μ] using
        (Finset.sum_attach I (fun i => μ {F | P i F}))
    _ = ∑ i ∈ I, contourFamilyEventMass π (P i) := by
      apply Finset.sum_congr rfl
      intro i hi
      change (lawPMF π).toMeasure {F | P i F} = _
      exact contourGasFamilyEventMeasure_eq π _

/-- Under the discrete measurable space, a gas-family event has measure equal to its PMF mass.
This form does not require singleton measurability. -/
theorem contourGasFamilyEventMeasure_eq_top
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : Law z S) (E : GasAllowedFamily (G := G) S → Prop) :
    letI : MeasurableSpace (GasAllowedFamily (G := G) S) := ⊤
    (lawPMF π).toMeasure {F | E F} = contourFamilyEventMass π E := by
  classical
  letI : MeasurableSpace (GasAllowedFamily (G := G) S) := ⊤
  calc
    (lawPMF π).toMeasure {F | E F} =
        ∑' F, ({F | E F} : Set (GasAllowedFamily (G := G) S)).indicator
          (lawPMF π) F :=
      PMF.toMeasure_apply_eq_tsum (p := lawPMF π) (s := {F | E F})
    _ = contourFamilyEventMass π E := by
      unfold contourFamilyEventMass
      apply tsum_congr
      intro F
      simp [Set.indicator, Set.mem_setOf_eq]

/-- Comparing a finite-cutoff spin window with parity truncated to `B` costs only the
probability of a large filling that reaches the observation window. The common source measure
is the finite gas law, so this is an application of
`jointLimitTV_map_agree_except` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteGasSpinWindowTV_truncation
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {S : Set (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β) S)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (k : ℕ) (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hB : ∀ F : GasAllowedFamily (G := cylinderContourGas
        (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S,
      ∀ γ ∈ F.val.val, ∀ v ∈ A,
        MatchingCylinder.filling γ v = true → MatchingCylinder.mass γ ≤ k → γ ∈ B) :
    letI : MeasurableSpace (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) := ⊤
    letI : MeasurableSingletonClass (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) := inferInstance
    let μ := (lawPMF π).toMeasure
    jointLimitTV
      (μ.map fun F => contourWindowSpins reference A F.val.val)
      (μ.map fun F => matchingSectorTruncatedSpinWindow M reference A B
        (contourFamilyIndicatorWindow B F.val.val)) ≤
      2 * μ.real {F | ∃ v ∈ A, ∃ γ,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          γ ∈ F.val.val} := by
  classical
  letI : MeasurableSpace (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) := ⊤
  letI : MeasurableSingletonClass (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) := inferInstance
  let μ := (lawPMF π).toMeasure
  let f : GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S → A → Bool :=
    fun F => contourWindowSpins reference A F.val.val
  let g : GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S → A → Bool :=
    fun F => matchingSectorTruncatedSpinWindow M reference A B
      (contourFamilyIndicatorWindow B F.val.val)
  let E : Set (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) :=
    {F | ∃ v ∈ A, ∃ γ, MatchingCylinder.filling γ v = true ∧
      k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val}
  letI : Countable Cube := by
    dsimp [Cube]
    infer_instance
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    QuotientAddGroup.mk_surjective.countable
  letI : Countable (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by infer_instance
  letI : Countable (Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) := by infer_instance
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
    unfold MatchingSectorContour MatchingCylinder.Contour MatchingCylinder.IsContour
    infer_instance
  letI : Countable (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)).Carrier := by
    change Countable (MatchingSectorContour n Θ₁ Θ₂ M)
    infer_instance
  letI : Countable (Finset (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)).Carrier) := Finset.countable
  letI : Countable (GasAllowedFamily (G := cylinderContourGas
      (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S) := by
    have hinj : Function.Injective (fun F : GasAllowedFamily (G := cylinderContourGas
        (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)) S => F.val.val) := by
      intro F H heq
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    exact hinj.countable
  have hsubset : {F | f F ≠ g F} ⊆ E := by
    intro F hneq
    by_contra hnot
    have hsmall : ∀ γ ∈ F.val.val, ∀ v ∈ A,
        MatchingCylinder.filling γ v = true → MatchingCylinder.mass γ ≤ k := by
      intro γ hγ v hv hfill
      by_contra hlarge
      exact hnot ⟨v, hv, γ, hfill, Nat.lt_of_not_ge hlarge, hγ⟩
    have heq := matchingSectorFiniteCutoffSpinWindow_eq_truncated
      M reference A k F.val.val B
        (fun γ hmem v hv hfill hmass => hB F γ hmem v hv hfill hmass) hsmall
    have heq' : f F = g F := by
      change contourWindowSpins reference A F.val.val =
        matchingSectorTruncatedSpinWindow M reference A B
          (contourFamilyIndicatorWindow B F.val.val)
      exact heq
    exact hneq heq'
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  have hE : MeasurableSet {F | f F ≠ g F} := by simp
  calc
    jointLimitTV (μ.map f) (μ.map g) ≤ 2 * μ.real {F | f F ≠ g F} :=
      jointLimitTV_map_agree_except μ f g hf hg hE
    _ ≤ 2 * μ.real E := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change ENNReal.toReal (μ {F | f F ≠ g F}) ≤ ENNReal.toReal (μ E)
      apply ENNReal.toReal_mono (measure_ne_top μ E)
      exact measure_mono hsubset

/-- The full contour indicator field of a finite family, used as the second coordinate of the
finite-cutoff joint law. -/
@[expose] def matchingSectorFiniteFamilyContourField
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (F : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    MatchingSectorContour n Θ₁ Θ₂ M → Bool := by
  classical
  exact fun γ => decide (γ ∈ F)

/-- At every finite cutoff, the reconstructed spin is exactly the reference toggled by the
parity of the fillings whose contour coordinate is present. This is an identity of the actual
sample fields, before taking any probability limit (§6.6.1 [`sec:ising-bubbles`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteCutoffSpin_eq_contourParity
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (F : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    matchingSectorReconstructSpin reference F v =
      matchingSectorLimitSpinFromContours M reference
        (matchingSectorFiniteFamilyContourField F) v := by
  classical
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true ∧
      matchingSectorFiniteFamilyContourField F γ = true}
  have hfinite : ∀ x, ({γ : MatchingSectorContour n Θ₁ Θ₂ M |
      MatchingCylinder.filling γ x = true ∧
        matchingSectorFiniteFamilyContourField F γ = true} :
        Set (MatchingSectorContour n Θ₁ Θ₂ M)).Finite := by
    intro x
    apply (Finset.finite_toSet F).subset
    intro γ hγ
    have hmem : matchingSectorFiniteFamilyContourField F γ = true := hγ.2
    simpa [matchingSectorFiniteFamilyContourField] using hmem
  have hfilter : (hfinite v).toFinset =
      F.filter (fun γ => MatchingCylinder.filling γ v = true) := by
    ext γ
    rw [(hfinite v).mem_toFinset]
    simp [matchingSectorFiniteFamilyContourField, and_comm]
  have hparity := matchingSectorLimitSpinFromContours_eq_parity
    M reference (matchingSectorFiniteFamilyContourField F) hfinite
  rw [hparity v, hfilter]
  rfl

/-- The coupled finite-cutoff law of the reconstructed spin and the full contour indicator
field. Both coordinates are pushed forward from the same sampled gas family. -/
@[expose] def matchingSectorCutoffSpinContourFieldPMF
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    PMF ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (MatchingSectorContour n Θ₁ Θ₂ M → Bool)) :=
  (lawPMF π).map fun F =>
    (matchingSectorReconstructSpin reference F.val.val,
      matchingSectorFiniteFamilyContourField F.val.val)

/-- The deterministic finite-cutoff spin/contour identity holds inside the coupled law, with
the same sampled family providing each marginal (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorCutoffSpinContourFieldPMF_eq_parityMap
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    matchingSectorCutoffSpinContourFieldPMF π reference =
      (lawPMF π).map fun F =>
        (matchingSectorLimitSpinFromContours M reference
          (matchingSectorFiniteFamilyContourField F.val.val),
          matchingSectorFiniteFamilyContourField F.val.val) := by
  classical
  unfold matchingSectorCutoffSpinContourFieldPMF
  apply congrArg (fun f => (lawPMF π).map f)
  funext F
  apply Prod.ext
  · funext v
    exact matchingSectorFiniteCutoffSpin_eq_contourParity
      M reference F.val.val v
  · rfl

/-- Uniform finite-cutoff tail for large contours whose filling contains a fixed cube. The
cutoff gas family is finite, while the activity sum is controlled on the whole matching
cylinder (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorCutoffLargeFilling_occurrence_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (cutoff k : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z : G.Carrier → NNReal := contourBoltzmannActivity β
          let S : Finset G.Carrier :=
            matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M cutoff reference
          let π := ContourGas.finiteLaw (G := G) z S
          ContourGas.contourFamilyEventMass π
            (fun F => ∃ γ ∈ S, MatchingCylinder.filling γ v = true ∧
              k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val) ≤
                ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
  obtain ⟨C, c, hC, hc, hactivity⟩ := matchingSectorFillingTailActivity_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M cutoff k reference v
  classical
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : G.Carrier → NNReal := contourBoltzmannActivity β
  let S : Finset G.Carrier :=
    matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M cutoff reference
  let π := ContourGas.finiteLaw (G := G) z S
  let P : G.Carrier → Prop := fun γ =>
    MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ
  let T : Set G.Carrier := {γ | γ ∈ S ∧ P γ}
  let V : Set G.Carrier := {γ | P γ}
  have hsub : T ⊆ V := by
    intro γ hγ
    exact hγ.2
  have hdelete := contourFamilyEventMass_exists_property_le_sum π S P
  have hdelete' : ContourGas.contourFamilyEventMass π
      (fun F => ∃ γ ∈ S, MatchingCylinder.filling γ v = true ∧
        k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val) ≤
      ∑' γ : {γ : G.Carrier // γ ∈ S ∧ P γ},
        (z γ.1 : ENNReal) := by
    have hevent :
        (fun F : GasAllowedFamily (G := G) (S : Set G.Carrier) =>
          ∃ γ ∈ S, MatchingCylinder.filling γ v = true ∧
            k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val) =
        (fun F : GasAllowedFamily (G := G) (S : Set G.Carrier) =>
          ∃ γ ∈ S, P γ ∧ γ ∈ F.val.val) := by
      funext F
      apply propext
      constructor
      · rintro ⟨γ, hγS, hfill, hrest⟩
        rcases hrest with ⟨hk, hγF⟩
        exact ⟨γ, hγS, ⟨hfill, hk⟩, hγF⟩
      · rintro ⟨γ, hγS, hP, hγF⟩
        exact ⟨γ, hγS, hP.1, hP.2, hγF⟩
    rw [hevent]
    exact hdelete
  calc
    _ ≤ ∑' γ : {γ : G.Carrier // γ ∈ S ∧ P γ}, (z γ.1 : ENNReal) := hdelete'
    _ ≤ ∑' γ : {γ : G.Carrier // P γ},
        (contourBoltzmannActivity β γ.1 : ENNReal) := by
      exact ENNReal.tsum_mono_subtype
        (fun γ : G.Carrier => (contourBoltzmannActivity β γ : ENNReal)) hsub
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
      simpa [G, cylinderContourGas] using hactivity β hβ n Θ₁ Θ₂ M v k

/-- Joint finite-window law of reconstructed spins and contour indicators under one compatible
gas law. It keeps the two coordinates coupled through the same sampled family. -/
@[expose] def matchingSectorFiniteGasSpinContourWindowPMF
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    PMF ((A → Bool) × (B → Bool)) :=
  (lawPMF π).map fun F =>
    (contourWindowSpins reference A F.val.val,
      contourFamilyIndicatorWindow B F.val.val)

/-- Restricting the exact finite-cutoff coupling to any two finite windows preserves the
deterministic parity identity. The source family is still sampled only once, so this is the
joint spin/contour window law at the cutoff, not a product of its marginals
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteGasSpinContourWindowPMF_eq_parityMap
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    matchingSectorFiniteGasSpinContourWindowPMF π reference A B =
      (lawPMF π).map fun F =>
        (A.restrict (matchingSectorLimitSpinFromContours M reference
          (matchingSectorFiniteFamilyContourField F.val.val)),
          contourFamilyIndicatorWindow B F.val.val) := by
  classical
  unfold matchingSectorFiniteGasSpinContourWindowPMF
  apply congrArg (fun f => (lawPMF π).map f)
  funext F
  apply Prod.ext
  · funext v
    change contourWindowSpins reference A F.val.val v = _
    exact matchingSectorFiniteCutoffSpin_eq_contourParity
      M reference F.val.val v
  · rfl

/-- The first marginal of the joint finite-window law is the ordinary finite-gas spin window
law. -/
theorem matchingSectorFiniteGasSpinContourWindowPMF_fst
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (matchingSectorFiniteGasSpinContourWindowPMF π reference A B).map Prod.fst =
      finiteGasObservablePMF π (contourWindowSpins reference A) := by
  classical
  unfold matchingSectorFiniteGasSpinContourWindowPMF finiteGasObservablePMF
  rw [PMF.map_comp]
  rfl

/-- The second marginal of the joint finite-window law is the ordinary finite-gas contour
indicator window law. -/
theorem matchingSectorFiniteGasSpinContourWindowPMF_snd
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (matchingSectorFiniteGasSpinContourWindowPMF π reference A B).map Prod.snd =
      contourGasIndicatorWindowPMF π B := by
  classical
  unfold matchingSectorFiniteGasSpinContourWindowPMF contourGasIndicatorWindowPMF
    finiteGasObservablePMF
  rw [PMF.map_comp]
  rfl

/-- A finite spin window sees a large filling only if one of its sites sees one. Summing the
fixed-site cutoff occurrence estimate gives a uniform window tail. -/
theorem matchingSectorFiniteGasLargeFillingWindow_probability_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (cutoff : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ),
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z : G.Carrier → NNReal := contourBoltzmannActivity β
          let S : Finset G.Carrier :=
            matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M cutoff reference
          let π := ContourGas.finiteLaw (G := G) z S
          letI : MeasurableSpace (GasAllowedFamily (G := G) (S : Set G.Carrier)) := ⊤
          let μ := (lawPMF π).toMeasure
          μ.real {F | ∃ v ∈ A, ∃ γ,
            MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
              γ ∈ F.val.val} ≤
            (A.card : ℝ) * C * Real.exp (-c * (k : ℝ) * β) := by
  obtain ⟨C, c, hC, hc, hocc⟩ := matchingSectorCutoffLargeFilling_occurrence_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M cutoff reference A k
  classical
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : G.Carrier → NNReal := contourBoltzmannActivity β
  let S : Finset G.Carrier :=
    matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M cutoff reference
  let π := ContourGas.finiteLaw (G := G) z S
  letI : MeasurableSpace (GasAllowedFamily (G := G) (S : Set G.Carrier)) := ⊤
  let μ := (lawPMF π).toMeasure
  let P : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) →
      GasAllowedFamily (G := G) (S : Set G.Carrier) → Prop := fun v F =>
    ∃ γ, MatchingCylinder.filling γ v = true ∧
      k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val
  let Ps : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) →
      GasAllowedFamily (G := G) (S : Set G.Carrier) → Prop := fun v F =>
    ∃ γ ∈ S, MatchingCylinder.filling γ v = true ∧
      k < MatchingCylinder.mass γ ∧ γ ∈ F.val.val
  let E : Set (GasAllowedFamily (G := G) (S : Set G.Carrier)) :=
    {F | ∃ v ∈ A, P v F}
  have hE : E = ⋃ v : {v // v ∈ A}, {F | Ps v.1 F} := by
    ext F
    constructor
    · rintro ⟨v, hv, γ, hfill, hmass, hγF⟩
      have hγS : γ ∈ S := F.property hγF
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, γ, hγS, hfill, hmass, hγF⟩
    · intro hF
      rcases Set.mem_iUnion.mp hF with ⟨v, hγ⟩
      rcases hγ with ⟨γ, hγS, hfill, hmass, hγF⟩
      exact ⟨v.1, v.2, γ, hfill, hmass, hγF⟩
  have hmeasureEach (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
      μ {F | Ps v F} ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
    change (lawPMF π).toMeasure {F | Ps v F} ≤ _
    rw [contourGasFamilyEventMeasure_eq_top π (Ps v)]
    exact hocc β hβ n Θ₁ Θ₂ M cutoff k reference v
  letI : Fintype {v // v ∈ A} := Finset.Subtype.fintype A
  have hmeasure : μ E ≤
      ∑ v ∈ A, ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
    rw [hE]
    calc
      μ (⋃ v : {v // v ∈ A}, {F | Ps v.1 F}) ≤
          ∑' v : {v // v ∈ A}, μ {F | Ps v.1 F} := measure_iUnion_le _
      _ = ∑ v : {v // v ∈ A}, μ {F | Ps v.1 F} := by rw [tsum_fintype]
      _ ≤ ∑ v : {v // v ∈ A}, ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) :=
        Finset.sum_le_sum fun v hv => hmeasureEach v.1
      _ = ∑ v ∈ A, ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach A (fun _ =>
            ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β))))
  have hsum_ne : (∑ v ∈ A,
      ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β))) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro v hv
    exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hsum_ne hmeasure
  have hconst : ((∑ v ∈ A,
      ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)))).toReal =
      (A.card : ℝ) * (C * Real.exp (-c * (k : ℝ) * β)) := by
    rw [ENNReal.toReal_sum]
    · simp [ENNReal.toReal_ofReal, Finset.sum_const, nsmul_eq_mul,
        mul_nonneg hC.le (Real.exp_nonneg _)]
    · intro v hv
      exact ENNReal.ofReal_ne_top
  rw [hconst] at hreal
  change ((lawPMF π).toMeasure {F | ∃ v ∈ A, ∃ γ,
      MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
        γ ∈ F.val.val}).toReal ≤ _
  rw [PMF.toMeasure_apply_eq_tsum]
  simpa [P, E, μ, Measure.real, mul_assoc] using hreal

/-- Projecting a cutoff spin joint window onto its spin coordinate gives the cutoff spin-window
law. -/
theorem matchingSectorFixedReferenceJointWindow_fst
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    (jointLimitWindowLaw
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map Prod.fst =
      (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  have hrestr : Measurable
      (fun s : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool => A.restrict s) :=
    (Finset.measurable_restrict A)
  calc
    (jointLimitWindowLaw
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map Prod.fst =
        (matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference).map
          (fun s => A.restrict s) := by
      unfold jointLimitWindowLaw matchingSectorFixedReferenceJointMeasure
      rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅)]
      change Measure.map ((fun s => A.restrict s) ∘ Prod.fst)
        (Measure.map (fun s => (s, matchingSectorTrivialBase))
          (matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference)) = _
      rw [Measure.map_map (hrestr.comp measurable_fst) measurable_prodMk_right]
      rfl
    _ = (matchingSectorFixedReferenceCutoffWindowPMF
          β n Θ₁ Θ₂ M m reference A).toMeasure := by
      unfold matchingSectorFixedReferenceSpinMeasure
      rw [PMF.toMeasure_map (fun s => A.restrict s)
        (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference) hrestr]
      rfl

/-- Projecting a cutoff contour joint window onto its contour coordinate gives the contour
indicator law. -/
theorem matchingSectorCutoffContourJointWindow_fst
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (B : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (jointLimitWindowLaw
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) B ∅).map Prod.fst =
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference B).toMeasure := by
  classical
  letI : Fintype B := Fintype.ofFinite _
  rw [matchingSectorCutoffContourJointWindow_eq]
  let baseWindow := (∅ : Finset Empty).restrict matchingSectorTrivialBase
  let μ := (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference B).toMeasure
  change Measure.map Prod.fst (Measure.map (fun η => (η, baseWindow)) μ) = μ
  calc
    Measure.map Prod.fst (Measure.map (fun η => (η, baseWindow)) μ) =
        Measure.map (Prod.fst ∘ fun η => (η, baseWindow)) μ :=
      Measure.map_map measurable_fst (measurable_id.prodMk measurable_const)
    _ = μ := by
      have hcomp : Prod.fst ∘ (fun η : B → Bool => (η, baseWindow)) = id := by
        funext η
        rfl
      rw [hcomp, Measure.map_id]

/-- Uniformly in the height cutoff, the cutoff spin window is close to parity of the finite set
of contours of mass at most `k` that can fill that window. The error is the large-filling tail
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorCutoffSpinWindowTV_smallFillingWindow_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (cutoff : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (k : ℕ),
          let B := matchingSectorSmallFillingWindow M A k
          jointLimitTV
            (matchingSectorFixedReferenceCutoffWindowPMF
              β n Θ₁ Θ₂ M cutoff reference A).toMeasure
            ((matchingSectorCutoffContourWindowPMF
              β n Θ₁ Θ₂ M cutoff reference B).map
                (matchingSectorTruncatedSpinWindow M reference A B)).toMeasure ≤
            2 * (A.card : ℝ) * C * Real.exp (-c * (k : ℝ) * β) := by
  obtain ⟨C, c, hC, hc, htail⟩ := matchingSectorFiniteGasLargeFillingWindow_probability_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M cutoff reference A k
  classical
  let B := matchingSectorSmallFillingWindow M A k
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let S : Finset G.Carrier :=
    matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M cutoff reference
  let π : Law (G := G) (contourBoltzmannActivity β) (S : Set G.Carrier) :=
    ContourGas.finiteLaw (G := G) (contourBoltzmannActivity β) S
  letI : MeasurableSpace (GasAllowedFamily (G := G) (S : Set G.Carrier)) := ⊤
  let μ := (lawPMF π).toMeasure
  let f : GasAllowedFamily (G := G) (S : Set G.Carrier) → A → Bool :=
    fun F => contourWindowSpins reference A F.val.val
  let g : GasAllowedFamily (G := G) (S : Set G.Carrier) → A → Bool :=
    fun F => matchingSectorTruncatedSpinWindow M reference A B
      (contourFamilyIndicatorWindow B F.val.val)
  have hB : ∀ F : GasAllowedFamily (G := G) (S : Set G.Carrier),
      ∀ γ ∈ F.val.val, ∀ v ∈ A,
        MatchingCylinder.filling γ v = true → MatchingCylinder.mass γ ≤ k → γ ∈ B := by
    intro F γ hγ v hv hfill hmass
    exact matchingSectorSmallFillingWindow_contains M A k hv hfill hmass
  have hcouple := matchingSectorFiniteGasSpinWindowTV_truncation
    (π := π) reference A k B hB
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  let fGas : GasAllowedFamily (G := G) (S : Set G.Carrier) → A → Bool := f
  have hspinPMF : matchingSectorFixedReferenceCutoffWindowPMF
      β n Θ₁ Θ₂ M cutoff reference A =
        (lawPMF π).map fGas := by
    unfold matchingSectorFixedReferenceCutoffWindowPMF
      matchingSectorFixedReferenceSpinPMF
    rw [PMF.map_comp]
    rfl
  have hspinMap : μ.map f =
      (matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M cutoff reference A).toMeasure := by
    calc
      μ.map f = ((lawPMF π).map fGas).toMeasure := by
        simpa [μ, fGas] using
          (@PMF.toMeasure_map _ _ f
            (⊤ : MeasurableSpace (GasAllowedFamily
              (G := G) (S : Set G.Carrier)))
            (inferInstance : MeasurableSpace (A → Bool)) (lawPMF π) hf)
      _ = _ := (congrArg PMF.toMeasure hspinPMF).symm
  have hwindowPMF : matchingSectorCutoffContourWindowPMF
      β n Θ₁ Θ₂ M cutoff reference B =
        (lawPMF π).map (fun F => contourFamilyIndicatorWindow B F.val.val) := by
    unfold matchingSectorCutoffContourWindowPMF contourGasIndicatorWindowPMF
      finiteGasObservablePMF
    rfl
  have hparityPMF :
      (lawPMF π).map g =
        (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M cutoff reference B).map
          (matchingSectorTruncatedSpinWindow M reference A B) := by
    rw [hwindowPMF, PMF.map_comp]
    rfl
  have hparityMap : μ.map g =
      ((matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M cutoff reference B).map
        (matchingSectorTruncatedSpinWindow M reference A B)).toMeasure := by
    calc
      μ.map g = ((lawPMF π).map g).toMeasure := by
        simpa [μ] using
          (@PMF.toMeasure_map _ _ g
            (⊤ : MeasurableSpace (GasAllowedFamily
              (G := G) (S : Set G.Carrier)))
            (inferInstance : MeasurableSpace (A → Bool)) (lawPMF π) hg)
      _ = _ := congrArg PMF.toMeasure hparityPMF
  change jointLimitTV (μ.map f) (μ.map g) ≤ _ at hcouple
  rw [hspinMap, hparityMap] at hcouple
  have htail' := htail β hβ n Θ₁ Θ₂ M cutoff reference A k
  change μ.real {F | ∃ v ∈ A, ∃ γ,
      MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
        γ ∈ F.val.val} ≤ _ at htail'
  calc
    _ ≤ 2 * μ.real {F | ∃ v ∈ A, ∃ γ,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          γ ∈ F.val.val} := hcouple
    _ ≤ 2 * ((A.card : ℝ) * C * Real.exp (-c * (k : ℝ) * β)) :=
      mul_le_mul_of_nonneg_left htail' (by norm_num)
    _ = 2 * (A.card : ℝ) * C * Real.exp (-c * (k : ℝ) * β) := by ring

end TiltedIsing.Impl.Ising
end

