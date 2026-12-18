-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLeaf
public import TiltedIsing.Impl.Reference.PlaneTrimFinite
public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.Reference.PlaneZeroBlocks
public import TiltedIsing.Impl.Reference.PlaneFibreLattice
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import Mathlib.Tactic

/-! # The plane trim of a label family

Step (b4-trim). The trimmed rows of a label family are indexed by the labels together
with the branches of their Taylor trims, with the outgoing normalization `ζ⁻¹ ^ (deg / 2)` applied
to the measure. The label term of the trimmed family summed over the branches of a label is the
normalization times the difference of the label term of the label and `planeLabelLoc`, the signed
permutation sum of the local terms of its colour-matched leaves, at conserved momenta of a
flavour-neutral block. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section scalar

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- A complex scalar on the measure is a scalar on the leaf readout. -/
theorem planeLeafReadout_smul {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (a : ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs (a • U) μ =
      a * planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U μ := by
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  have ha : U.Integrable (fun _ : (Fin f ⊕ Fin 0) → ℝ × ℝ => a) := integrable_const a
  have hμ : U.withDensity (fun _ => a) B = a • U := by
    ext S hS
    rw [VectorMeasure.withDensity_apply ha, VectorMeasure.integral_const,
      VectorMeasure.restrict_apply_univ]
    simp [B, smul_eq_mul]
  unfold planeLeafReadout
  rw [← hμ]
  have h := referenceUV_pair_weightedPushforward U (fun _ => a) ha id measurable_id
    (planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ)
    (measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ) 1
    (fun y => (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ y).le)
  rw [VectorMeasure.map_id] at h
  rw [h]
  have hI : U.Integrable (planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ) :=
    Integrable.of_bound (C := 1)
      (measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y =>
        (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ y).le)
  simp_rw [mul_comm _ a]
  exact referenceUV_pair_const_mul U _ hI a

theorem planeLeafSymbolTerm_smul {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (a : ℂ)
    (d : Fin f → List (Fin 2)) (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs (a • U) d μ =
      a * planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U d μ := by
  unfold planeLeafSymbolTerm
  rw [planeLeafReadout_smul]
  ring

end scalar

section label

variable (D : AdaptedInfraredCutoffData)

/-- Neutral plane momenta of a colour-matched flavour-neutral leaf at conserved momenta. -/
theorem planeRetainedMomenta_sum_eq_zero {n N : ℕ} (col : Fin n → Bool × Bool)
    (hneut : PlaneFlavourNeutral D col) (e : Fin n ≃ Fin N) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hmatch : ∀ x, planeColourOfLabel D (β (e x)) = col x) :
    ∑ k, planeRetainedMomenta (fun x => β (e x)) (fun x => p (e x)) k = 0 := by
  have h1 : ∑ x, infraredPhysicalMomenta D.shell.p (fun x => β (e x)) (fun x => p (e x)) x = 0 := by
    have := Equiv.sum_comp e (fun i => infraredPhysicalMomenta D.shell.p β p i)
    rw [← hcons, ← this]
    rfl
  refine planeRetained_sum_eq_zero_of_neutral D _ _ h1 ?_
  have h2 : ∀ x, β (e x) = labelOfColour D (col x) := fun x => by
    rw [← hmatch x, labelOfColour_planeColourOfLabel]
  simp_rw [h2]
  exact hneut

variable {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The signed permutation sum of the local terms of the colour-matched leaves of the label `ℓ`. -/
@[expose] noncomputable def planeLabelLoc (N : ℕ) (ℓ : I) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) : ℂ :=
  if h : deg ℓ = N then
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
      (if ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x then
        planeTrimLocal (packet7C3Parameters D) (planeHalf_pos D) (dirs ℓ) (U ℓ)
          (planeRetainedMomenta (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))))
      else 0)
  else 0

variable (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 0 (dirs ℓ)) (ζ : ℂ)

/-- The labels of the trimmed family: a label with a branch of its trim. -/
abbrev TrimLabel : Type _ := Σ ℓ : I, (trim ℓ).Branch

/-- The trimmed rows: the plane trim of the measure with the outgoing normalization. -/
@[expose] noncomputable def trimRows (x : TrimLabel deg dirs trim) :
    VectorMeasure ((Fin (deg x.1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (ζ⁻¹ ^ (deg x.1 / 2)) • (trim x.1).measure nativePositionTrimGeometryP (U x.1) x.2

/-- The derivative labels of the trimmed rows. -/
@[expose] def trimDirs (x : TrimLabel deg dirs trim) : Fin (deg x.1) → List (Fin 2) :=
  (trim x.1).directions x.2

/-- The label term of the trimmed family summed over the branches of a label is the normalization
times the difference of the label term and its local term. -/
theorem planeLabelTerm_trim_sum (N : ℕ) (ℓ : I) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hneut : PlaneFlavourNeutral D (col ℓ)) [IsFiniteMeasure (U ℓ).variation]
    (hmom : ∀ l l' : Fin (deg ℓ) ⊕ Fin 0,
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) (U ℓ).variation) :
    ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N ⟨ℓ, b⟩ β p =
      ζ⁻¹ ^ (N / 2) * (planeLabelTerm D deg col dirs U N ℓ β p -
        planeLabelLoc D deg col dirs U N ℓ β p) := by
  unfold planeLabelTerm planeLabelLoc
  by_cases h : deg ℓ = N
  · simp only [dif_pos h]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    set e : Fin (deg ℓ) ≃ Fin N := (finCongr h).trans π with he
    have hex (x : Fin (deg ℓ)) : e x = π (Fin.cast h x) := rfl
    by_cases hmatch : ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x
    · have hμ : ∑ k, planeRetainedMomenta (fun x => β (π (Fin.cast h x)))
          (fun x => p (π (Fin.cast h x))) k = 0 :=
        planeRetainedMomenta_sum_eq_zero D (col ℓ) hneut e β p hcons hmatch
      have hfin (b : (trim ℓ).Branch) :
          IsFiniteMeasure ((trim ℓ).measure nativePositionTrimGeometryP (U ℓ) b).variation :=
        planeTrim_measure_isFinite (trim ℓ) (U ℓ) hmom b
      have hleaf (b : (trim ℓ).Branch) :
          planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ)
            (trimRows deg dirs U trim ζ ⟨ℓ, b⟩) (trimDirs deg dirs trim ⟨ℓ, b⟩)
            (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))) =
          ζ⁻¹ ^ (deg ℓ / 2) * planeLeafSymbolTerm (r := 0) (f := fun _ => deg ℓ)
            (src := fun _ => 0) (v := 0) (packet7C3Parameters D) (planeHalf_pos D)
            ((trim ℓ).measure nativePositionTrimGeometryP (U ℓ) b) ((trim ℓ).directions b)
            (planeRetainedMomenta (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x)))) := by
        unfold planeColourLeaf
        rw [if_pos hmatch]
        unfold planeLatticeLeaf trimRows trimDirs
        haveI := hfin b
        exact planeLeafSymbolTerm_smul (packet7C3Parameters D) (planeHalf_pos D) _ _ _ _
      simp only [hleaf]
      have hsum := planeTrim_leafSum (packet7C3Parameters D) (planeHalf_pos D) (trim ℓ) (U ℓ) hmom
        (planeRetainedMomenta (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x)))) hμ
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, if_pos hmatch]
      have hz : ζ⁻¹ ^ (deg ℓ / 2) = ζ⁻¹ ^ (N / 2) := by rw [h]
      simp only [planeColourLeaf, planeLatticeLeaf, planeRetainedMomenta, if_pos hmatch, hz]
      ring
    · simp only [planeColourLeaf, if_neg hmatch]
      simp
  · simp [h]

theorem planeTrimLocal_zero (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) {f : ℕ}
    (dirs : Fin f → List (Fin 2)) (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeTrimLocal P hs dirs (0 : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) μ = 0 := by
  unfold planeTrimLocal planeFirstMoment
  simp

theorem planeLabelTerm_of_zero (N : ℕ) (ℓ : I) (hU : U ℓ = 0) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) : planeLabelTerm D deg col dirs U N ℓ β p = 0 := by
  unfold planeLabelTerm
  split_ifs with h
  · refine Finset.sum_eq_zero fun π _ => ?_
    rw [hU, planeColourLeaf_zero, mul_zero]
  · rfl

theorem planeLabelLoc_of_zero (N : ℕ) (ℓ : I) (hU : U ℓ = 0) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) : planeLabelLoc D deg col dirs U N ℓ β p = 0 := by
  unfold planeLabelLoc
  split_ifs with h
  · refine Finset.sum_eq_zero fun π _ => ?_
    rw [hU, planeTrimLocal_zero]
    simp
  · rfl

/-- The same identity for a label that is flavour neutral or zero. -/
theorem planeLabelTerm_trim_sum_of_neutral_or_zero (N : ℕ) (ℓ : I) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hneut : PlaneFlavourNeutral D (col ℓ) ∨ U ℓ = 0) [IsFiniteMeasure (U ℓ).variation]
    (hmom : ∀ l l' : Fin (deg ℓ) ⊕ Fin 0,
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) (U ℓ).variation) :
    ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N ⟨ℓ, b⟩ β p =
      ζ⁻¹ ^ (N / 2) * (planeLabelTerm D deg col dirs U N ℓ β p -
        planeLabelLoc D deg col dirs U N ℓ β p) := by
  rcases hneut with hneut | hU
  · exact planeLabelTerm_trim_sum D deg col dirs U trim ζ N ℓ β p hcons hneut hmom
  · rw [planeLabelTerm_of_zero D deg col dirs U N ℓ hU, planeLabelLoc_of_zero D deg col dirs U N ℓ hU,
      sub_zero, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine planeLabelTerm_of_zero D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N ⟨ℓ, b⟩ ?_ β p
    unfold trimRows
    rw [hU]
    change (ζ⁻¹ ^ (deg ℓ / 2)) • (trim ℓ).measure nativePositionTrimGeometryP 0 b = 0
    rw [NativePositionTrim.measure_zero, smul_zero]

/-- The sum over the trimmed labels: the pre-trim sum minus the local terms, with the outgoing
normalization.  The local terms are summable. -/
theorem planeLabelTrim_hasSum (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) (hζ : ζ ≠ 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ) ∨ U ℓ = 0)
    [hfin : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hmom : ∀ ℓ, ∀ l l' : Fin (deg ℓ) ⊕ Fin 0,
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) (U ℓ).variation)
    {S : ℂ} (hS : HasSum (fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p) S)
    (hsum : Summable (fun x : TrimLabel deg dirs trim =>
      planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p)) :
    Summable (fun ℓ => planeLabelLoc D deg col dirs U N ℓ β p) ∧
      HasSum (fun x : TrimLabel deg dirs trim =>
        planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p)
        (ζ⁻¹ ^ (N / 2) * (S - ∑' ℓ, planeLabelLoc D deg col dirs U N ℓ β p)) := by
  set c : ℂ := ζ⁻¹ ^ (N / 2) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact pow_ne_zero _ (inv_ne_zero hζ)
  have hper (ℓ : I) : ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N ⟨ℓ, b⟩ β p =
      c * (planeLabelTerm D deg col dirs U N ℓ β p - planeLabelLoc D deg col dirs U N ℓ β p) :=
    planeLabelTerm_trim_sum_of_neutral_or_zero D deg col dirs U trim ζ N ℓ β p hcons (hneut ℓ)
      (hmom ℓ)
  have hT := hsum.hasSum.sigma (fun ℓ => (hasSum_fintype _))
  simp only [hper] at hT
  have hLoc : HasSum (fun ℓ => planeLabelLoc D deg col dirs U N ℓ β p)
      (S - c⁻¹ * ∑' x, planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p) := by
    have h1 := hT.mul_left c⁻¹
    have h2 : (fun ℓ => c⁻¹ * (c * (planeLabelTerm D deg col dirs U N ℓ β p -
        planeLabelLoc D deg col dirs U N ℓ β p))) =
        fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p - planeLabelLoc D deg col dirs U N ℓ β p := by
      funext ℓ; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [h2] at h1
    have h3 := hS.sub h1
    simpa using h3
  refine ⟨hLoc.summable, ?_⟩
  rw [hLoc.tsum_eq]
  convert hsum.hasSum using 1
  have hcc : c * (c⁻¹ * ∑' x, planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p) =
      ∑' x, planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p := mul_inv_cancel_left₀ hc0 _
  linear_combination hcc

end label

end TiltedIsing.Impl.Reference.Packet7R1
end
