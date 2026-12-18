-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreePinned
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortRateAdapter
import Mathlib.Tactic

/-! # Assembly of selected-member short fibre prices into the named input -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology Matrix

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

/-- The selected-member physical row constructor used by the short-input assembly. -/
@[expose] noncomputable def uvSectionS8ShortInputRows
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) : UVSectionS8PhysicalRows P Γ[d.T] := by
  exact uvSectionS8JointMemberRowsOfDatum d
    (Classical.decPred (fun p => UVSectionKeep F d.T 0 p))

/-- The finite chart mass of component zero on the physical selected-member rows. -/
@[expose] noncomputable def uvSectionS8ShortComponentMass
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[d.T])) : ℝ :=
  ∑ p ∈ I, finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) p.2 *
    ‖uvSectionS8Component (uvSectionS8ShortInputRows d) 0 t p.1 p.2‖

private theorem uvSectionS8ChartWeight_nonneg_of_even
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ)
    (j : FiniteVolumeJetIndex Γ[d.T]) (he : Even (j.1 + 2)) :
    0 ≤ finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j := by
  unfold finiteVolumeJetChartWeight
  have hrho : 0 ≤ ρ ^ (j.1 + 2) := he.pow_nonneg ρ
  have hs : 0 < s.val / 2 := half_pos s.property
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg hrho (by positivity)
    · positivity
  · apply mul_nonneg
    · positivity
    · exact Real.exp_nonneg _

private theorem uvPermSign_complex_norm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ‖(σ.sign : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast Equiv.Perm.sign_abs σ

private theorem uvPermSign_sum_norm_le {α : Type*} [Fintype α]
    (f : Equiv.Perm α → ℂ) :
    ‖∑ σ : Equiv.Perm α, (σ.sign : ℂ) * f σ‖ ≤
      ∑ σ : Equiv.Perm α, ‖f σ‖ := by
  calc
    ‖∑ σ : Equiv.Perm α, (σ.sign : ℂ) * f σ‖ ≤
        ∑ σ : Equiv.Perm α, ‖(σ.sign : ℂ) * f σ‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm α, ‖f σ‖ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [norm_mul, uvPermSign_complex_norm, one_mul]

private theorem uvMaskedHistory_sum_norm_le {α : Type*} [Fintype α]
    (endpoint : α → Prop) (short : α → Bool) (f : α → ℂ) :
    ‖∑ h, if endpoint h then if short h then f h else 0 else 0‖ ≤
      ∑ h, if endpoint h then if short h then ‖f h‖ else 0 else 0 := by
  calc
    ‖∑ h, if endpoint h then if short h then f h else 0 else 0‖ ≤
        ∑ h, ‖if endpoint h then if short h then f h else 0 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ h, if endpoint h then if short h then ‖f h‖ else 0 else 0 := by
      apply Finset.sum_le_sum
      intro h hh
      by_cases he : endpoint h
      · by_cases hs : short h
        · simp [he, hs]
        · simp [he, hs]
      · simp [he]

private theorem uvWeightedMaskedHistory_eq_good {α : Type*} [Fintype α]
    (w : ℝ) (endpoint degree : α → Prop) (short : α → Bool) (f : α → ℝ)
    (hzero : ∀ x, ¬ degree x → f x = 0) :
    w * (∑ x, if endpoint x then if short x then f x else 0 else 0) =
      ∑ x, if endpoint x ∧ short x = true ∧ degree x then w * f x else 0 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : endpoint x
  · by_cases hs : short x = true
    · by_cases hd : degree x
      · simp [he, hs, hd]
      · simp [he, hs, hd, hzero x hd]
    · simp [he, hs]
  · simp [he]

private theorem uvFinset_sum_if_mul {α : Type*} [Fintype α]
    (w : ℝ) (p : α → Prop) (dp : DecidablePred p) (f : α → ℝ) :
    (∑ x, if p x then w * f x else 0) = w * (∑ x, if p x then f x else 0) := by
  letI : DecidablePred p := dp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : p x <;> simp [hp]

private def uvSectionS8ShortHistoryEndpointMask
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) {k : ℕ}
    (h : UVNativeFieldHistory d.T k) : Prop :=
  ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)

private noncomputable def uvSectionS8ShortHistoryLengthMask
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {k : ℕ}
    {j : FiniteVolumeJetIndex Γ[d.T]} (σ : Equiv.Perm (Fin (j.1 + 2)))
    (h : UVNativeFieldHistory d.T k) : Bool :=
  (uvSectionFieldLength F d.hT 0 σ h).any
    (fun L => decide (L < vacuumTreeSystole d.T / 4))

private theorem uvSectionS8ShortGoodHistory_sum_le_tupleSum
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T]) (he : Even (j.1 + 2))
    (σ : Equiv.Perm (Fin (j.1 + 2))) :
    ∑ h : UVNativeFieldHistory d.T k,
      (if (∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          (uvSectionFieldLength F d.hT 0 σ h).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) ∧
          (physicalT3OuterEmittedDegree h.val = j.1 + 2) then
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          ‖uvSectionS8ShortHistoryChanges d t j h σ‖
      else 0) ≤
    ∑ z : UVSmallTupleCarrier F d.T k,
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        if (∀ v, (uvSmallTupleToField z).val.1 v ∈
            uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
            (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
              (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
          ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖
        else 0 := by
  classical
  let Hist := UVNativeFieldHistory d.T k
  let endpoint (h : Hist) :=
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let short (h : Hist) := (uvSectionFieldLength F d.hT 0 σ h).any
    (fun L => decide (L < vacuumTreeSystole d.T / 4))
  let degree (h : Hist) := physicalT3OuterEmittedDegree h.val = j.1 + 2
  let good (h : Hist) := endpoint h ∧ short h = true ∧ degree h
  let covered (h : Hist) (hh : good h) :
      ∃ z : UVSmallTupleCarrier F d.T k, uvSmallTupleToField z = h := by
    obtain ⟨z, hz, _⟩ := uvSectionS8_shortHistory_carrier_of_member d k j σ h
      hh.2.2 hh.2.1
    exact ⟨z, hz⟩
  let pick (h : Hist) (hh : good h) : UVSmallTupleCarrier F d.T k :=
    Classical.choose (show ∃ z : UVSmallTupleCarrier F d.T k,
      uvSmallTupleToField z = h from covered h hh)
  have pick_spec (h : Hist) (hh : good h) : uvSmallTupleToField (pick h hh) = h :=
    Classical.choose_spec (show ∃ z : UVSmallTupleCarrier F d.T k,
      uvSmallTupleToField z = h from covered h hh)
  let toTuple (h : Hist) : Option (UVSmallTupleCarrier F d.T k) :=
    if hh : good h then some (pick h hh) else none
  let tupleTerm (z : UVSmallTupleCarrier F d.T k) : ℝ :=
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
      if (∀ v, (uvSmallTupleToField z).val.1 v ∈
          uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
        ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖
      else 0
  let optionTerm : Option (UVSmallTupleCarrier F d.T k) → ℝ
    | none => 0
    | some z => tupleTerm z
  have hcoverage (h : Hist) (hh : good h) :
      uvSectionS8ShortHistoryChanges d t j h σ =
        uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField (pick h hh)) σ := by
    exact congrArg (fun h' : Hist => uvSectionS8ShortHistoryChanges d t j h' σ)
      (pick_spec h hh).symm
  have hmapInjective : Set.InjOn toTuple
      ((Finset.univ.filter fun h : Hist => good h : Finset Hist) : Set Hist) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hg₁ := (Finset.mem_filter.mp hh₁).2
    have hg₂ := (Finset.mem_filter.mp hh₂).2
    have heq' : pick h₁ hg₁ = pick h₂ hg₂ := by
      simpa [toTuple, hg₁, hg₂] using heq
    exact (pick_spec h₁ hg₁).symm.trans
      ((congrArg uvSmallTupleToField heq').trans (pick_spec h₂ hg₂))
  let S := Finset.univ.filter (fun h : Hist => good h)
  have hpres (h : Hist) (hh : h ∈ S) :
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        ‖uvSectionS8ShortHistoryChanges d t j h σ‖ = optionTerm (toTuple h) := by
    have hg := (Finset.mem_filter.mp hh).2
    have he : endpoint (uvSmallTupleToField (pick h hg)) := by
      rw [pick_spec h hg]
      exact hg.1
    have hs : short (uvSmallTupleToField (pick h hg)) = true := by
      rw [pick_spec h hg]
      exact hg.2.1
    rw [hcoverage h hg]
    rw [show toTuple h = some (pick h hg) by simp [toTuple, hg]]
    have hmask : endpoint (uvSmallTupleToField (pick h hg)) ∧
        short (uvSmallTupleToField (pick h hg)) := ⟨he, hs⟩
    simp only [optionTerm]
    change finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField (pick h hg)) σ‖ =
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        if endpoint (uvSmallTupleToField (pick h hg)) ∧
          short (uvSmallTupleToField (pick h hg)) then
          ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField (pick h hg)) σ‖
        else 0
    rw [if_pos hmask]
  have himage :
      (∑ h ∈ S, finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          ‖uvSectionS8ShortHistoryChanges d t j h σ‖) =
        ∑ z ∈ S.image toTuple, optionTerm z := by
    rw [Finset.sum_image (f := optionTerm) hmapInjective]
    apply Finset.sum_congr rfl
    intro h hh
    exact hpres h hh
  have hnonneg (z : Option (UVSmallTupleCarrier F d.T k)) : 0 ≤ optionTerm z := by
    cases z with
    | none => simp [optionTerm]
    | some z =>
        simp only [optionTerm, tupleTerm]
        split_ifs
        · exact mul_nonneg (uvSectionS8ChartWeight_nonneg_of_even d κ ρ j he)
            (norm_nonneg _)
        · simp
  have hsubset :
      (∑ z ∈ S.image toTuple, optionTerm z) ≤
        ∑ z ∈ Finset.univ, optionTerm z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro z hz hz'
    exact hnonneg z
  have huniv :
      (∑ z : Option (UVSmallTupleCarrier F d.T k), optionTerm z) =
        ∑ z : UVSmallTupleCarrier F d.T k, tupleTerm z := by
    simp [optionTerm]
  have hfiltered :
      (∑ h : Hist, (if good h then
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0)) ≤
        ∑ z : UVSmallTupleCarrier F d.T k, tupleTerm z := by
    have hsumIf :
        (∑ h : Hist, if good h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) =
        ∑ h ∈ S, finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          ‖uvSectionS8ShortHistoryChanges d t j h σ‖ := by
      simp [S, Finset.sum_filter]
    rw [hsumIf]
    rw [himage]
    exact hsubset.trans_eq huniv
  have hsumEq :
      (∑ h : Hist, if endpoint h ∧ short h = true ∧ degree h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) =
        ∑ h : Hist, if good h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    by_cases he : endpoint h
    · by_cases hs : short h = true
      · by_cases hd : degree h
        · simp [good, endpoint, short, degree, he, hs, hd]
        · simp [good, endpoint, short, degree, he, hs, hd]
      · simp [good, endpoint, short, degree, he, hs]
    · simp [good, endpoint, short, degree, he]
  calc
    _ = ∑ h : Hist, if good h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 := hsumEq
    _ ≤ ∑ z : UVSmallTupleCarrier F d.T k, tupleTerm z := hfiltered

@[irreducible] private noncomputable def uvSectionS8ShortHistoryNormSum
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) : ℝ :=
  finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
    (∑ h : UVNativeFieldHistory d.T k,
      if ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t) then
        if (uvSectionFieldLength F d.hT 0 σ h).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
          ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
      else 0)

@[irreducible] private noncomputable def uvSectionS8ShortTupleChartMass
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) : ℝ :=
  ∑ z : UVSmallTupleCarrier F d.T k,
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
      if (∀ v, (uvSmallTupleToField z).val.1 v ∈
          uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
        ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖ else 0

private theorem uvSectionS8ShortHistoryNormSum_eq_masked
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) :
    uvSectionS8ShortHistoryNormSum d κ ρ t k j σ =
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        (∑ h : UVNativeFieldHistory d.T k,
          if ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t) then
            if (uvSectionFieldLength F d.hT 0 σ h).any
                (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
              ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
          else 0) := by
  unfold uvSectionS8ShortHistoryNormSum
  rfl

private theorem uvSectionS8ShortTupleChartMass_eq_sum
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) :
    uvSectionS8ShortTupleChartMass d κ ρ t k j σ =
      ∑ z : UVSmallTupleCarrier F d.T k,
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          if (∀ v, (uvSmallTupleToField z).val.1 v ∈
              uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
              (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
                (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
            ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖ else 0 := by
  unfold uvSectionS8ShortTupleChartMass
  rfl

private theorem uvSectionS8ShortHistory_normSum_le_tupleChartSum
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T]) (he : Even (j.1 + 2))
    (σ : Equiv.Perm (Fin (j.1 + 2))) :
    uvSectionS8ShortHistoryNormSum d κ ρ t k j σ ≤
      uvSectionS8ShortTupleChartMass d κ ρ t k j σ := by
  classical
  let endpoint (h : UVNativeFieldHistory d.T k) :=
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let short (h : UVNativeFieldHistory d.T k) : Bool :=
    (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4))
  let degree (h : UVNativeFieldHistory d.T k) :=
    physicalT3OuterEmittedDegree h.val = j.1 + 2
  let good (h : UVNativeFieldHistory d.T k) := endpoint h ∧ short h = true ∧ degree h
  have hgoodSum :
      (∑ h : UVNativeFieldHistory d.T k, if endpoint h then
        if short h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 else 0) =
      ∑ h : UVNativeFieldHistory d.T k, if good h then
        ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    by_cases he : endpoint h
    · by_cases hs : short h = true
      · by_cases hd : degree h
        · simp [good, he, hs, hd]
        · have hzero := uvSectionS8ShortHistoryChanges_eq_zero_of_degree_ne d t j h σ
            (by
              change ¬ physicalT3OuterEmittedDegree h.val = j.1 + 2 at hd
              exact fun heq => hd heq.symm)
          simp [good, he, hs, hd, hzero]
      · simp [good, he, hs]
    · simp [good, he]
  have hfiltered := uvSectionS8ShortGoodHistory_sum_le_tupleSum d κ ρ t k j he σ
  have hrewrite :
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          (∑ h : UVNativeFieldHistory d.T k, if endpoint h then
            if short h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
          else 0) =
        ∑ h : UVNativeFieldHistory d.T k, if good h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 := by
    have hzero : ∀ h : UVNativeFieldHistory d.T k, ¬ degree h →
        ‖uvSectionS8ShortHistoryChanges d t j h σ‖ = 0 := by
      intro h hd
      exact norm_eq_zero.mpr (uvSectionS8ShortHistoryChanges_eq_zero_of_degree_ne d t j h σ
        (by
          change ¬ physicalT3OuterEmittedDegree h.val = j.1 + 2 at hd
          exact fun heq => hd heq.symm))
    have hweight :
        (∑ h : UVNativeFieldHistory d.T k, if good h then
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) =
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
            (∑ h : UVNativeFieldHistory d.T k, if good h then
              ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) := by
      exact uvFinset_sum_if_mul
        (finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j) good inferInstance
        (fun h => ‖uvSectionS8ShortHistoryChanges d t j h σ‖)
    calc
      _ = finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          (∑ h : UVNativeFieldHistory d.T k, if good h then
            ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) :=
              congrArg (fun x : ℝ => finiteVolumeJetChartWeight Γ[d.T] κ ρ
                (s.val / 2) j * x) hgoodSum
      _ = ∑ h : UVNativeFieldHistory d.T k, if good h then
            finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
              ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 := hweight.symm
  calc
    uvSectionS8ShortHistoryNormSum d κ ρ t k j σ =
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          (∑ h : UVNativeFieldHistory d.T k, if endpoint h then
            if short h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
          else 0) := uvSectionS8ShortHistoryNormSum_eq_masked d κ ρ t k j σ
    _ ≤ uvSectionS8ShortTupleChartMass d κ ρ t k j σ := by
      rw [hrewrite]
      calc
        _ ≤ ∑ z : UVSmallTupleCarrier F d.T k,
            finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
              if (∀ v, (uvSmallTupleToField z).val.1 v ∈
                  uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
                  (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
                    (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
                ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖ else 0 := hfiltered
        _ = uvSectionS8ShortTupleChartMass d κ ρ t k j σ :=
          (uvSectionS8ShortTupleChartMass_eq_sum d κ ρ t k j σ).symm

private theorem uvSectionS8ShortJointRow_norm_le_historyNorm
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    ‖uvSectionS8JointMemberRowsAt d t (k + 1) j 0‖ ≤
      ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
        ∑ h : UVNativeFieldHistory d.T k,
          if (∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) then
            if (uvSectionFieldLength F d.hT 0 σ h).any
                (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true then
              ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
          else 0 := by
  classical
  let endpoint (h : UVNativeFieldHistory d.T k) :=
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let short (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T k) :=
    (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4))
  let rowInner (σ : Equiv.Perm (Fin (j.1 + 2))) : ℂ :=
    ∑ h : UVNativeFieldHistory d.T k, if endpoint h then
      if short σ h then uvSectionS8ShortHistoryChanges d t j h σ else 0 else 0
  have hExpand := uvSectionS8JointMemberRowsAt_short_eq_historySum d t j k
  have hExpandMasked : uvSectionS8JointMemberRowsAt d t (k + 1) j 0 =
      ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) * rowInner σ := by
    rw [hExpand]
  have houter :
      ‖∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) * rowInner σ‖ ≤
        ∑ σ : Equiv.Perm (Fin (j.1 + 2)), ‖rowInner σ‖ := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
          ‖(σ.sign : ℂ) * rowInner σ‖ := norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin (j.1 + 2)), ‖rowInner σ‖ := by
        apply Finset.sum_congr rfl
        intro σ hσ
        calc
          ‖(σ.sign : ℂ) * rowInner σ‖ =
              ‖(σ.sign : ℂ)‖ * ‖rowInner σ‖ := norm_mul _ _
          _ = 1 * ‖rowInner σ‖ := by
            exact congrArg (fun x : ℝ => x * ‖rowInner σ‖)
              (uvPermSign_complex_norm σ)
          _ = ‖rowInner σ‖ := one_mul _
  calc
    _ = ‖∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) * rowInner σ‖ := by
      exact congrArg norm hExpandMasked
    _ ≤ ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
        ‖∑ h : UVNativeFieldHistory d.T k, if endpoint h then
          if short σ h then uvSectionS8ShortHistoryChanges d t j h σ else 0 else 0‖ := by
      simpa only [rowInner] using houter
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ hσ
      calc
        ‖∑ h : UVNativeFieldHistory d.T k, if endpoint h then
            if short σ h then uvSectionS8ShortHistoryChanges d t j h σ else 0 else 0‖ ≤
          ∑ h : UVNativeFieldHistory d.T k,
            ‖if endpoint h then
              if short σ h then uvSectionS8ShortHistoryChanges d t j h σ else 0 else 0‖ :=
                norm_sum_le _ _
        _ ≤ ∑ h : UVNativeFieldHistory d.T k, if endpoint h then
            if short σ h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0 else 0 := by
          apply Finset.sum_le_sum
          intro h hh
          by_cases he : endpoint h
          · by_cases hs : short σ h
            · simp [he, hs]
            · simp [he, hs]
          · simp [he]

private theorem uvSectionS8ShortRow_le_tupleChartMass
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k n : ℕ) (a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T]))
    (he : Even (n + 2))
    :
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n, a⟩ *
        ‖uvSectionS8JointMemberRowsAt d t (k + 1) ⟨n, a⟩ 0‖ ≤
      ∑ σ : Equiv.Perm (Fin (n + 2)),
        ∑ z : UVSmallTupleCarrier F d.T k,
          finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n, a⟩ *
            if (∀ v, (uvSmallTupleToField z).val.1 v ∈
                uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
                (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
                  (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
              ‖uvSectionS8ShortHistoryChanges d t ⟨n, a⟩ (uvSmallTupleToField z) σ‖
            else 0 := by
  classical
  let j : FiniteVolumeJetIndex Γ[d.T] := ⟨n, a⟩
  let Hist := UVNativeFieldHistory d.T k
  let endpoint (h : Hist) :=
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let short (σ : Equiv.Perm (Fin (n + 2))) (h : Hist) : Bool :=
    (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4))
  let tupleTerm (σ : Equiv.Perm (Fin (n + 2)))
      (z : UVSmallTupleCarrier F d.T k) : ℝ :=
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n, a⟩ *
      if (∀ v, (uvSmallTupleToField z).val.1 v ∈
          uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
        ‖uvSectionS8ShortHistoryChanges d t ⟨n, a⟩ (uvSmallTupleToField z) σ‖
      else 0
  have hrow := uvSectionS8ShortJointRow_norm_le_historyNorm d t k j
  have hhistory :
      (∑ σ : Equiv.Perm (Fin (n + 2)),
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
          ∑ h : Hist, if endpoint h then
            if short σ h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
          else 0) ≤
      ∑ σ : Equiv.Perm (Fin (n + 2)),
        ∑ z : UVSmallTupleCarrier F d.T k, tupleTerm σ z := by
    apply Finset.sum_le_sum
    intro σ hσ
    simpa only [uvSectionS8ShortHistoryNormSum_eq_masked,
      uvSectionS8ShortTupleChartMass_eq_sum] using
      (uvSectionS8ShortHistory_normSum_le_tupleChartSum d κ ρ t k j he σ)
  have hw : 0 ≤ finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j :=
    uvSectionS8ChartWeight_nonneg_of_even d κ ρ j he
  have hrowMasked : ‖uvSectionS8JointMemberRowsAt d t (k + 1) j 0‖ ≤
      ∑ σ : Equiv.Perm (Fin (n + 2)),
        ∑ h : Hist, if endpoint h then
          if short σ h then ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0
        else 0 := by
    simpa only [endpoint, short] using hrow
  have hrowWeighted := mul_le_mul_of_nonneg_left hrowMasked hw
  rw [Finset.mul_sum] at hrowWeighted
  have hweighted := hrowWeighted.trans hhistory
  simpa only [tupleTerm, j] using hweighted

private theorem uvFiniteVolumeJetIndex_sum_filter_degree
    {Γ : AddSubgroup Pt} (n : ℕ)
    [Fintype ((Fin (n + 2) → JetLeg) × (Fin (n + 1) → Pt ⧸ Γ))]
    (J : Finset (FiniteVolumeJetIndex Γ)) (f : FiniteVolumeJetIndex Γ → ℝ) :
    ∑ j ∈ J.filter (fun j => j.1 = n), f j =
      ∑ a ∈ Finset.univ.filter
        (fun a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Pt ⧸ Γ) =>
          (⟨n, a⟩ : FiniteVolumeJetIndex Γ) ∈ J), f ⟨n, a⟩ := by
  classical
  let label (j : FiniteVolumeJetIndex Γ)
      (hj : j ∈ J.filter (fun j => j.1 = n)) :
      (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Pt ⧸ Γ) := by
    rcases j with ⟨m, a⟩
    have hm : m = n := (Finset.mem_filter.mp hj).2
    subst m
    exact a
  apply Finset.sum_bij (fun j hj => label j hj)
  · intro j hj
    have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
    have hidx : (⟨n, label j hj⟩ : FiniteVolumeJetIndex Γ) = j := by
      rcases j with ⟨m, a⟩
      have hm : m = n := (Finset.mem_filter.mp hj).2
      subst m
      rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.symm ▸ hjJ⟩
  · intro j hj j' hj' heq
    rcases j with ⟨m, a⟩
    rcases j' with ⟨m', a'⟩
    have hm : m = n := (Finset.mem_filter.mp hj).2
    have hm' : m' = n := (Finset.mem_filter.mp hj').2
    subst m
    subst m'
    have haa : a = a' := by simpa [label] using heq
    subst a'
    rfl
  · intro a ha
    have hmem : (⟨n, a⟩ : FiniteVolumeJetIndex Γ) ∈ J :=
      (Finset.mem_filter.mp ha).2
    refine ⟨⟨n, a⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩
    simp [label]
  · intro j hj
    rcases j with ⟨m, a⟩
    have hm : m = n := (Finset.mem_filter.mp hj).2
    subst m
    rfl

private theorem uvSectionS8ShortChartRows_bound_by_fibre
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (k : ℕ) (z : UVSmallTupleCarrier F d.T k)
    (J : Finset (FiniteVolumeJetIndex Γ[d.T])) :
    ∑ j ∈ J, ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        (if (∀ v, (uvSmallTupleToField z).val.1 v ∈
            uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
            (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
              (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
          ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖
        else 0) ≤ uvSectionS8ShortFibreMass d κ ρ t z := by
  classical
  let n₀ := z.2.val.degree - 2
  let Labels (n : ℕ) := (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T])
  let mask (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2))) : Prop :=
    (∀ v, (uvSmallTupleToField z).val.1 v ∈
      uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
    (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4))
  let row (j : FiniteVolumeJetIndex Γ[d.T]) : ℝ :=
    ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
      finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
        (if mask j σ then
          ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖ else 0)
  have hEven : Even z.2.val.degree := uvSmallTupleToField_degree z ▸
    physicalT3OuterEmittedDegree_even (uvSmallTupleToField z).val
  have hdeg : n₀ + 2 = z.2.val.degree := by
    have htwo : 2 ≤ z.2.val.degree := by
      obtain ⟨m, hm⟩ := hEven
      have hpos := z.2.property
      omega
    dsimp [n₀]
    exact Nat.sub_add_cancel htwo
  have hEvenChart : Even (n₀ + 2) := hdeg ▸ hEven
  have hWeightNonneg (j : FiniteVolumeJetIndex Γ[d.T]) (hj : Even (j.1 + 2)) :
      0 ≤ finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j :=
    uvSectionS8ChartWeight_nonneg_of_even d κ ρ j hj
  have hrowZero (j : FiniteVolumeJetIndex Γ[d.T]) (hne : j.1 ≠ n₀) : row j = 0 := by
    have hdegree : j.1 + 2 ≠ physicalT3OuterEmittedDegree (uvSmallTupleToField z).val := by
      rw [uvSmallTupleToField_degree]
      intro heq
      apply hne
      omega
    unfold row
    apply Finset.sum_eq_zero
    intro σ hσ
    have hz := uvSectionS8ShortHistoryChanges_eq_zero_of_degree_ne d t j
      (uvSmallTupleToField z) σ hdegree
    by_cases hm : mask j σ
    · simp [hm, hz]
    · simp [hm]
  let Jgood := J.filter (fun j => j.1 = n₀)
  let A : Finset (Labels n₀) :=
    Finset.univ.filter (fun a => (⟨n₀, a⟩ : FiniteVolumeJetIndex Γ[d.T]) ∈ J)
  have hfilter : (∑ j ∈ J, row j) = ∑ j ∈ Jgood, row j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    apply hrowZero j
    intro heq
    apply hnot
    exact Finset.mem_filter.mpr ⟨hj, heq⟩
  have hbij :
      (∑ j ∈ Jgood, row j) =
        ∑ a ∈ A, row ⟨n₀, a⟩ := by
    change (∑ j ∈ J.filter (fun j => j.1 = n₀), row j) =
      ∑ a ∈ Finset.univ.filter
        (fun a : Labels n₀ => (⟨n₀, a⟩ : FiniteVolumeJetIndex Γ[d.T]) ∈ J),
        row ⟨n₀, a⟩
    exact uvFiniteVolumeJetIndex_sum_filter_degree n₀ J row
  have hrowNonneg (a : Labels n₀) : 0 ≤ row ⟨n₀, a⟩ := by
    unfold row
    apply Finset.sum_nonneg
    intro σ hσ
    by_cases hm : mask ⟨n₀, a⟩ σ
    · simp only [if_pos hm]
      exact mul_nonneg (hWeightNonneg ⟨n₀, a⟩ hEvenChart) (norm_nonneg _)
    · simp [hm]
  have hsubset :
      (∑ a ∈ A, row ⟨n₀, a⟩) ≤ ∑ a : Labels n₀, row ⟨n₀, a⟩ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    intro a ha _
    exact hrowNonneg a
  have hsumPermutation :
      (∑ a : Labels n₀, row ⟨n₀, a⟩) =
      uvSectionS8ShortFibreMass d κ ρ t z := by
    change (∑ a : Labels n₀, ∑ σ : Equiv.Perm (Fin (n₀ + 2)),
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n₀, a⟩ *
          (if mask ⟨n₀, a⟩ σ then
            ‖uvSectionS8ShortHistoryChanges d t ⟨n₀, a⟩
              (uvSmallTupleToField z) σ‖ else 0)) =
      ∑ σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2)),
        uvSectionS8ShortPermutationMass d κ ρ t z σ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    change (∑ a : Labels n₀,
        finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n₀, a⟩ *
          (if mask ⟨n₀, a⟩ σ then
            ‖uvSectionS8ShortHistoryChanges d t ⟨n₀, a⟩
              (uvSmallTupleToField z) σ‖ else 0)) =
      uvSectionS8ShortPermutationMass d κ ρ t z σ
    unfold uvSectionS8ShortPermutationMass
    rfl
  calc
    _ = ∑ j ∈ J, row j := by rfl
    _ = ∑ j ∈ Jgood, row j := hfilter
    _ = _ := hbij
    _ ≤ _ := hsubset
    _ = _ := hsumPermutation

private theorem uvSectionS8ShortComponentMass_le_shortFibreMass
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[d.T])) :
    uvSectionS8ShortComponentMass d κ ρ t I ≤
      ∑ k ∈ I.image (fun p => p.1 - 1),
        ∑ z : UVSmallTupleCarrier F d.T k, uvSectionS8ShortFibreMass d κ ρ t z := by
  classical
  let rows := uvSectionS8ShortInputRows d
  let good := I.filter (fun p => p.1 ≠ 0 ∧ Even (p.2.1 + 2))
  let chartTerm (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
      (z : UVSmallTupleCarrier F d.T k) (σ : Equiv.Perm (Fin (j.1 + 2))) : ℝ :=
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j *
      (if ((∀ v, (uvSmallTupleToField z).val.1 v ∈
          uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          ((uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)) then
        ‖uvSectionS8ShortHistoryChanges d t j (uvSmallTupleToField z) σ‖ else 0)
  let rowTerm (p : ℕ × FiniteVolumeJetIndex Γ[d.T]) : ℝ :=
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) p.2 *
      ‖uvSectionS8Component rows 0 t p.1 p.2‖
  let fibreRow (p : ℕ × FiniteVolumeJetIndex Γ[d.T]) : ℝ :=
    ∑ σ : Equiv.Perm (Fin (p.2.1 + 2)),
      ∑ z : UVSmallTupleCarrier F d.T (p.1 - 1), chartTerm (p.1 - 1) p.2 z σ
  have hmassEq : uvSectionS8ShortComponentMass d κ ρ t I =
      ∑ p ∈ good, rowTerm p := by
    unfold uvSectionS8ShortComponentMass
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpnot
    have hnot : ¬ (p.1 ≠ 0 ∧ Even (p.2.1 + 2)) := by
      intro h
      exact hpnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    by_cases hp0 : p.1 = 0
    · simp [rowTerm, uvSectionS8Component, hp0]
    · have hodd : ¬ Even (p.2.1 + 2) := fun he => hnot ⟨hp0, he⟩
      simp [rowTerm, uvSectionS8Component, hp0, hodd]
  have hcomponent (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
      (he : Even (j.1 + 2)) :
      uvSectionS8Component rows 0 t (k + 1) j =
        uvSectionS8JointMemberRowsAt d t (k + 1) j 0 := by
    dsimp [rows, uvSectionS8ShortInputRows, uvSectionS8Component]
    simp only [if_pos he]
    rfl
  have hrow (p : ℕ × FiniteVolumeJetIndex Γ[d.T]) (hp : p ∈ good) :
      rowTerm p ≤ fibreRow p := by
    have hp' := (Finset.mem_filter.mp hp).2
    have horderPos : 0 < p.1 := Nat.pos_of_ne_zero hp'.1
    have hdegreeEven : Even (p.2.1 + 2) := hp'.2
    have horder : p.1 - 1 + 1 = p.1 := Nat.sub_add_cancel horderPos
    have hpoint := uvSectionS8ShortRow_le_tupleChartMass d κ ρ t
      (p.1 - 1) p.2.1 p.2.2 hdegreeEven
    have hpoint' := by simpa only [horder] using hpoint
    have hcomp := hcomponent (p.1 - 1) p.2 hdegreeEven
    rw [horder] at hcomp
    dsimp only [rowTerm]
    rw [hcomp]
    change finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) p.2 *
        ‖uvSectionS8JointMemberRowsAt d t p.1 p.2 0‖ ≤
      ∑ σ : Equiv.Perm (Fin (p.2.1 + 2)),
        ∑ z : UVSmallTupleCarrier F d.T (p.1 - 1), chartTerm (p.1 - 1) p.2 z σ
    simpa only [fibreRow, chartTerm] using hpoint'
  have hsumPointwise :
      (∑ p ∈ good, rowTerm p) ≤ ∑ p ∈ good, fibreRow p := by
    apply Finset.sum_le_sum
    intro p hp
    exact hrow p hp
  let orders := I.image (fun p => p.1 - 1)
  have hgroup :
      (∑ p ∈ good, fibreRow p) =
        ∑ k ∈ orders, ∑ p ∈ good.filter (fun p => p.1 - 1 = k), fibreRow p := by
    simpa only [orders] using
      (Finset.sum_fiberwise_of_maps_to
        (fun p hp => Finset.mem_image_of_mem (fun p : ℕ × FiniteVolumeJetIndex Γ[d.T] => p.1 - 1)
          (Finset.mem_filter.mp hp).1)
        fibreRow).symm
  have hfibreNonneg (k : ℕ) (z : UVSmallTupleCarrier F d.T k) :
      0 ≤ uvSectionS8ShortFibreMass d κ ρ t z := by
    have h := uvSectionS8ShortChartRows_bound_by_fibre d κ ρ t k z ∅
    simpa using h
  have hgroupBound (k : ℕ) :
      (∑ p ∈ good.filter (fun p => p.1 - 1 = k), fibreRow p) ≤
        ∑ z : UVSmallTupleCarrier F d.T k, uvSectionS8ShortFibreMass d κ ρ t z := by
    let members := good.filter (fun p => p.1 - 1 = k)
    let charts := members.image Prod.snd
    let chartRow (j : FiniteVolumeJetIndex Γ[d.T]) :=
      ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
        ∑ z : UVSmallTupleCarrier F d.T k, chartTerm k j z σ
    have horder (p : ℕ × FiniteVolumeJetIndex Γ[d.T]) (hp : p ∈ members) :
        p.1 = k + 1 := by
      have hpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have heq := (Finset.mem_filter.mp hp).2
      omega
    have hinj : Set.InjOn Prod.snd (members : Set (ℕ × FiniteVolumeJetIndex Γ[d.T])) := by
      intro p hp p' hp' heq
      have ho := horder p (Finset.mem_coe.mp hp)
      have ho' := horder p' (Finset.mem_coe.mp hp')
      exact Prod.ext (ho.trans ho'.symm) heq
    have himage :
        (∑ p ∈ members, fibreRow p) = ∑ j ∈ charts, chartRow j := by
      calc
        _ = ∑ p ∈ members, chartRow p.2 := by
          apply Finset.sum_congr rfl
          intro p hp
          change p ∈ good.filter (fun p => p.1 - 1 = k) at hp
          have hsub : p.1 - 1 = k := (Finset.mem_filter.mp hp).2
          subst k
          rfl
        _ = ∑ j ∈ charts, chartRow j := by
          dsimp [charts]
          exact (Finset.sum_image (f := chartRow) hinj).symm
    have hswap :
        (∑ j ∈ charts, chartRow j) =
          ∑ z : UVSmallTupleCarrier F d.T k,
            ∑ j ∈ charts, ∑ σ : Equiv.Perm (Fin (j.1 + 2)), chartTerm k j z σ := by
      calc
        _ = ∑ j ∈ charts, ∑ z : UVSmallTupleCarrier F d.T k,
            ∑ σ : Equiv.Perm (Fin (j.1 + 2)), chartTerm k j z σ := by
              apply Finset.sum_congr rfl
              intro j hj
              dsimp [chartRow]
              exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc
      _ = ∑ j ∈ charts, chartRow j := himage
      _ = _ := hswap
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z hz
        exact uvSectionS8ShortChartRows_bound_by_fibre d κ ρ t k z charts
  calc
    uvSectionS8ShortComponentMass d κ ρ t I = ∑ p ∈ good, rowTerm p := hmassEq
    _ ≤ ∑ p ∈ good, fibreRow p := hsumPointwise
    _ = ∑ k ∈ orders, ∑ p ∈ good.filter (fun p => p.1 - 1 = k), fibreRow p := hgroup
    _ ≤ ∑ k ∈ orders, ∑ z : UVSmallTupleCarrier F d.T k,
          uvSectionS8ShortFibreMass d κ ρ t z := by
      apply Finset.sum_le_sum
      intro k hk
      exact hgroupBound k

/-- The tuples that can contribute to a finite chart index set are exactly those at the
corresponding lower connected orders. This accounting proposition records the finite carrier
reindexing from selected physical histories to their small-tuple fibres. -/
@[expose] def UVSectionS8ShortFiniteFibreAccounting
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) : Prop :=
  ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ[d.T]), ∀ t : Window,
    ENNReal.ofReal (uvSectionS8ShortComponentMass d κ ρ t I) ≤
      ∑ k ∈ I.image (fun p => p.1 - 1),
        ∑ z : UVSmallTupleCarrier F d.T k,
          ENNReal.ofReal (uvSectionS8ShortFibreMass d κ ρ t z)

/-- Every selected physical datum satisfies the finite chart accounting proposition. -/
theorem uvSectionS8ShortFiniteFibreAccounting_holds
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) :
    UVSectionS8ShortFiniteFibreAccounting d κ ρ := by
  intro I t
  have hreal := uvSectionS8ShortComponentMass_le_shortFibreMass d κ ρ t I
  have hfibre : ∀ k ∈ I.image (fun p => p.1 - 1),
      ∀ z : UVSmallTupleCarrier F d.T k,
        0 ≤ uvSectionS8ShortFibreMass d κ ρ t z := by
    intro k hk z
    have h := uvSectionS8ShortChartRows_bound_by_fibre d κ ρ t k z ∅
    simpa using h
  have hsum :
      (∑ k ∈ I.image (fun p => p.1 - 1),
        ∑ z : UVSmallTupleCarrier F d.T k,
          ENNReal.ofReal (uvSectionS8ShortFibreMass d κ ρ t z)) =
      ENNReal.ofReal
        (∑ k ∈ I.image (fun p => p.1 - 1),
          ∑ z : UVSmallTupleCarrier F d.T k,
            uvSectionS8ShortFibreMass d κ ρ t z) := by
    calc
      _ = ∑ k ∈ I.image (fun p => p.1 - 1),
            ENNReal.ofReal
              (∑ z : UVSmallTupleCarrier F d.T k,
                uvSectionS8ShortFibreMass d κ ρ t z) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (ENNReal.ofReal_sum_of_nonneg (fun z hz => hfibre k hk z)).symm
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk =>
            Finset.sum_nonneg fun z hz => hfibre k hk z)]
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Assemble the pointwise product-filter fibre price into the short chart input. The
finite-window accounting theorem performs the history-to-tuple reindexing; the strict reserve
in the all-degree price sum absorbs the finitely many fibre errors. The price-sum premise is
the output required from `uvNativeTuple_positiveDegreePinnedMass_le_of_historyPrices`. -/
theorem uvSectionS8ShortInput_of_shortFibrePrice
    (D : ℝ → RGAdmissible (ℝ × ℝ))
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (datum : ∀ β : ℝ, Data β → UVSectionS8PhysicalDatum (D β) P β)
    (κ ρ Cd cd short line plane principal exceptional omission : ℝ)
    (budgets : Fin 6 → ℝ)
    (price : ∀ β : ℝ, (d : Data β) →
      ∀ k, UVSmallTupleCarrier (D β) (datum β d).T k → ℝ≥0∞)
    (hFibre : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      UVSectionS8ShortFibrePrice (datum β d) κ ρ (price β d))
    (hRootedPrice : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      ∑' k : ℕ, ∑' z : UVSmallTupleCarrier (D β) (datum β d).T k,
        price β d k z ≤ ENNReal.ofReal
          ((budgets 0 * coefficientRgMovingScale Cd cd β *
            Real.exp (-short * Real.sqrt ((datum β d).T.scale * (s.val / 2))) / 2)))
    (hρ : 0 < ρ) (hCd : 0 < Cd) (hBudgets0 : 0 < budgets 0)
    (hShortRate : 0 < short) (hLineRate : 0 < line) (hPlaneRate : 0 < plane)
    (hPrincipalRate : 0 < principal) (hExceptionalRate : 0 < exceptional)
    (hOmissionRate : 0 < omission) :
    ShortInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8ShortInputRows (datum β d)) κ ρ Cd cd
      (uvSectionS8CommonRate short line plane principal exceptional omission) (budgets 0) := by
  have hshort : ShortInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8ShortInputRows (datum β d)) κ ρ Cd cd short (budgets 0) := by
    unfold ShortInput Input uvSectionS8MassAt
    filter_upwards [hFibre, hRootedPrice] with β hFibreβ hRootedPriceβ
    intro d I
    let dd := datum β d
    let orders := I.image (fun p => p.1 - 1)
    let count : ℕ := ∑ k ∈ orders, Fintype.card (UVSmallTupleCarrier (D β) dd.T k)
    let target : ℝ := budgets 0 * coefficientRgMovingScale Cd cd β *
      Real.exp (-short * Real.sqrt (dd.T.scale * (s.val / 2)))
    let ε : ℝ := target / (2 * ((count : ℝ) + 1))
    have htarget : 0 < target := by
      dsimp [target]
      unfold coefficientRgMovingScale
      positivity
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    let FibreIndex := Σ k : {k // k ∈ orders}, UVSmallTupleCarrier (D β) dd.T k.1
    have hEvents : ∀ᶠ t : Window in 𝓕, ∀ x : FibreIndex,
        ENNReal.ofReal (uvSectionS8ShortFibreMass dd κ ρ t x.2) ≤
          price β d x.1.1 x.2 + ENNReal.ofReal ε := by
      apply (Filter.eventually_all (ι := FibreIndex)).2
      intro x
      rcases x with ⟨⟨k, hk⟩, z⟩
      exact hFibreβ d k z ε hε
    filter_upwards [hEvents] with t hEvents
    have hnonneg : 0 ≤ uvSectionS8ShortComponentMass dd κ ρ t I := by
      unfold uvSectionS8ShortComponentMass
      apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg
        (le_of_lt (finiteVolumeJetChartWeight_pos _ _ _ _ hρ (half_pos s.property) _))
        (norm_nonneg _)
    have hacc :=
      (uvSectionS8ShortFiniteFibreAccounting_holds (datum β d) κ ρ) I t
    have hfinite :
        (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k,
          ENNReal.ofReal (uvSectionS8ShortFibreMass dd κ ρ t z)) ≤
        (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k, price β d k z) +
          (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k, ENNReal.ofReal ε) := by
      calc
        _ ≤ ∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k,
              (price β d k z + ENNReal.ofReal ε) := by
          apply Finset.sum_le_sum
          intro k hk
          apply Finset.sum_le_sum
          intro z hz
          exact hEvents ⟨⟨k, hk⟩, z⟩
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hpriceFin :
        (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k, price β d k z) ≤
          ∑' k : ℕ, ∑' z : UVSmallTupleCarrier (D β) dd.T k, price β d k z := by
      calc
        _ ≤ ∑' k : ℕ, ∑ z : UVSmallTupleCarrier (D β) dd.T k, price β d k z :=
          ENNReal.sum_le_tsum orders
        _ = _ := by simp only [tsum_fintype]
    have herror :
        (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k,
          ENNReal.ofReal ε) ≤ ENNReal.ofReal (target / 2) := by
      have hsumCast :
          (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k,
            ENNReal.ofReal ε) = ENNReal.ofReal ((count : ℝ) * ε) := by
        calc
          _ = ∑ k ∈ orders,
                ENNReal.ofReal ((Fintype.card (UVSmallTupleCarrier (D β) dd.T k) : ℝ) * ε) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hε.le]
          _ = ENNReal.ofReal
                (∑ k ∈ orders, (Fintype.card (UVSmallTupleCarrier (D β) dd.T k) : ℝ) * ε) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk =>
              mul_nonneg (Nat.cast_nonneg _) hε.le)]
          _ = ENNReal.ofReal ((count : ℝ) * ε) := by
            apply congrArg ENNReal.ofReal
            dsimp [count]
            rw [← Finset.sum_mul]
            rw [Nat.cast_sum]
      rw [hsumCast]
      have hc : (count : ℝ) ≤ (count : ℝ) + 1 := by
        exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
      have hfrac : (count : ℝ) * ε ≤ target / 2 := by
        calc
          (count : ℝ) * ε ≤ ((count : ℝ) + 1) * ε :=
            mul_le_mul_of_nonneg_right hc hε.le
          _ = target / 2 := by dsimp [ε]; field_simp
      exact ENNReal.ofReal_le_ofReal hfrac
    have hroot := hRootedPriceβ d
    have hpriceError :
        (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k, price β d k z) +
          (∑ k ∈ orders, ∑ z : UVSmallTupleCarrier (D β) dd.T k, ENNReal.ofReal ε) ≤
            ENNReal.ofReal target := by
      calc
        _ ≤ ENNReal.ofReal (target / 2) + ENNReal.ofReal (target / 2) :=
          add_le_add (hpriceFin.trans hroot) herror
        _ = ENNReal.ofReal target := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hmass : ENNReal.ofReal (uvSectionS8ShortComponentMass dd κ ρ t I) ≤
        ENNReal.ofReal target := hacc.trans (hfinite.trans hpriceError)
    have hreal : uvSectionS8ShortComponentMass dd κ ρ t I ≤ target :=
      (ENNReal.ofReal_le_ofReal_iff htarget.le).mp hmass
    simpa [target, coefficientRgMovingScale, uvSectionS8ShortComponentMass] using hreal
  exact uvSectionS8ShortInput_of_commonRate P (fun β d => (datum β d).T)
    (fun β d => uvSectionS8ShortInputRows (datum β d))
    κ ρ Cd cd (budgets 0) short line plane principal exceptional omission hShortRate
    (le_of_lt hCd) (le_of_lt hBudgets0) hshort hLineRate hPlaneRate hPrincipalRate
    hExceptionalRate hOmissionRate

/-- Turn the selected-member price certificate into a price family. On the eventual event where
every selected datum has a certificate, choose its witnessed fibre price; outside that event use
the zero function. This keeps the temperature threshold ahead of the member quantifier and lets
the preceding finite-test argument consume the exact rooted total-budget bound. -/
theorem uvSectionS8ShortInput_of_eventualFibreCertificate
    (D : ℝ → RGAdmissible (ℝ × ℝ))
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (datum : ∀ β : ℝ, Data β → UVSectionS8PhysicalDatum (D β) P β)
    (κ ρ Cd cd short line plane principal exceptional omission : ℝ)
    (budgets : Fin 6 → ℝ)
    (hCertificate : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      ∃ price : ∀ k, UVSmallTupleCarrier (D β) (datum β d).T k → ℝ≥0∞,
        UVSectionS8ShortFibrePrice (datum β d) κ ρ price ∧
        (∑' k : ℕ, ∑' z : UVSmallTupleCarrier (D β) (datum β d).T k, price k z) ≤
          ENNReal.ofReal
            ((budgets 0 * coefficientRgMovingScale Cd cd β *
              Real.exp (-short * Real.sqrt ((datum β d).T.scale * (s.val / 2))) / 2)))
    (hρ : 0 < ρ) (hCd : 0 < Cd) (hBudgets0 : 0 < budgets 0)
    (hShortRate : 0 < short) (hLineRate : 0 < line) (hPlaneRate : 0 < plane)
    (hPrincipalRate : 0 < principal) (hExceptionalRate : 0 < exceptional)
    (hOmissionRate : 0 < omission) :
    ShortInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8ShortInputRows (datum β d)) κ ρ Cd cd
      (uvSectionS8CommonRate short line plane principal exceptional omission) (budgets 0) := by
  classical
  let good (β : ℝ) := ∀ d : Data β,
    ∃ price : ∀ k, UVSmallTupleCarrier (D β) (datum β d).T k → ℝ≥0∞,
      UVSectionS8ShortFibrePrice (datum β d) κ ρ price ∧
      (∑' k : ℕ, ∑' z : UVSmallTupleCarrier (D β) (datum β d).T k, price k z) ≤
        ENNReal.ofReal
          ((budgets 0 * coefficientRgMovingScale Cd cd β *
            Real.exp (-short * Real.sqrt ((datum β d).T.scale * (s.val / 2))) / 2))
  let price (β : ℝ) (d : Data β) :
      ∀ k, UVSmallTupleCarrier (D β) (datum β d).T k → ℝ≥0∞ :=
    if hβ : good β then Classical.choose (hβ d) else fun _ _ => 0
  have hFibre : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      UVSectionS8ShortFibrePrice (datum β d) κ ρ (price β d) := by
    filter_upwards [hCertificate] with β hβ d
    have hgood : good β := by simpa only [good] using hβ
    simp only [price, hgood, dite_true]
    exact (Classical.choose_spec (hgood d)).1
  have hRootedPrice : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      (∑' k : ℕ, ∑' z : UVSmallTupleCarrier (D β) (datum β d).T k, price β d k z) ≤
        ENNReal.ofReal
          ((budgets 0 * coefficientRgMovingScale Cd cd β *
            Real.exp (-short * Real.sqrt ((datum β d).T.scale * (s.val / 2))) / 2)) := by
    filter_upwards [hCertificate] with β hβ d
    have hgood : good β := by simpa only [good] using hβ
    simp only [price, hgood, dite_true]
    exact (Classical.choose_spec (hgood d)).2
  exact uvSectionS8ShortInput_of_shortFibrePrice D P datum κ ρ Cd cd short line plane
    principal exceptional omission budgets price hFibre hRootedPrice hρ hCd
    hBudgets0 hShortRate hLineRate hPlaneRate hPrincipalRate hExceptionalRate hOmissionRate

end TiltedIsing.Impl.RG.Packet3
