-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderCovariance
import TiltedIsing.Impl.Sos.AxisQuotientBridge
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Periodicity of the third-stage columns of the encoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the stationary joint law is invariant under reindexing of the
sites) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`], the third-stage columns).  The third-stage data
of a group record at the site `x` (`interfaceGroupThirdStageSet`) are the physical columns `v` of the
vertical defects of the group whose anchor site `v - φ(v)` lies in the planar component of the black
triangle over `x`, as offsets from the column of the reference cube over `x`, with the transition
data of the defect column relative to the height of the reference cube.  This file proves that the
set is invariant under the substitution `x ↦ x + diagProj t` for every physical period `t`: the
column height of a `t`-periodic configuration with fibre ends satisfies
`φ(v + (t₁,t₂)) = φ(v) + t₃` (`columnHeight_add_period`), hence the anchor site of `v + (t₁,t₂)` is
the anchor site of `v` translated by `diagProj t`; the support lift of a defect and its
configuration are periodic; and the transition data are invariant under the common vertical shift
of the column and of the reference height.  Together with `InterfaceJointEncoderCovariance.lean`,
this proves that the whole encoded configuration is invariant under the reindexing by every period
(`interfaceJointEncode_add_period`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open scoped Classical

noncomputable section

/-- The column height of a configuration with `e₃`-fibre ends that is periodic under the cube
vector `t` shifts by `t₃` when the column is moved by `(t₁,t₂)`.  (A public version of the shift
identity `columnHeight_translate` of `Transfer/PhysicalSosSortingCovariance.lean`, in the periodic
form needed here.) -/
theorem columnHeight_add_period (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ) (t : Cube)
    (hper : ∀ c, σ (c + t) = σ c) (v : ℤ × ℤ) :
    TiltedIsing.columnHeight σ (v.1 + t.1, v.2 + t.2.1) = TiltedIsing.columnHeight σ v + t.2.2 := by
  rw [← charge_column_eq_columnHeight σ v, ← charge_column_eq_columnHeight σ (v.1 + t.1, v.2 + t.2.1)]
  have he := charge_shift (fiber 2 σ (v.1, v.2, 0)) (hσ _) t.2.2
  rw [← he]
  congr 1
  funext z
  simp only [fiber, setCubeCoord]
  have e : ((v.1, v.2, z - t.2.2) : Cube) + t = (v.1 + t.1, v.2 + t.2.1, z) := by
    ext <;> simp
  have := hper (v.1, v.2, z - t.2.2)
  rw [e] at this
  exact this

/-- The anchor site of `v + (t₁,t₂)` is the anchor site of `v` translated by `diagProj t`, for the
column heights of a `t`-periodic configuration with fibre ends. -/
theorem interfaceColumnAnchorSite_add_period (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ) (t : Cube)
    (hper : ∀ c, σ (c + t) = σ c) (v : ℤ × ℤ) :
    interfaceColumnAnchorSite (TiltedIsing.columnHeight σ) (v.1 + t.1, v.2 + t.2.1) =
      interfaceColumnAnchorSite (TiltedIsing.columnHeight σ) v + diagProj t := by
  unfold interfaceColumnAnchorSite diagProj
  rw [columnHeight_add_period σ hσ t hper v]
  ext <;> simp <;> ring

/-- The transition data of a binary column are invariant under the common shift of the column and
of the reference height. -/
theorem interfaceColumnTransitionDataOf_shift (f : ℤ → Bool) (h₀ s : ℤ) :
    interfaceColumnTransitionDataOf (fun k => f (k - s)) (h₀ + s) =
      interfaceColumnTransitionDataOf f h₀ := by
  have e1 : ∀ k : ℤ, k + 1 - s = (k - s) + 1 := fun k => by ring
  have hset : {k : ℤ | f (k + 1 - s) ≠ f (k - s)} =
      (fun k => k + s) '' {k : ℤ | f (k + 1) ≠ f k} := by
    ext k
    constructor
    · intro hk
      refine ⟨k - s, ?_, by ring⟩
      simp only [Set.mem_ofPred_eq] at hk ⊢
      rwa [e1] at hk
    · rintro ⟨j, hj, rfl⟩
      simp only [Set.mem_ofPred_eq] at hj ⊢
      have e2 : j + s + 1 - s = j + 1 := by ring
      have e3 : j + s - s = j := by ring
      rwa [e2, e3]
  have hfin : {k : ℤ | f (k + 1 - s) ≠ f (k - s)}.Finite ↔ {k : ℤ | f (k + 1) ≠ f k}.Finite := by
    rw [hset]
    exact Set.finite_image_iff (add_left_injective s).injOn
  have htail : (∀ᶠ k in Filter.atBot, f (k - s) = true) ↔ (∀ᶠ k in Filter.atBot, f k = true) := by
    constructor
    · intro h
      have h' := (Filter.tendsto_atBot_add_const_right Filter.atBot s Filter.tendsto_id).eventually h
      refine h'.mono fun k hk => ?_
      simpa using hk
    · intro h
      exact (Filter.tendsto_atBot_add_const_right Filter.atBot (-s) Filter.tendsto_id).eventually h
        |>.mono fun k hk => by simpa [sub_eq_add_neg] using hk
  unfold interfaceColumnTransitionDataOf
  by_cases hF : {k : ℤ | f (k + 1) ≠ f k}.Finite
  · have hF' : {k : ℤ | (fun k => f (k - s)) (k + 1) ≠ (fun k => f (k - s)) k}.Finite :=
      hfin.2 hF
    simp only [hF, hF', ↓reduceDIte]
    congr 1
    · exact decide_eq_decide.2 htail
    · ext j
      simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k - s, ?_, by ring⟩
        simp only [Set.mem_ofPred_eq] at hk ⊢
        rwa [e1] at hk
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k + s, ?_, by ring⟩
        simp only [Set.mem_ofPred_eq] at hk ⊢
        have e2 : k + s + 1 - s = k + 1 := by ring
        have e3 : k + s - s = k := by ring
        rwa [e2, e3]
  · have hF' : ¬ {k : ℤ | (fun k => f (k - s)) (k + 1) ≠ (fun k => f (k - s)) k}.Finite :=
      fun h => hF (hfin.1 h)
    simp only [hF, hF', ↓reduceDIte]
    congr 1
    exact decide_eq_decide.2 htail

variable {n Θ₁ Θ₂ : ℕ+}

/-- The support lift of a defect is invariant under the planar part of every physical period. -/
theorem mem_axisSupportLift_add_period (S : Set (AxisSquareTorus n Θ₁ Θ₂ 2)) (q : Square)
    (v : ℤ × ℤ) :
    ((v.1 + (physicalPeriods n Θ₁ Θ₂ q).1, v.2 + (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) ∈
        axisSupportLift 2 S ↔ v ∈ axisSupportLift 2 S := by
  unfold axisSupportLift
  simp only [Set.mem_preimage]
  have hτ : (((physicalPeriods n Θ₁ Θ₂ q).1, (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) ∈
      (axisPeriodMap n Θ₁ Θ₂ 2).range :=
    ⟨q, by ext <;> simp [axisPeriodMap, axisProjection, axisPlanePoint]⟩
  have : (QuotientAddGroup.mk ((v.1 + (physicalPeriods n Θ₁ Θ₂ q).1,
      v.2 + (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) : AxisSquareTorus n Θ₁ Θ₂ 2) =
      QuotientAddGroup.mk v := by
    have h0 : (QuotientAddGroup.mk (((physicalPeriods n Θ₁ Θ₂ q).1,
        (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) : AxisSquareTorus n Θ₁ Θ₂ 2) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 hτ
    have h1 : ((v.1 + (physicalPeriods n Θ₁ Θ₂ q).1,
      v.2 + (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) =
      v + (((physicalPeriods n Θ₁ Θ₂ q).1, (physicalPeriods n Θ₁ Θ₂ q).2.1) : ℤ × ℤ) := rfl
    rw [h1, QuotientAddGroup.mk_add, h0, add_zero]
  rw [this]

/-- A defect configuration is periodic under every physical period. -/
theorem axisTorusDefect_configuration_periodic {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) (q : Square) (c : Cube) :
    d.configuration (c + physicalPeriods n Θ₁ Θ₂ q) = d.configuration c :=
  tiltedConfigs_periodic_physicalPeriod d.periodicBubbleFree.choose_spec.1 q c

/-- **The third-stage columns of a group record are invariant under the reindexing by a period**:
`interfaceGroupThirdStageSet` does not change under `x ↦ x + diagProj t`, `t = physicalPeriods q`. -/
theorem interfaceGroupThirdStageSet_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (q : Square) (x : ℤ × ℤ) :
    interfaceGroupThirdStageSet enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) =
      interfaceGroupThirdStageSet enl G x := by
  set t := physicalPeriods n Θ₁ Θ₂ q with ht
  have hγ : diagProj t ∈ diagonalLattice n Θ₁ Θ₂ := diagProj_physicalPeriods_mem q
  have hends : HasFiberEnds 2 (interfaceReferenceSurface M).1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (interfaceReferenceSurface M).2.choose_spec 2
  have hper : ∀ c, (interfaceReferenceSurface M).1 (c + t) = (interfaceReferenceSurface M).1 c :=
    interfaceReference_periodic M q
  have hrc := interfaceReferenceCube_add_period M q x
  rw [← ht] at hrc
  -- the planar component moves with the period
  have hcomp : ∀ w : HexCoord,
      blackVertex (w + diagProj t) ∈ planarComponent (diagonalLattice n Θ₁ Θ₂)
        (interfaceGroupTriangles enl G) (blackVertex (x + diagProj t)) ↔
      blackVertex w ∈ planarComponent (diagonalLattice n Θ₁ Θ₂)
        (interfaceGroupTriangles enl G) (blackVertex x) := by
    intro w
    rw [blackVertex_add_eq_translateHex, blackVertex_add_eq_translateHex,
      planarComponent_translate _ hγ]
    exact (interfaceTranslateHex_injective (diagProj t)).mem_set_image
  have hdef : ∀ (a : InterfaceAtomOf M) (d : AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface)
      (v : ℤ × ℤ),
      interfaceColumnTransitionDataOf
        (fun k => d.configuration (v.1 + t.1, v.2 + t.2.1, k))
        ((referenceCube (interfaceReferenceSurface M).1 x).2.2 + t.2.2) =
      interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
        (referenceCube (interfaceReferenceSurface M).1 x).2.2 := by
    intro a d v
    rw [← interfaceColumnTransitionDataOf_shift
      (fun k => d.configuration (v.1, v.2, k)) _ t.2.2]
    congr 1
    funext k
    have e : ((v.1, v.2, k - t.2.2) : Cube) + t = (v.1 + t.1, v.2 + t.2.1, k) := by
      ext <;> simp
    have := axisTorusDefect_configuration_periodic d q (v.1, v.2, k - t.2.2)
    rw [← ht, e] at this
    exact this
  have key : ∀ (a : InterfaceAtomOf M)
      (d : AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface) (v : ℤ × ℤ)
      (p : (ℤ × ℤ) × InterfaceColumnTransitionData),
      ((v.1 + t.1, v.2 + t.2.1) ∈ axisSupportLift 2 d.support ∧
        blackVertex (interfaceColumnAnchorSite
          (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) (v.1 + t.1, v.2 + t.2.1)) ∈
          planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G)
            (blackVertex (x + diagProj t)) ∧
        p = ((v.1 + t.1, v.2 + t.2.1) -
              ((referenceCube (interfaceReferenceSurface M).1 (x + diagProj t)).1,
               (referenceCube (interfaceReferenceSurface M).1 (x + diagProj t)).2.1),
            interfaceColumnTransitionDataOf
              (fun k => d.configuration (v.1 + t.1, v.2 + t.2.1, k))
              (referenceCube (interfaceReferenceSurface M).1 (x + diagProj t)).2.2)) ↔
      (v ∈ axisSupportLift 2 d.support ∧
        blackVertex (interfaceColumnAnchorSite
          (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) v) ∈
          planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G)
            (blackVertex x) ∧
        p = (v - ((referenceCube (interfaceReferenceSurface M).1 x).1,
               (referenceCube (interfaceReferenceSurface M).1 x).2.1),
            interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
              (referenceCube (interfaceReferenceSurface M).1 x).2.2)) := by
    intro a d v p
    rw [mem_axisSupportLift_add_period d.support q v,
      interfaceColumnAnchorSite_add_period _ hends t hper v, hcomp, hrc]
    have hA : (v.1 + t.1, v.2 + t.2.1) -
        ((referenceCube (interfaceReferenceSurface M).1 x + t).1,
          (referenceCube (interfaceReferenceSurface M).1 x + t).2.1) =
        v - ((referenceCube (interfaceReferenceSurface M).1 x).1,
          (referenceCube (interfaceReferenceSurface M).1 x).2.1) := by
      ext <;> simp
    have hB := hdef a d v
    rw [hA]
    simp only [Prod.snd_add]
    rw [hB]
  ext p
  simp only [interfaceGroupThirdStageSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, d, hd, v', h⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℤ × ℤ, v' = (v.1 + t.1, v.2 + t.2.1) :=
      ⟨(v'.1 - t.1, v'.2 - t.2.1), by ext <;> simp⟩
    exact ⟨a, ha, d, hd, v, (key a d v p).1 h⟩
  · rintro ⟨a, ha, d, hd, v, h⟩
    exact ⟨a, ha, d, hd, (v.1 + t.1, v.2 + t.2.1), (key a d v p).2 h⟩

/-! ## Statement

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (reindexing of sites) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (third-stage columns).  Lean:
`interfaceJointEncode_shift_period`: for every perturbation `U`, `β`, tiling `M`, complete history `X`
and every physical period `t = physicalPeriods n Θ₁ Θ₂ q`, `interfaceJointLimitShift (diagProj t)` fixes
`interfaceJointEncode U β M X`.  No premises.  This is invariance under the period lattice only, NOT
stationarity under all `v ∈ ℤ²`. -/

theorem interfaceGroupDatum_thirdStage_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (q : Square) (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q))).thirdStageColumns =
      (interfaceGroupDatum enl G x).thirdStageColumns := by
  unfold interfaceGroupDatum
  dsimp only
  rw [interfaceGroupThirdStageSet_add_period enl G q x]

/-- **The whole record of a group is invariant under the reindexing by a period.** -/
theorem interfaceGroupDatum_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (q : Square) (x : ℤ × ℤ) :
    interfaceGroupDatum enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) =
      interfaceGroupDatum enl G x := by
  have h1 := interfaceGroupDatum_pattern_add_period enl G (diagProj_physicalPeriods_mem q) x
  have h2 := interfaceGroupDatum_firstStage_add_period enl G q x
  have h3 := interfaceGroupDatum_secondStage_add_period enl G q x
  have h4 := interfaceGroupDatum_thirdStage_add_period enl G q x
  have h5 := interfaceGroupDatum_excess_add_period enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) x
  cases hA : interfaceGroupDatum enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) with
  | mk a b c d e =>
    cases hB : interfaceGroupDatum enl G x with
    | mk a' b' c' d' e' =>
      rw [hA, hB] at h1 h2 h3 h4 h5
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      rfl

/-- **The surface datum is invariant under the reindexing by a period.** -/
theorem interfaceSurfaceDatum_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (O : Finset (InterfaceGroupOf M)) (q : Square) (x : ℤ × ℤ) :
    interfaceSurfaceDatum enl O (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) =
      interfaceSurfaceDatum enl O x := by
  have hγ := diagProj_physicalPeriods_mem (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q
  unfold interfaceSurfaceDatum
  have hf : O.filter (fun G => InterfaceGroupMeets enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q))) =
      O.filter (fun G => InterfaceGroupMeets enl G x) :=
    Finset.filter_congr fun G _ => interfaceGroupMeets_add_period enl G hγ x
  rw [hf]
  refine if_congr ?_ ?_ rfl
  · exact forall₂_congr fun G _ => interfaceGroupPlanarAt_add_period enl G hγ x
  · congr 1
    exact Finset.image_congr fun G _ => interfaceGroupDatum_add_period enl G q x

/-- **The encoded configuration is invariant under the reindexing by every physical period**: the
joint law lives on the quotient of the plane by the period lattice (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: stationarity under reindexing of sites). -/
theorem interfaceJointEncode_shift_period {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) (q : Square) :
    interfaceJointLimitShift (diagProj (physicalPeriods n Θ₁ Θ₂ q))
      (interfaceJointEncode U β M X) = interfaceJointEncode U β M X := by
  unfold interfaceJointLimitShift interfaceJointEncode
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · exact interfaceSurfaceDatum_add_period _ _ q x
  · exact interfaceJointBaseField_add_period M (diagProj_physicalPeriods_mem q) x

end

end TiltedIsing.Impl.Transfer

end
