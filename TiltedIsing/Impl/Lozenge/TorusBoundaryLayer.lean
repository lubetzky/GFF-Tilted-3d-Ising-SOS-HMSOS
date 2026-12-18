-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBall

/-!
# Boundary layers in the flat torus

Inner cores and outer neighborhoods use the complete periodic covering-plane
lift. Thus their definitions are the flat quotient metric definitions even for
noncontractible regions. Source: §3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- Points of a flat region at distance at least `t` from its complement,
§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
noncomputable def flatTorusInnerCore (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (t : ℝ) : Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  orthonormalTorusRegion n Θ₁ Θ₂ (innerCore (orthonormalTorusLift n Θ₁ Θ₂ A) t)

/-- The open flat `t`-neighborhood, including its empty value at `t = 0`,
consistent with the planar `Metric.thickening` convention. -/
noncomputable def flatTorusThickening (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (t : ℝ) : Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  orthonormalTorusRegion n Θ₁ Θ₂ (thickening t (orthonormalTorusLift n Θ₁ Θ₂ A))

theorem orthonormalTorusLift_eq_preimage (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    orthonormalTorusLift n Θ₁ Θ₂ A = orthonormalTorusProjection n Θ₁ Θ₂ ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change orthonormalTorusProjection n Θ₁ Θ₂ (diagonalEuclideanEquiv p) ∈ A
    rwa [orthonormalTorusProjection_diagonalEuclidean]
  · intro hx
    refine ⟨diagonalEuclideanEquiv.symm x,?_,diagonalEuclideanEquiv.apply_symm_apply x⟩
    have he := orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂
      (diagonalEuclideanEquiv.symm x)
    rw [diagonalEuclideanEquiv.apply_symm_apply] at he
    change flatTorusProjection n Θ₁ Θ₂ (diagonalEuclideanEquiv.symm x) ∈ A
    rwa [← he]

theorem orthonormalTorusRegion_lift (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    orthonormalTorusRegion n Θ₁ Θ₂ (orthonormalTorusLift n Θ₁ Θ₂ A) = A := by
  rw [orthonormalTorusRegion_eq_image,orthonormalTorusLift_eq_preimage]
  apply Set.image_preimage_eq
  intro x
  obtain ⟨p,hp⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨diagonalEuclideanEquiv p,?_⟩
  rw [orthonormalTorusProjection_diagonalEuclidean]
  exact hp

theorem orthonormalTorusRegion_mono (n Θ₁ Θ₂ : ℕ+)
    {A B : Set GeometryPlane} (h : A ⊆ B) :
    orthonormalTorusRegion n Θ₁ Θ₂ A ⊆ orthonormalTorusRegion n Θ₁ Θ₂ B := by
  rw [orthonormalTorusRegion_eq_image,orthonormalTorusRegion_eq_image]
  exact Set.image_mono h

theorem flatTorusArea_mono (n Θ₁ Θ₂ : ℕ+)
    {A B : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (h : A ⊆ B) :
    flatTorusArea n Θ₁ Θ₂ A ≤ flatTorusArea n Θ₁ Θ₂ B := by
  unfold flatTorusArea diagonalArea
  exact mul_le_mul_right (measure_mono (Set.inter_subset_inter_right _
    (Set.preimage_mono h))) _

theorem orthonormalTorusRegion_saturation (n Θ₁ Θ₂ : ℕ+) (A : Set GeometryPlane) :
    orthonormalTorusRegion n Θ₁ Θ₂ (periodSaturation (orthonormalPeriodLattice n Θ₁ Θ₂) A) =
      orthonormalTorusRegion n Θ₁ Θ₂ A := by
  rw [← orthonormalTorusLift_region,orthonormalTorusRegion_lift]

theorem flatTorusInnerCore_subset (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (t : ℝ) : flatTorusInnerCore n Θ₁ Θ₂ A t ⊆ A := by
  have h := orthonormalTorusRegion_mono n Θ₁ Θ₂
    (show innerCore (orthonormalTorusLift n Θ₁ Θ₂ A) t ⊆
      orthonormalTorusLift n Θ₁ Θ₂ A from fun _ h => h.1)
  simpa only [orthonormalTorusRegion_lift,flatTorusInnerCore] using h

theorem measurableSet_orthonormalPeriodDomain (n Θ₁ Θ₂ : ℕ+) :
    MeasurableSet (orthonormalPeriodDomain n Θ₁ Θ₂) :=
  diagonalEuclideanEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (ZSpan.fundamentalDomain_measurableSet (realDiagonalPeriodBasis n Θ₁ Θ₂))

theorem measurableSet_periodSaturation (L : AddSubgroup GeometryPlane) [Countable L]
    {A : Set GeometryPlane} (hA : MeasurableSet A) : MeasurableSet (periodSaturation L A) := by
  exact MeasurableSet.iUnion fun t : L =>
    (Homeomorph.addRight t.val).measurableEmbedding.measurableSet_image.mpr hA

private theorem area_sdiff_le_of_le_add (n Θ₁ Θ₂ : ℕ+)
    (A B : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hB : MeasurableSet (orthonormalTorusLift n Θ₁ Θ₂ B)) (hsub : B ⊆ A)
    (hfin : flatTorusArea n Θ₁ Θ₂ B ≠ ⊤) (c : ENNReal)
    (h : flatTorusArea n Θ₁ Θ₂ A ≤ flatTorusArea n Θ₁ Θ₂ B+c) :
    flatTorusArea n Θ₁ Θ₂ (A \ B) ≤ c := by
  let μ : Measure GeometryPlane := diagonalAreaFactor • volume
  let F := orthonormalPeriodDomain n Θ₁ Θ₂
  have he (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
      flatTorusArea n Θ₁ Θ₂ W = μ (F ∩ orthonormalTorusLift n Θ₁ Θ₂ W) := by
    rw [flatTorusArea_eq_orthonormalDomain]
    rfl
  have hBA : F ∩ orthonormalTorusLift n Θ₁ Θ₂ B ⊆
      F ∩ orthonormalTorusLift n Θ₁ Θ₂ A := by
    simp only [orthonormalTorusLift_eq_preimage]
    exact Set.inter_subset_inter_right _ (Set.preimage_mono hsub)
  have hdiff : F ∩ orthonormalTorusLift n Θ₁ Θ₂ (A \ B) =
      (F ∩ orthonormalTorusLift n Θ₁ Θ₂ A) \ (F ∩ orthonormalTorusLift n Θ₁ Θ₂ B) := by
    simp only [orthonormalTorusLift_eq_preimage]
    ext x
    simp only [Set.mem_inter_iff,Set.mem_diff,Set.mem_preimage]
    tauto
  rw [he,hdiff]
  apply (measure_sdiff_le_iff_le_add
    ((measurableSet_orthonormalPeriodDomain n Θ₁ Θ₂).inter hB).nullMeasurableSet hBA
      (by rwa [← he])).mpr
  rw [he A,he B] at h
  exact h

private theorem smaller_balls_subset_core (C : Set GeometryPlane) {R t : ℝ} (ht : 0 ≤ t) :
    ballUnion C (R-t) ⊆ innerCore (ballUnion C R) t := by
  intro x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨Set.mem_iUnion₂.mpr ⟨c,hc,lt_of_lt_of_le hxc (sub_le_self R ht)⟩,?_⟩
  apply le_infEDist.mpr
  intro y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hyc : R ≤ dist y c := by
    by_contra h
    exact hy (Set.mem_iUnion₂.mpr ⟨c,hc,lt_of_not_ge h⟩)
  have htri := dist_triangle y x c
  rw [dist_comm y x] at htri
  change dist x c < R-t at hxc
  linarith

/-- The inner torus boundary-layer estimate, with the flat area.
Only the distinct center-representative encoding is a helper hypothesis. -/
theorem flatTorus_inner_boundary_of_representatives (n Θ₁ Θ₂ : ℕ+)
    (s : Finset GeometryPlane)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
      (s : Set GeometryPlane))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (htR : t < R) :
    let A := orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) R)
    flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
      ENNReal.ofReal (2*t/R) * flatTorusArea n Θ₁ Θ₂ A := by
  dsimp only
  let A := orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) R)
  let C := periodSaturation (orthonormalPeriodLattice n Θ₁ Θ₂) (s : Set GeometryPlane)
  change flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
    ENNReal.ofReal (2*t/R)*flatTorusArea n Θ₁ Θ₂ A
  have hLift : orthonormalTorusLift n Θ₁ Θ₂ A = ballUnion C R := by
    rw [orthonormalTorusLift_region,periodSaturation_ballUnion]
  by_cases ht0 : t = 0
  · have he : flatTorusInnerCore n Θ₁ Θ₂ A 0 = A := by
      simp only [flatTorusInnerCore,innerCore,ENNReal.ofReal_zero,zero_le,and_true]
      exact orthonormalTorusRegion_lift n Θ₁ Θ₂ A
    simp [ht0,he,flatTorusArea,diagonalArea]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases htop : flatTorusArea n Θ₁ Θ₂ A = ⊤
  · simp [htop,ENNReal.mul_top (by positivity : ENNReal.ofReal (2*t/R) ≠ 0)]
  have hcore : MeasurableSet
      (orthonormalTorusLift n Θ₁ Θ₂ (flatTorusInnerCore n Θ₁ Θ₂ A t)) := by
    rw [flatTorusInnerCore,orthonormalTorusLift_region,hLift]
    apply measurableSet_periodSaturation
    exact (isOpen_iUnion fun c => isOpen_iUnion fun _ : c ∈ C => isOpen_ball).measurableSet.inter
      (isClosed_le continuous_const continuous_infEDist).measurableSet
  have hsub := flatTorusInnerCore_subset n Θ₁ Θ₂ A t
  apply area_sdiff_le_of_le_add n Θ₁ Θ₂ A _ hcore hsub
    (ne_top_of_le_ne_top htop (flatTorusArea_mono n Θ₁ Θ₂ hsub))
  have ha : 0 < 1-t/R := by rw [sub_pos,div_lt_one hR]; exact htR
  have ha1 : 1-t/R < 1 := by have := div_pos htpos hR; linarith
  have hsmall := flatTorusArea_contraction_of_representatives n Θ₁ Θ₂ s hinj (R := R) ha ha1
  have heq : (1-t/R)*R = R-t := by field_simp
  rw [heq] at hsmall
  have hinner : ENNReal.ofReal ((1-t/R)^2) * flatTorusArea n Θ₁ Θ₂ A ≤
      flatTorusArea n Θ₁ Θ₂ (flatTorusInnerCore n Θ₁ Θ₂ A t) := by
    apply hsmall.trans
    apply flatTorusArea_mono
    apply (orthonormalTorusRegion_mono n Θ₁ Θ₂
      (show ballUnion (s : Set GeometryPlane) (R-t) ⊆ ballUnion C (R-t) from by
        apply Set.iUnion₂_mono'
        intro c hc
        exact ⟨c,Set.mem_iUnion.mpr ⟨0,c,hc,by simp⟩,Set.Subset.rfl⟩)).trans
    change _ ⊆ orthonormalTorusRegion n Θ₁ Θ₂ (innerCore _ t)
    rw [hLift]
    exact orthonormalTorusRegion_mono n Θ₁ Θ₂ (smaller_balls_subset_core C ht)
  have hcoef : (1 : ENNReal) ≤ ENNReal.ofReal ((1-t/R)^2)+ENNReal.ofReal (2*t/R) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have heq : (1-t/R)^2+2*t/R = 1+(t/R)^2 := by ring
    rw [heq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    flatTorusArea n Θ₁ Θ₂ A ≤
        (ENNReal.ofReal ((1-t/R)^2)+ENNReal.ofReal (2*t/R))*flatTorusArea n Θ₁ Θ₂ A := by
      simpa using mul_le_mul_left hcoef (flatTorusArea n Θ₁ Θ₂ A)
    _ ≤ _ := by rw [add_mul]; exact add_le_add hinner le_rfl

/-- The outer torus boundary-layer estimate in the flat area. -/
theorem flatTorus_outer_boundary_of_representatives (n Θ₁ Θ₂ : ℕ+)
    (s : Finset GeometryPlane)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
      (s : Set GeometryPlane))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    let A := orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) R)
    flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t) ≤
      ENNReal.ofReal ((1+t/R)^2) * flatTorusArea n Θ₁ Θ₂ A := by
  dsimp only
  let A := orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) R)
  let C := periodSaturation (orthonormalPeriodLattice n Θ₁ Θ₂) (s : Set GeometryPlane)
  by_cases ht0 : t = 0
  · simp [ht0,flatTorusThickening,thickening,orthonormalTorusRegion_eq_image,
      flatTorusArea,diagonalArea]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hRt : 0 < R+t := by positivity
  have ha : 0 < R/(R+t) := div_pos hR hRt
  have ha1 : R/(R+t) < 1 := (div_lt_one hRt).mpr (by linarith)
  have hsmall := flatTorusArea_contraction_of_representatives n Θ₁ Θ₂ s hinj (R := R+t) ha ha1
  rw [div_mul_cancel₀ R hRt.ne'] at hsmall
  have hc : ENNReal.ofReal ((1+t/R)^2)*ENNReal.ofReal ((R/(R+t))^2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have heq : (1+t/R)^2*(R/(R+t))^2 = 1 := by field_simp
    rw [heq,ENNReal.ofReal_one]
  have hsub : flatTorusThickening n Θ₁ Θ₂ A t ⊆
      orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) (R+t)) := by
    unfold flatTorusThickening
    have hLift : orthonormalTorusLift n Θ₁ Θ₂ A = ballUnion C R := by
      rw [orthonormalTorusLift_region,periodSaturation_ballUnion]
    rw [hLift,← orthonormalTorusRegion_saturation n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) (R+t)),
      periodSaturation_ballUnion]
    apply orthonormalTorusRegion_mono
    simp only [ballUnion,thickening_iUnion]
    apply Set.iUnion₂_mono
    intro c hc
    simpa only [add_comm t R] using thickening_ball c t R
  calc
    _ ≤ flatTorusArea n Θ₁ Θ₂
        (orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) (R+t))) :=
      flatTorusArea_mono n Θ₁ Θ₂ hsub
    _ = ENNReal.ofReal ((1+t/R)^2) * (ENNReal.ofReal ((R/(R+t))^2) *
        flatTorusArea n Θ₁ Θ₂
          (orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) (R+t)))) := by
      rw [← mul_assoc,hc,one_mul]
    _ ≤ _ := mul_le_mul_right hsmall _

/-- A single covering-plane representative of a torus center. This is used
only in proofs; no geometric definition depends on the choice. -/
noncomputable def flatCenterRepresentative {n Θ₁ Θ₂ : ℕ+}
    (q : FlatDiagonalTorus n Θ₁ Θ₂) : GeometryPlane :=
  diagonalEuclideanEquiv (QuotientAddGroup.mk_surjective q).choose

theorem flatCenterRepresentative_spec {n Θ₁ Θ₂ : ℕ+}
    (q : FlatDiagonalTorus n Θ₁ Θ₂) :
    orthonormalTorusProjection n Θ₁ Θ₂ (flatCenterRepresentative q) = q := by
  rw [flatCenterRepresentative,orthonormalTorusProjection_diagonalEuclidean]
  exact (QuotientAddGroup.mk_surjective q).choose_spec

/-- A finite center set has distinct representatives modulo periods. -/
theorem flatCenterRepresentatives_injOn {n Θ₁ Θ₂ : ℕ+}
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Set.InjOn
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
      (s.image flatCenterRepresentative : Set GeometryPlane) := by
  intro x hx y hy he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
  have h := congrArg (orthonormalTorusEquiv n Θ₁ Θ₂).symm he
  change orthonormalTorusProjection n Θ₁ Θ₂ (flatCenterRepresentative q) =
    orthonormalTorusProjection n Θ₁ Θ₂ (flatCenterRepresentative r) at h
  rw [flatCenterRepresentative_spec,flatCenterRepresentative_spec] at h
  rw [h]

theorem flatCenterRepresentatives_image {n Θ₁ Θ₂ : ℕ+}
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) :
    orthonormalTorusProjection n Θ₁ Θ₂ ''
      (s.image flatCenterRepresentative : Set GeometryPlane) = (s : Set (FlatDiagonalTorus n Θ₁ Θ₂)) := by
  classical
  ext q
  simp only [Set.mem_image,Finset.mem_coe,Finset.mem_image]
  constructor
  · rintro ⟨x,⟨r,hr,rfl⟩,he⟩
    rw [flatCenterRepresentative_spec] at he
    exact he ▸ hr
  · intro hq
    exact ⟨flatCenterRepresentative q,⟨q,hq,rfl⟩,flatCenterRepresentative_spec q⟩

/-- The shortest nonzero period length of the flat diagonal torus. -/
noncomputable def flatTorusSystole (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  sInf {r | ∃ v ∈ diagonalLattice n Θ₁ Θ₂, v ≠ 0 ∧ r = periodDistance true (realHex v) 0}

/-- `lem:periodic-unions#torus-boundary-layer`, the proof of Lemma 3.9 [`lem:periodic-unions`]: the two
boundary-layer inequalities hold for finite flat ball unions, including
noncontractible unions. The absolute constant precedes all torus data.
The proof in fact works without the small-radius restriction. -/
theorem torusBoundaryLayer :
    ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ), 0 < R →
      R ≤ c*flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ, 0 ≤ t → t ≤ R/2 →
      R+t < flatTorusSystole n Θ₁ Θ₂/2 →
      let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set (FlatDiagonalTorus n Θ₁ Θ₂)) R
      flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
          ENNReal.ofReal (2*t/R)*flatTorusArea n Θ₁ Θ₂ A ∧
        flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t) ≤
          ENNReal.ofReal ((1+t/R)^2)*flatTorusArea n Θ₁ Θ₂ A := by
  classical
  refine ⟨1/8,by norm_num,?_⟩
  intro n Θ₁ Θ₂ s R hR _hsmall t ht htR _hembed
  have he : flatTorusBallUnion n Θ₁ Θ₂ (s : Set (FlatDiagonalTorus n Θ₁ Θ₂)) R =
      orthonormalTorusRegion n Θ₁ Θ₂
        (ballUnion (s.image flatCenterRepresentative : Set GeometryPlane) R) := by
    rw [← flatCenterRepresentatives_image s,flatTorusBallUnion_eq_orthonormalRegion]
  dsimp only
  rw [he]
  exact ⟨flatTorus_inner_boundary_of_representatives n Θ₁ Θ₂ _
      (flatCenterRepresentatives_injOn s) hR ht (by linarith),
    flatTorus_outer_boundary_of_representatives n Θ₁ Θ₂ _
      (flatCenterRepresentatives_injOn s) hR ht⟩

end TiltedIsing.Impl.Lozenge

end

/-!
## TorusBoundaryLayer

```lean
theorem torusBoundaryLayer :
    ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ), 0 < R →
      R ≤ c*flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ, 0 ≤ t → t ≤ R/2 →
      R+t < flatTorusSystole n Θ₁ Θ₂/2 →
      let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set (FlatDiagonalTorus n Θ₁ Θ₂)) R
      flatTorusArea n Θ₁ Θ₂ (A \ flatTorusInnerCore n Θ₁ Θ₂ A t) ≤
          ENNReal.ofReal (2*t/R)*flatTorusArea n Θ₁ Θ₂ A ∧
        flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A t) ≤
          ENNReal.ofReal ((1+t/R)^2)*flatTorusArea n Θ₁ Θ₂ A
```

Source: Lemma 3.9 [`lem:periodic-unions`]#torus-boundary-layer, the proof of Lemma 3.9 [`lem:periodic-unions`], using eq. (3.2) [`eq:ball-union-boundary-layer`].
- Absolute c, independent of all data: `∃ c : ℝ, 0 < c ∧ ∀ ...`; the witness is 1/8.
- Fixed physical diagonal torus: `n Θ₁ Θ₂ : ℕ+`, with the quotient `FlatDiagonalTorus`.
- Finite union of periodically lifted centers: `s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)` and `A := flatTorusBallUnion ... s R`. Representatives are selected only in the proof, without an injectivity premise in the node declaration.
- Shortest period length λ: `flatTorusSystole n Θ₁ Θ₂`, the infimum of the nonzero period lengths of the actual diagonal lattice.
- Radius and thickness bounds: `0 < R`, `R ≤ c*flatTorusSystole ...`, `0 ≤ t`, `t ≤ R/2`.
- Embedded-ball condition in the source proof: `R+t < flatTorusSystole .../2`.
- Inner estimate: first inequality, with `flatTorusInnerCore` defined using the whole periodic cover and `flatTorusArea` from the closed-cell area definition.
- Outer estimate: second inequality, with `flatTorusThickening` using the open-neighborhood convention (empty at t=0).
- Noncontractible unions: no lift-injectivity or contractibility hypothesis on A.
- Translation commutation and disjointness: `periodicNearestCell_translate`, `homothety_translate`, and `periodicNearestCell_quotient_disjoint`; finite-union contraction is `periodicBallUnion_contraction_of_fundamentalDomain`.
- Area bridge: `flatTorusArea_eq_halfOpen`, `flatTorusArea_eq_orthonormalDomain`, and `flatTorusArea_orthonormalTorusRegion`; no equality of quotient area with infinite covering-plane area is used.
-/
