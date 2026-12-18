-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBoundary
public import TiltedIsing.Impl.Lozenge.GeometryMeasure
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Fundamental domains for the continuous diagonal period lattice

The closed parallelogram in `flatTorusArea` is the parallelepiped of the
real period basis. Source: §3.1.3 [`sec:periodic-hmsos`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Set

/-- Real extension of the two diagonal periods, without replacing their
integer span by their real span in the quotient. -/
def realDiagonalPeriods (n Θ₁ Θ₂ : ℕ+) : DiagonalPoint →ₗ[ℝ] DiagonalPoint where
  toFun p := (p.1*((n : ℕ)+(Θ₁ : ℕ))+p.2*(Θ₂ : ℕ),
    p.1*(Θ₁ : ℕ)+p.2*((n : ℕ)+(Θ₂ : ℕ)))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring

/-- The real period map is nonsingular for all positive physical periods. -/
theorem realDiagonalPeriods_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (realDiagonalPeriods n Θ₁ Θ₂) := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change p.1*((n : ℕ)+(Θ₁ : ℕ))+p.2*(Θ₂ : ℕ) =
    q.1*((n : ℕ)+(Θ₁ : ℕ))+q.2*(Θ₂ : ℕ) at hx
  change p.1*(Θ₁ : ℕ)+p.2*((n : ℕ)+(Θ₂ : ℕ)) =
    q.1*(Θ₁ : ℕ)+q.2*((n : ℕ)+(Θ₂ : ℕ)) at hy
  have hd : (0 : ℝ) < (n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) := by
    have hn := n.pos
    positivity
  have h₁ : ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)*(p.1-q.1) = 0 := by
    linear_combination ((n : ℕ)+(Θ₂ : ℕ) : ℝ)*hx-(Θ₂ : ℕ)*hy
  have h₂ : ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)*(p.2-q.2) = 0 := by
    linear_combination ((n : ℕ)+(Θ₁ : ℕ) : ℝ)*hy-(Θ₁ : ℕ)*hx
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hd.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hd.ne'))

/-- The real basis whose closed parallelepiped is the physical period cell. -/
noncomputable def realDiagonalPeriodBasis (n Θ₁ Θ₂ : ℕ+) :
    Module.Basis (Fin 2) ℝ DiagonalPoint :=
  (Module.Basis.finTwoProd ℝ).map
    (LinearEquiv.ofInjectiveEndo (realDiagonalPeriods n Θ₁ Θ₂)
      (realDiagonalPeriods_injective n Θ₁ Θ₂))

/-- The basis vectors are exactly the real images of the integer periods. -/
theorem realDiagonalPeriodBasis_apply (n Θ₁ Θ₂ : ℕ+) (i : Fin 2) :
    realDiagonalPeriodBasis n Θ₁ Θ₂ i =
      realHex (diagonalPeriods n Θ₁ Θ₂ (Module.Basis.finTwoProd ℤ i)) := by
  fin_cases i <;>
    simp [realDiagonalPeriodBasis, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, realDiagonalPeriods, realHex, diagonalPeriods_apply,
      LinearEquiv.ofInjectiveEndo] <;> push_cast <;> ring

/-- The actual continuous period subgroup equals the integer span of the
real basis. The quotient is therefore by a lattice, not by a plane. -/
theorem realDiagonalLattice_eq_zspan (n Θ₁ Θ₂ : ℕ+) :
    (diagonalLattice n Θ₁ Θ₂).map realHexHom =
      (Submodule.span ℤ (Set.range (realDiagonalPeriodBasis n Θ₁ Θ₂))).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨![a,b],?_⟩
    simp only [Fin.sum_univ_two, realDiagonalPeriodBasis_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
    ext <;> simp [realHexHom,realHex,diagonalPeriods_apply] <;> push_cast <;> ring
  · intro hx
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (f 0,f 1),⟨(f 0,f 1),rfl⟩,?_⟩
    rw [← hf]
    simp only [Fin.sum_univ_two, realDiagonalPeriodBasis_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
    ext <;> simp [realHexHom,realHex,diagonalPeriods_apply] <;> push_cast <;> ring

/-- The closed cell used by the area definition is the closed
parallelepiped of the real basis. -/
theorem periodParallelogram_eq_parallelepiped (n Θ₁ Θ₂ : ℕ+) :
    periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1,0))
      (diagonalPeriods n Θ₁ Θ₂ (0,1)) =
      parallelepiped (realDiagonalPeriodBasis n Θ₁ Θ₂) := by
  ext x
  rw [mem_parallelepiped_iff]
  constructor
  · rintro ⟨a,ha,b,hb,hx⟩
    refine ⟨![a,b],?_,?_⟩
    · constructor
      · intro i; fin_cases i
        · exact ha.1
        · exact hb.1
      · intro i; fin_cases i
        · exact ha.2
        · exact hb.2
    · simpa [Fin.sum_univ_two, realDiagonalPeriodBasis_apply,
        Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] using hx
  · rintro ⟨f,hf,hx⟩
    refine ⟨f 0,⟨hf.1 0,hf.2 0⟩,f 1,⟨hf.1 1,hf.2 1⟩,?_⟩
    simpa [Fin.sum_univ_two, realDiagonalPeriodBasis_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] using hx

/-- A half-open version of the period cell is an additive fundamental
domain for the precise continuous period subgroup. -/
theorem realDiagonalPeriodBasis_fundamentalDomain (n Θ₁ Θ₂ : ℕ+) :
    IsAddFundamentalDomain ((diagonalLattice n Θ₁ Θ₂).map realHexHom)
      (ZSpan.fundamentalDomain (realDiagonalPeriodBasis n Θ₁ Θ₂)) volume := by
  rw [realDiagonalLattice_eq_zspan]
  exact ZSpan.isAddFundamentalDomain' _ _

/-- Closed- and half-open-cell conventions give exactly the same area for
every torus region, with no measurability assumption on that region. -/
theorem flatTorusArea_eq_halfOpen (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ W =
      diagonalArea (ZSpan.fundamentalDomain (realDiagonalPeriodBasis n Θ₁ Θ₂) ∩
        (flatTorusProjection n Θ₁ Θ₂) ⁻¹' W) := by
  unfold flatTorusArea diagonalArea
  rw [periodParallelogram_eq_parallelepiped]
  congr 1
  exact measure_congr ((ZSpan.fundamentalDomain_ae_parallelepiped
    (realDiagonalPeriodBasis n Θ₁ Θ₂) volume).symm.inter (Filter.EventuallyEq.refl _ _))

/-- The same period subgroup in the orthonormal chart. -/
noncomputable def orthonormalPeriodLattice (n Θ₁ Θ₂ : ℕ+) : AddSubgroup GeometryPlane :=
  ((diagonalLattice n Θ₁ Θ₂).map realHexHom).map
    diagonalEuclideanEquiv.toLinearEquiv.toAddMonoidHom

/-- Half-open orthonormal realization of the physical fundamental cell. -/
noncomputable def orthonormalPeriodDomain (n Θ₁ Θ₂ : ℕ+) : Set GeometryPlane :=
  diagonalEuclideanEquiv '' ZSpan.fundamentalDomain (realDiagonalPeriodBasis n Θ₁ Θ₂)

/-- The orthonormal period cell is a fundamental domain for the orthonormal
period lattice, with respect to Euclidean area. -/
theorem orthonormalPeriodDomain_fundamentalDomain (n Θ₁ Θ₂ : ℕ+) :
    IsAddFundamentalDomain (orthonormalPeriodLattice n Θ₁ Θ₂)
      (orthonormalPeriodDomain n Θ₁ Θ₂) volume := by
  let L := (diagonalLattice n Θ₁ Θ₂).map realHexHom
  let e := diagonalEuclideanEquiv
  let g := L.equivMapOfInjective e.toLinearEquiv.toAddMonoidHom e.injective
  have hf : QuasiMeasurePreserving e.symm volume volume :=
    ⟨e.symm.continuous.measurable,
      Measure.absolutelyContinuous_isAddHaarMeasure (volume.map e.symm) volume⟩
  apply (realDiagonalPeriodBasis_fundamentalDomain n Θ₁ Θ₂).image_of_equiv
    e.toEquiv hf g.symm.toEquiv
  intro t x
  change e ((g.symm t).val+x) = t.val+e x
  rw [map_add]
  congr 1
  exact congrArg Subtype.val (g.apply_symm_apply t)

/-- The area normalization relating the lattice-coordinate and orthonormal
charts. It is chosen once, independently of the torus and of its regions. -/
noncomputable def diagonalAreaFactor : ENNReal :=
  ENNReal.ofReal (1 / Real.sqrt 3) *
    (Measure.addHaarScalarFactor (volume.map diagonalEuclideanEquiv) (volume : Measure GeometryPlane) :
      ENNReal)

/-- Area transfer for all sets, including nonmeasurable ones. The scalar is
fixed by the two coordinate conventions, not by the set. -/
theorem diagonalArea_eq_volume_image (S : Set DiagonalPoint) :
    diagonalArea S = diagonalAreaFactor * volume (diagonalEuclideanEquiv '' S) := by
  have hmap := Measure.isAddLeftInvariant_eq_smul
    (volume.map diagonalEuclideanEquiv) (volume : Measure GeometryPlane)
  have hS : (volume.map diagonalEuclideanEquiv) (diagonalEuclideanEquiv '' S) =
      (volume : Measure DiagonalPoint) S := by
    change (volume.map diagonalEuclideanEquiv.toHomeomorph)
      (diagonalEuclideanEquiv '' S) = volume S
    rw [diagonalEuclideanEquiv.toHomeomorph.measurableEmbedding.map_apply]
    congr 1
    exact Set.preimage_image_eq _ diagonalEuclideanEquiv.injective
  unfold diagonalArea
  rw [← hS, hmap]
  simp only [diagonalAreaFactor, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]

/-- The `flatTorusArea` agrees, up to its fixed chart normalization,
with Euclidean area in an orthonormal fundamental domain. This applies to
arbitrary quotient regions and includes noncontractible ones. -/
theorem flatTorusArea_eq_orthonormalDomain (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ W = diagonalAreaFactor * volume
      (orthonormalPeriodDomain n Θ₁ Θ₂ ∩
        diagonalEuclideanEquiv '' ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' W)) := by
  rw [flatTorusArea_eq_halfOpen, diagonalArea_eq_volume_image,
    Set.image_inter diagonalEuclideanEquiv.injective]
  rfl

/-- The continuous quotient is unchanged by passing to the orthonormal chart. -/
noncomputable def orthonormalTorusEquiv (n Θ₁ Θ₂ : ℕ+) :
    FlatDiagonalTorus n Θ₁ Θ₂ ≃+ GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂ :=
  QuotientAddGroup.congr _ _ diagonalEuclideanEquiv.toLinearEquiv.toAddEquiv rfl

/-- The quotient equivalence commutes with projection from the cover. -/
@[simp] theorem orthonormalTorusEquiv_projection (n Θ₁ Θ₂ : ℕ+) (p : DiagonalPoint) :
    orthonormalTorusEquiv n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ p) =
      QuotientAddGroup.mk (diagonalEuclideanEquiv p) := rfl

/-- A torus region specified in the orthonormal covering plane. -/
noncomputable def orthonormalTorusRegion (n Θ₁ Θ₂ : ℕ+) (A : Set GeometryPlane) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  (orthonormalTorusEquiv n Θ₁ Θ₂).symm ''
    ((QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) '' A)

/-- Saturation is exactly the full preimage of a quotient image. -/
theorem periodSaturation_eq_preimage_image (L : AddSubgroup GeometryPlane)
    (A : Set GeometryPlane) :
    periodSaturation L A =
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) ⁻¹'
        ((QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) '' A) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨y,hy,QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
    simpa using L.neg_mem t.property
  · rintro ⟨y,hy,he⟩
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    exact Set.mem_iUnion.mpr ⟨⟨x-y,hmem⟩,y,hy,by simp⟩

/-- The complete periodic lift of a torus region, in the orthonormal chart. -/
noncomputable def orthonormalTorusLift (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) : Set GeometryPlane :=
  diagonalEuclideanEquiv '' ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' W)

/-- The complete lift of a projected region is its period saturation. -/
theorem orthonormalTorusLift_region (n Θ₁ Θ₂ : ℕ+) (A : Set GeometryPlane) :
    orthonormalTorusLift n Θ₁ Θ₂ (orthonormalTorusRegion n Θ₁ Θ₂ A) =
      periodSaturation (orthonormalPeriodLattice n Θ₁ Θ₂) A := by
  rw [periodSaturation_eq_preimage_image]
  ext x
  constructor
  · rintro ⟨p,⟨q,⟨y,hy,hyq⟩,hqp⟩,rfl⟩
    refine ⟨y,hy,?_⟩
    have h := congrArg (orthonormalTorusEquiv n Θ₁ Θ₂) hqp
    simp only [AddEquiv.apply_symm_apply, orthonormalTorusEquiv_projection] at h
    exact hyq.trans h
  · rintro ⟨y,hy,he⟩
    refine ⟨diagonalEuclideanEquiv.symm x,?_,diagonalEuclideanEquiv.apply_symm_apply x⟩
    refine ⟨QuotientAddGroup.mk x,⟨y,hy,he⟩,?_⟩
    apply (orthonormalTorusEquiv n Θ₁ Θ₂).injective
    simp

/-- Area of a torus region given upstairs equals the periodic area in the
orthonormal fundamental domain. This is the bridge to `flatTorusArea`. -/
theorem flatTorusArea_orthonormalTorusRegion (n Θ₁ Θ₂ : ℕ+) (A : Set GeometryPlane) :
    flatTorusArea n Θ₁ Θ₂ (orthonormalTorusRegion n Θ₁ Θ₂ A) =
      diagonalAreaFactor * periodicAreaIn (orthonormalPeriodLattice n Θ₁ Θ₂)
        (orthonormalPeriodDomain n Θ₁ Θ₂) A := by
  rw [flatTorusArea_eq_orthonormalDomain]
  change diagonalAreaFactor * volume (_ ∩ orthonormalTorusLift n Θ₁ Θ₂ _) = _
  rw [orthonormalTorusLift_region]
  rfl

/-- The continuous period subgroup is countable; its real span is not used. -/
instance orthonormalPeriodLatticeCountable (n Θ₁ Θ₂ : ℕ+) :
    Countable (orthonormalPeriodLattice n Θ₁ Θ₂) := by
  let L := (diagonalLattice n Θ₁ Θ₂).map realHexHom
  let f : HexCoord → L := fun p =>
    ⟨realHexHom (diagonalPeriods n Θ₁ Θ₂ p),_,⟨p,rfl⟩,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,⟨y,⟨p,rfl⟩,rfl⟩⟩
    exact ⟨p,rfl⟩
  letI : Countable L := hf.countable
  let g := L.equivMapOfInjective diagonalEuclideanEquiv.toLinearEquiv.toAddMonoidHom
    diagonalEuclideanEquiv.injective
  exact g.symm.injective.countable

/-- The actual orthonormal period lattice is closed. -/
theorem isClosed_orthonormalPeriodLattice (n Θ₁ Θ₂ : ℕ+) :
    IsClosed (orthonormalPeriodLattice n Θ₁ Θ₂ : Set GeometryPlane) := by
  let L := (diagonalLattice n Θ₁ Θ₂).map realHexHom
  have hL : IsClosed (L : Set DiagonalPoint) := by
    change IsClosed (((diagonalLattice n Θ₁ Θ₂).map realHexHom : AddSubgroup DiagonalPoint) :
      Set DiagonalPoint)
    rw [realDiagonalLattice_eq_zspan]
    exact AddSubgroup.isClosed_of_discreteTopology
  change IsClosed (diagonalEuclideanEquiv '' (L : Set DiagonalPoint))
  exact diagonalEuclideanEquiv.toHomeomorph.isClosedMap _ hL

/-- A finite family of centers has a closed periodic lift. -/
theorem isClosed_periodSaturation_of_finite (L : AddSubgroup GeometryPlane)
    (hL : IsClosed (L : Set GeometryPlane)) (s : Finset GeometryPlane) :
    IsClosed (periodSaturation L (s : Set GeometryPlane)) := by
  have heq : periodSaturation L (s : Set GeometryPlane) =
      ⋃ c ∈ s, (Homeomorph.addLeft c) '' (L : Set GeometryPlane) := by
    ext x
    simp only [periodSaturation, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨t,c,hc,rfl⟩
      exact ⟨c,hc,t.val,t.property,rfl⟩
    · rintro ⟨c,hc,t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,c,hc,rfl⟩
  rw [heq]
  exact isClosed_biUnion_finset fun c _ => (Homeomorph.addLeft c).isClosedMap _ hL

/-- Saturating a union of balls is the union of the periodically lifted balls. -/
theorem periodSaturation_ballUnion (L : AddSubgroup GeometryPlane)
    (s : Set GeometryPlane) (R : ℝ) :
    periodSaturation L (ballUnion s R) = ballUnion (periodSaturation L s) R := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,hc,hyc⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨c+t.val,Set.mem_iUnion.mpr ⟨t,c,hc,rfl⟩,
      by simpa only [Metric.mem_ball, dist_add_right] using hyc⟩
  · intro hx
    obtain ⟨d,hd,hxd⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,c,hc,rfl⟩ := Set.mem_iUnion.mp hd
    apply Set.mem_iUnion.mpr
    refine ⟨t,x-t.val,Set.mem_iUnion₂.mpr ⟨c,hc,?_⟩,by simp⟩
    change dist (x-t.val) c < R
    have heq : dist (x-t.val) c = dist x (c+t.val) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    rwa [heq]

/-- Radius contraction, now measured by the `flatTorusArea`. Center
representatives are distinct modulo periods; the region may wrap around the
torus in any way. -/
theorem flatTorusArea_contraction_of_representatives (n Θ₁ Θ₂ : ℕ+)
    (s : Finset GeometryPlane)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
      (s : Set GeometryPlane))
    {R a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ENNReal.ofReal (a^2) * flatTorusArea n Θ₁ Θ₂
        (orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) R)) ≤
      flatTorusArea n Θ₁ Θ₂
        (orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion (s : Set GeometryPlane) (a*R))) := by
  rw [flatTorusArea_orthonormalTorusRegion,flatTorusArea_orthonormalTorusRegion]
  have h := periodicBallUnion_contraction_of_fundamentalDomain
    (orthonormalPeriodLattice n Θ₁ Θ₂) (orthonormalPeriodDomain n Θ₁ Θ₂)
    (orthonormalPeriodDomain_fundamentalDomain n Θ₁ Θ₂) s
    (isClosed_periodSaturation_of_finite _ (isClosed_orthonormalPeriodLattice n Θ₁ Θ₂) s)
    hinj (R := R) ha ha1
  unfold periodicAreaIn
  rw [periodSaturation_ballUnion,periodSaturation_ballUnion]
  calc
    _ = diagonalAreaFactor * (ENNReal.ofReal (a^2) *
        volume (orthonormalPeriodDomain n Θ₁ Θ₂ ∩
          ballUnion (periodSaturation (orthonormalPeriodLattice n Θ₁ Θ₂)
            (s : Set GeometryPlane)) R)) := by ac_rfl
    _ ≤ _ := mul_le_mul_right h _

end TiltedIsing.Impl.Lozenge

end
