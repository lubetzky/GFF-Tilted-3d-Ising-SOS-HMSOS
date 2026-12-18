-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationLocality
public import TiltedIsing.Impl.RG.TorusFatTransformationCutLift
public import TiltedIsing.Impl.Lozenge.GeometryFatCoverageSets
public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Impl.Lozenge.TorusMatching
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure
import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic

/-! # Vertex area bridge on a general RG torus

The proof of Lemma 5.14 [`lem:torus-entropy-patches`] converts the boundary-cut vertex loss to a geometric area
loss. This module records the exact fixed-area cells and transfers planar
area through `rgTorusArea` for every full-rank period basis in
`RGTorusShape`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open MeasureTheory
open scoped Pointwise

/-- The phase-space relation for the two circular strips around a translated
fundamental-parallelogram cut. -/
private def torusCutStripRelation (δ : ℝ) : Set (TorusCutPhase × TorusCutPhase) :=
  {z | dist z.1.1 z.2.1 ≤ δ ∨ dist z.1.2 z.2.2 ≤ δ}

/-- The strip relation is closed, since its two coordinate-distance tests
are closed inequalities between continuous functions. -/
private theorem measurableSet_torusCutStripRelation (δ : ℝ) :
    MeasurableSet (torusCutStripRelation δ) := by
  have h₁ : Continuous fun z : TorusCutPhase × TorusCutPhase => dist z.1.1 z.2.1 := by
    fun_prop
  have h₂ : Continuous fun z : TorusCutPhase × TorusCutPhase => dist z.1.2 z.2.2 := by
    fun_prop
  have hclosed₁ : IsClosed {z : TorusCutPhase × TorusCutPhase | dist z.1.1 z.2.1 ≤ δ} :=
    isClosed_le h₁ continuous_const
  have hclosed₂ : IsClosed {z : TorusCutPhase × TorusCutPhase | dist z.1.2 z.2.2 ≤ δ} :=
    isClosed_le h₂ continuous_const
  change MeasurableSet
    ({z : TorusCutPhase × TorusCutPhase | dist z.1.1 z.2.1 ≤ δ} ∪
      {z | dist z.1.2 z.2.2 ≤ δ})
  exact hclosed₁.measurableSet.union hclosed₂.measurableSet

/-- A point lies in the two-strip relation exactly when its cut phase lies
in the strips around the point's period-coordinate phase. -/
private theorem torusCutStripRelation_iff (δ : ℝ) (τ c : TorusCutPhase) :
    (τ, c) ∈ torusCutStripRelation δ ↔ τ ∈ torusCutStrips c δ := by
  simp [torusCutStripRelation, torusCutStrips, Metric.mem_closedBall, dist_comm]

/-- The portion of a planar region meeting the two circular strips for one
cut phase. -/
def torusCutBadSlice (B : RGPeriodBasis) (W : Set DiagonalPoint)
    (δ : ℝ) (τ : TorusCutPhase) : Set DiagonalPoint :=
  {x | x ∈ W ∧ τ ∈ torusCutStrips (torusCutPointPhase B x) δ}

/-- Averaging over translated cut phases controls the actual area lost from
any measurable planar region. For some phase, the part of `W` inside the
two boundary strips has area at most `4δ` times `area W`
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusCut_areaAverage_badRegion
    (B : RGPeriodBasis) (W : Set DiagonalPoint) (δ : ℝ) (hδ : 0 ≤ δ)
    (hW : MeasurableSet W) :
    ∃ τ : TorusCutPhase,
      volume (torusCutBadSlice B W δ τ) ≤
        ENNReal.ofReal (4 * δ) * volume W := by
  classical
  let bad : Set (TorusCutPhase × DiagonalPoint) :=
    {z | z.2 ∈ W ∧ (z.1, torusCutPointPhase B z.2) ∈ torusCutStripRelation δ}
  have hphase : Continuous fun x : DiagonalPoint => torusCutPointPhase B x := by
    fun_prop [torusCutPointPhase, torusCutCoordinates]
  have hmap : Measurable fun z : TorusCutPhase × DiagonalPoint =>
      (z.1, torusCutPointPhase B z.2) := by
    fun_prop
  have hbad : MeasurableSet bad := by
    change MeasurableSet
      ((Prod.snd ⁻¹' W) ∩
        ((fun z : TorusCutPhase × DiagonalPoint =>
          (z.1, torusCutPointPhase B z.2)) ⁻¹' torusCutStripRelation δ))
    exact (hW.preimage measurable_snd).inter
      ((measurableSet_torusCutStripRelation δ).preimage hmap)
  let g : TorusCutPhase × DiagonalPoint → ENNReal :=
    bad.indicator (fun _ => (1 : ENNReal))
  have hg : Measurable g := by
    change Measurable (bad.indicator (fun _ => (1 : ENNReal)))
    exact measurable_const.indicator hbad
  have hswap :
      (∫⁻ τ, ∫⁻ x, g (τ, x) ∂volume ∂torusCutMeasure) =
        ∫⁻ x, ∫⁻ τ, g (τ, x) ∂torusCutMeasure ∂volume :=
    lintegral_lintegral_swap hg.aemeasurable
  let f : TorusCutPhase → ENNReal := fun τ => ∫⁻ x, g (τ, x) ∂volume
  have hf : Measurable f := by
    have huncurry : Measurable (Function.uncurry fun τ x => g (τ, x)) := by
      change Measurable (fun z : TorusCutPhase × DiagonalPoint => g (z.1, z.2))
      exact Measurable.comp hg (by fun_prop :
        Measurable fun z : TorusCutPhase × DiagonalPoint => (z.1, z.2))
    exact huncurry.lintegral_prod_right
  have hf_eq (τ : TorusCutPhase) : f τ = volume (torusCutBadSlice B W δ τ) := by
    change (∫⁻ x, g (τ, x) ∂volume) = _
    have hslice : (fun x : DiagonalPoint => g (τ, x)) =
        (torusCutBadSlice B W δ τ).indicator (fun _ => (1 : ENNReal)) := by
      funext x
      simp only [g, Set.indicator_apply, bad, Set.mem_setOf_eq,
        torusCutBadSlice, torusCutStripRelation_iff]
    have hsliceSet : MeasurableSet (torusCutBadSlice B W δ τ) := by
      have hpre : MeasurableSet {x : DiagonalPoint | (τ, x) ∈ bad} :=
        hbad.preimage measurable_prodMk_left
      convert hpre using 1
      ext x
      simp [bad, torusCutBadSlice, torusCutStripRelation_iff]
    rw [hslice]
    exact lintegral_indicator_one hsliceSet
  have hpoint (x : DiagonalPoint) :
      (∫⁻ τ, g (τ, x) ∂torusCutMeasure) ≤
        ENNReal.ofReal (4 * δ) * W.indicator 1 x := by
    by_cases hx : x ∈ W
    · have hslice : (fun τ : TorusCutPhase => g (τ, x)) =
          (torusCutStrips (torusCutPointPhase B x) δ).indicator
            (fun _ => (1 : ENNReal)) := by
        funext τ
        simp only [g, Set.indicator_apply, bad, Set.mem_setOf_eq,
          torusCutStripRelation_iff, hx, true_and]
      calc
        _ = torusCutMeasure (torusCutStrips (torusCutPointPhase B x) δ) := by
          rw [hslice]
          exact lintegral_indicator_one (measurableSet_torusCutStrips _ _)
        _ ≤ ENNReal.ofReal (4 * δ) := torusCutStrips_measure_le
          (torusCutPointPhase B x) δ
        _ = ENNReal.ofReal (4 * δ) * W.indicator 1 x := by
          simp [Set.indicator, hx]
    · have hzero : (fun τ : TorusCutPhase => g (τ, x)) = fun _ => 0 := by
        funext τ
        simp [g, bad, hx]
      rw [hzero]
      simpa [hzero] using
        (zero_le (ENNReal.ofReal (4 * δ) * W.indicator 1 x))
  have hinter :
      (∫⁻ x, ∫⁻ τ, g (τ, x) ∂torusCutMeasure ∂volume) ≤
        ENNReal.ofReal (4 * δ) * volume W := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (4 * δ) *
          W.indicator 1 x ∂volume :=
        lintegral_mono hpoint
      _ ≤ ENNReal.ofReal (4 * δ) * volume W := by
        calc
          _ = ENNReal.ofReal (4 * δ) *
              ∫⁻ x, W.indicator 1 x ∂volume :=
            lintegral_const_mul _ (measurable_const.indicator hW)
          _ ≤ ENNReal.ofReal (4 * δ) * volume W :=
            mul_le_mul' le_rfl (lintegral_indicator_one_le W)
  obtain ⟨τ, hτ⟩ := exists_le_lintegral (μ := torusCutMeasure) hf.aemeasurable
  refine ⟨τ, ?_⟩
  rw [← hf_eq τ]
  calc
    f τ ≤ ∫⁻ σ, f σ ∂torusCutMeasure := hτ
    _ = ∫⁻ x, ∫⁻ σ, g (σ, x) ∂torusCutMeasure ∂volume := hswap
    _ ≤ ENNReal.ofReal (4 * δ) * volume W := hinter

/-- The real linear map whose columns are the two integer periods in a
general `RGPeriodBasis`. -/
def rgTorusPeriodLinearMap (B : RGPeriodBasis) :
    DiagonalPoint →ₗ[ℝ] DiagonalPoint where
  toFun x :=
    (x.1 * (B.a : ℝ) + x.2 * (B.b : ℝ),
      x.1 * (B.c : ℝ) + x.2 * (B.d : ℝ))
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' a x := by
    ext <;> simp [smul_eq_mul] <;> ring

/-- Applying inverse period coordinates after the period map recovers the
coordinate pair. -/
theorem rgTorusCutCoordinates_periodMap (B : RGPeriodBasis)
    (x : DiagonalPoint) :
    torusCutCoordinates B (rgTorusPeriodLinearMap B x) = x := by
  apply Prod.ext
  · dsimp [torusCutCoordinates, rgTorusPeriodLinearMap]
    linear_combination x.1 * B.right₁₁ + x.2 * B.right₁₂ - x.1
  · dsimp [torusCutCoordinates, rgTorusPeriodLinearMap]
    linear_combination x.1 * B.right₂₁ + x.2 * B.right₂₂ - x.2

/-- Reconstructing a point from its inverse period coordinates is exact. -/
theorem rgTorusPeriodMap_cutCoordinates (B : RGPeriodBasis)
    (x : DiagonalPoint) :
    rgTorusPeriodLinearMap B (torusCutCoordinates B x) = x := by
  apply Prod.ext
  · dsimp [torusCutCoordinates, rgTorusPeriodLinearMap]
    linear_combination x.1 * B.left₁₁ + x.2 * B.left₁₂ - x.1
  · dsimp [torusCutCoordinates, rgTorusPeriodLinearMap]
    linear_combination x.1 * B.left₂₁ + x.2 * B.left₂₂ - x.2

/-- The real period-coordinate equivalence supplied by the basis and its
inverse fields. -/
noncomputable def rgTorusPeriodEquiv (B : RGPeriodBasis) :
    DiagonalPoint ≃ₗ[ℝ] DiagonalPoint where
  toFun := rgTorusPeriodLinearMap B
  invFun := torusCutCoordinates B
  left_inv := rgTorusCutCoordinates_periodMap B
  right_inv := rgTorusPeriodMap_cutCoordinates B
  map_add' := map_add (rgTorusPeriodLinearMap B)
  map_smul' := map_smul (rgTorusPeriodLinearMap B)

/-- The real basis of the two RG period vectors. -/
noncomputable def rgTorusPeriodBasis (B : RGPeriodBasis) :
    Module.Basis (Fin 2) ℝ DiagonalPoint :=
  (Module.Basis.finTwoProd ℝ).map (rgTorusPeriodEquiv B)

/-- The two basis vectors are the displayed period columns. -/
theorem rgTorusPeriodBasis_apply (B : RGPeriodBasis) (i : Fin 2) :
    rgTorusPeriodBasis B i =
      (if i = 0 then ((B.a : ℝ), (B.c : ℝ)) else ((B.b : ℝ), (B.d : ℝ))) := by
  fin_cases i <;>
    simp [rgTorusPeriodBasis, Module.Basis.map_apply, rgTorusPeriodEquiv,
      rgTorusPeriodLinearMap,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

private def rgTorusPeriodVectorRaw (B : RGPeriodBasis) (m n : ℤ) : HexCoord :=
  (m * B.a + n * B.b, m * B.c + n * B.d)

private theorem rgTorusPeriodVectorRaw_mem (B : RGPeriodBasis) (m n : ℤ) :
    rgTorusPeriodVectorRaw B m n ∈ rgPeriodLattice B := by
  have h0 : (B.a, B.c) ∈ rgPeriodLattice B := by
    change (B.a, B.c) ∈ AddSubgroup.closure _
    apply AddSubgroup.subset_closure
    exact ⟨0, by simp⟩
  have h1 : (B.b, B.d) ∈ rgPeriodLattice B := by
    change (B.b, B.d) ∈ AddSubgroup.closure _
    apply AddSubgroup.subset_closure
    exact ⟨1, by simp⟩
  change (m * B.a + n * B.b, m * B.c + n * B.d) ∈ rgPeriodLattice B
  exact (rgPeriodLattice B).add_mem
    (AddSubgroup.zsmul_mem _ h0 m) (AddSubgroup.zsmul_mem _ h1 n)

/-- The continuous period subgroup is exactly the integer span of the real
period basis. -/
theorem rgTorusPeriodLattice_eq_zspan (B : RGPeriodBasis) :
    (rgPeriodLattice B).map realHexHom =
      (Submodule.span ℤ (Set.range (rgTorusPeriodBasis B))).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨m, n, hcoord⟩ := rgPeriodCoordinates_integer B v hv
    have hrepr : rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) = realHex v := by
      calc
        rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) =
            rgTorusPeriodLinearMap B (torusCutCoordinates B (realHex v)) := by rw [hcoord]
        _ = realHex v := rgTorusPeriodMap_cutCoordinates B (realHex v)
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨![m, n], ?_⟩
    calc
      ∑ i, (![m, n] : Fin 2 → ℤ) i • rgTorusPeriodBasis B i =
          rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) := by
            ext <;> simp [Fin.sum_univ_two, rgTorusPeriodBasis_apply,
              rgTorusPeriodLinearMap] <;> push_cast <;> ring
      _ = realHexHom v := hrepr

  · intro hx
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    apply AddSubgroup.mem_map.mpr
    refine ⟨rgTorusPeriodVectorRaw B (f 0) (f 1),
      rgTorusPeriodVectorRaw_mem B _ _, ?_⟩
    calc
      realHexHom (rgTorusPeriodVectorRaw B (f 0) (f 1)) =
          rgTorusPeriodLinearMap B ((f 0 : ℤ) , (f 1 : ℤ)) := by
            ext <;> simp [rgTorusPeriodVectorRaw, rgTorusPeriodLinearMap,
              realHexHom, realHex] <;> push_cast <;> ring
      _ = ∑ i, f i • rgTorusPeriodBasis B i := by
            ext <;> simp [Fin.sum_univ_two, rgTorusPeriodBasis_apply,
              rgTorusPeriodLinearMap] <;> push_cast <;> ring
      _ = x := hf

/-- The continuous period subgroup is countable, since it is the image of
the rank-two integer period lattice. -/
private theorem rgTorusPeriodLattice_countable (B : RGPeriodBasis) :
    Countable ((rgPeriodLattice B).map realHexHom) := by
  let f : HexCoord → (rgPeriodLattice B).map realHexHom := fun mn =>
    ⟨realHexHom (rgTorusPeriodVectorRaw B mn.1 mn.2),
      AddSubgroup.mem_map.mpr
        ⟨rgTorusPeriodVectorRaw B mn.1 mn.2,
          rgTorusPeriodVectorRaw_mem B _ _, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨v, hv, hmap⟩ := AddSubgroup.mem_map.mp hx
    obtain ⟨m, n, hcoord⟩ := rgPeriodCoordinates_integer B v hv
    refine ⟨(m, n), ?_⟩
    apply Subtype.ext
    change realHexHom (rgTorusPeriodVectorRaw B m n) = x
    have hrepr : realHexHom (rgTorusPeriodVectorRaw B m n) = realHexHom v := by
      have hvrepr : rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) = realHex v := by
        calc
          rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) =
              rgTorusPeriodLinearMap B (torusCutCoordinates B (realHex v)) := by rw [hcoord]
          _ = realHex v := rgTorusPeriodMap_cutCoordinates B (realHex v)
      calc
        realHexHom (rgTorusPeriodVectorRaw B m n) =
            rgTorusPeriodLinearMap B ((m : ℝ), (n : ℝ)) := by
            ext <;> simp [rgTorusPeriodVectorRaw, rgTorusPeriodLinearMap,
              realHexHom, realHex] <;> push_cast <;> ring
        _ = realHexHom v := by simpa [realHexHom] using hvrepr
    exact hrepr.trans hmap
  exact hf.countable

/-- The closed period parallelogram is the closed parallelepiped of the real
period basis. -/
theorem rgTorusPeriodParallelogram_eq_parallelepiped (B : RGPeriodBasis) :
    periodParallelogram (B.a, B.c) (B.b, B.d) =
      parallelepiped (rgTorusPeriodBasis B) := by
  ext x
  rw [mem_parallelepiped_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hx⟩
    refine ⟨![a, b], ?_, ?_⟩
    · constructor
      · intro i
        fin_cases i
        · simpa using ha.1
        · simpa using hb.1
      · intro i
        fin_cases i
        · simpa using ha.2
        · simpa using hb.2
    · simpa [Fin.sum_univ_two, rgTorusPeriodBasis_apply, realHex] using hx
  · rintro ⟨f, hf, hx⟩
    refine ⟨f 0, ⟨hf.1 0, hf.2 0⟩, f 1, ⟨hf.1 1, hf.2 1⟩, ?_⟩
    simpa [Fin.sum_univ_two, rgTorusPeriodBasis_apply, realHex] using hx

/-- The half-open period cell is an additive fundamental domain for the
continuous period subgroup of every `RGPeriodBasis`. -/
theorem rgTorusPeriodBasis_fundamentalDomain (B : RGPeriodBasis) :
    IsAddFundamentalDomain ((rgPeriodLattice B).map realHexHom)
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis B)) volume := by
  rw [rgTorusPeriodLattice_eq_zspan]
  exact ZSpan.isAddFundamentalDomain' (rgTorusPeriodBasis B) volume

/-- The quotient-area convention using the closed parallelogram agrees for
every region with the half-open basis fundamental domain. -/
theorem rgTorusArea_eq_halfOpen (T : RGTorusShape)
    (W : Set (RGTorusPlane T)) :
    rgTorusArea T W = diagonalArea
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' W) := by
  unfold rgTorusArea
  rw [rgTorusPeriodParallelogram_eq_parallelepiped]
  unfold diagonalArea
  congr 1
  exact measure_congr ((ZSpan.fundamentalDomain_ae_parallelepiped
    (rgTorusPeriodBasis T.basis) volume).symm.inter
      (Filter.EventuallyEq.refl _ _))

private def rgTorusAreaSaturation (T : RGTorusShape) (S : Set DiagonalPoint) :
    Set DiagonalPoint :=
  ⋃ t : (rgPeriodLattice T.basis).map realHexHom,
    t.val +ᵥ S

private theorem rgTorusArea_preimage_image (T : RGTorusShape)
    (S : Set DiagonalPoint) :
    (rgTorusProjection T) ⁻¹' (rgTorusProjection T '' S) =
      rgTorusAreaSaturation T S := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hmem' : y - x ∈ (rgPeriodLattice T.basis).map realHexHom :=
      QuotientAddGroup.eq_iff_sub_mem.mp hxy
    have hmem : x - y ∈ (rgPeriodLattice T.basis).map realHexHom := by
      simpa using ((rgPeriodLattice T.basis).map realHexHom).neg_mem hmem'
    refine Set.mem_iUnion.mpr ⟨⟨x - y, hmem⟩, ?_⟩
    exact ⟨y, hy, by change (x - y) + y = x; abel⟩
  · intro hx
    obtain ⟨t, y, hy, hxy⟩ := Set.mem_iUnion.mp hx
    refine ⟨y, hy, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have heq : y - x = -t.val := by
      have hxy' : t.val + y = x := hxy
      calc
        y - x = y - (t.val + y) := by rw [hxy']
        _ = -t.val := by abel
    rw [heq]
    exact AddSubgroup.neg_mem _ t.property

private theorem rgTorusAreaSaturation_eq_iUnion (T : RGTorusShape)
    (S : Set DiagonalPoint) :
    ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        rgTorusAreaSaturation T S =
      ⋃ t : (rgPeriodLattice T.basis).map realHexHom,
        (t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) := by
  ext x
  simp only [rgTorusAreaSaturation, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_vadd_set]
  constructor
  · rintro ⟨hx, t, y, hy, hxy⟩
    exact ⟨t, ⟨y, hy, hxy⟩, hx⟩
  · rintro ⟨t, ⟨y, hy, hxy⟩, hx⟩
    exact ⟨hx, t, y, hy, hxy⟩

/-- Projection to the quotient cannot increase diagonal area, uniformly in
the (not necessarily physical) RG period basis. -/
theorem rgTorusArea_projection_le (T : RGTorusShape) (S : Set DiagonalPoint) :
    rgTorusArea T (rgTorusProjection T '' S) ≤ diagonalArea S := by
  rw [rgTorusArea_eq_halfOpen, rgTorusArea_preimage_image,
    rgTorusAreaSaturation_eq_iUnion]
  unfold diagonalArea
  have hFD := rgTorusPeriodBasis_fundamentalDomain T.basis
  have hcount : Countable ((rgPeriodLattice T.basis).map realHexHom) :=
    rgTorusPeriodLattice_countable T.basis
  letI := hcount
  have hvol : volume
      (⋃ t : (rgPeriodLattice T.basis).map realHexHom,
        (t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)) ≤
      volume S := by
    calc
      _ ≤ ∑' t : (rgPeriodLattice T.basis).map realHexHom,
          volume ((t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)) :=
        measure_iUnion_le (fun t : (rgPeriodLattice T.basis).map realHexHom =>
          (t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis))
      _ = volume S := (hFD.measure_eq_tsum S).symm
  exact mul_le_mul' le_rfl hvol

/-- An injectively projected measurable cell retains its exact diagonal
area under `rgTorusArea`. -/
theorem rgTorusArea_projection_eq (T : RGTorusShape) (S : Set DiagonalPoint)
    (hS : MeasurableSet S)
    (hinj : Set.InjOn (rgTorusProjection T) S) :
    rgTorusArea T (rgTorusProjection T '' S) = diagonalArea S := by
  rw [rgTorusArea_eq_halfOpen, rgTorusArea_preimage_image,
    rgTorusAreaSaturation_eq_iUnion]
  unfold diagonalArea
  have hFD := rgTorusPeriodBasis_fundamentalDomain T.basis
  have hcount : Countable ((rgPeriodLattice T.basis).map realHexHom) :=
    rgTorusPeriodLattice_countable T.basis
  letI := hcount
  have hpair : Pairwise fun t u : (rgPeriodLattice T.basis).map realHexHom =>
      AEDisjoint volume
        ((t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis))
        ((u.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)) := by
    intro t u htu
    apply (Set.disjoint_left.mpr ?_).aedisjoint
    rintro x ⟨⟨y, hy, hyt⟩, hxF⟩ ⟨⟨z, hz, hzu⟩, _⟩
    have hyz : y = z := by
      apply hinj hy hz
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hdiff : y - z = u.val - t.val := by
        have hyt' : t.val + y = x := hyt
        have hzu' : u.val + z = x := hzu
        apply Prod.ext
        · have hy := congrArg Prod.fst hyt'
          have hz := congrArg Prod.fst hzu'
          dsimp at hy hz ⊢
          linarith
        · have hy := congrArg Prod.snd hyt'
          have hz := congrArg Prod.snd hzu'
          dsimp at hy hz ⊢
          linarith
      rw [hdiff]
      exact ((rgPeriodLattice T.basis).map realHexHom).sub_mem u.property t.property
    subst z
    apply htu
    apply Subtype.ext
    have hyt' : t.val + y = x := hyt
    have hzu' : u.val + y = x := hzu
    exact add_right_cancel (hyt'.trans hzu'.symm)
  have hmeas : ∀ t : (rgPeriodLattice T.basis).map realHexHom,
      NullMeasurableSet
        ((t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)) volume := by
    intro t
    exact ((hS.const_vadd t.val).nullMeasurableSet).inter hFD.nullMeasurableSet
  calc
    ENNReal.ofReal (1 / Real.sqrt 3) *
        volume (⋃ t : (rgPeriodLattice T.basis).map realHexHom,
          (t.val +ᵥ S) ∩ ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis))
        = ENNReal.ofReal (1 / Real.sqrt 3) * volume S := by
          congr 1
          rw [MeasureTheory.measure_iUnion₀ hpair hmeas]
          exact (hFD.measure_eq_tsum S).symm
    _ = diagonalArea S := rfl

/-- The intersection of a torus pattern's covered region with the canonical
fundamental-cell representatives is measurable. It is a countable union of
period translates of compact lozenges (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCoveredRegion_halfOpenCell_measurable
    (T : RGTorusShape) (P : RGTorusPattern T) :
    MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P) := by
  classical
  let F := ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)
  have hF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
  have hcount : Countable ((rgPeriodLattice T.basis).map realHexHom) :=
    rgTorusPeriodLattice_countable T.basis
  letI := hcount
  have htriangle (v : HexVertex) : MeasurableSet (triangleRegion v) :=
    (isCompact_triangleRegion v).measurableSet
  have hlozenge (e : HexVertex × HexVertex) : MeasurableSet (lozengeRegion e) :=
    (htriangle e.1).union (htriangle e.2)
  have hprojected (e : HexVertex × HexVertex) :
      MeasurableSet (F ∩ (rgTorusProjection T) ⁻¹'
        (rgTorusProjection T '' lozengeRegion e)) := by
    rw [rgTorusArea_preimage_image T (lozengeRegion e),
      rgTorusAreaSaturation_eq_iUnion]
    exact MeasurableSet.iUnion fun t =>
      (hlozenge e).const_vadd t.val |>.inter hF
  have hforEdge (e : RGTorusEdgeOrbit T) :
      MeasurableSet (F ∩ {x : DiagonalPoint |
        ∃ p : HexCoord,
          quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
          rgTorusProjection T x ∈
            rgTorusProjection T '' lozengeRegion
              (blackVertex p, lozengeNeighbor (blackVertex p) e.2)}) := by
    let I : Set HexCoord :=
      {p | quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1}
    letI : Countable I := by infer_instance
    have hEq : {x : DiagonalPoint |
        ∃ p : HexCoord,
          quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
          rgTorusProjection T x ∈
            rgTorusProjection T '' lozengeRegion
              (blackVertex p, lozengeNeighbor (blackVertex p) e.2)} =
        ⋃ p : I, (rgTorusProjection T) ⁻¹'
          (rgTorusProjection T '' lozengeRegion
            (blackVertex p.1, lozengeNeighbor (blackVertex p.1) e.2)) := by
      ext x
      simp [I]
    rw [hEq, Set.inter_iUnion]
    exact MeasurableSet.iUnion fun p => hprojected
      (blackVertex p.1, lozengeNeighbor (blackVertex p.1) e.2)
  have hrewrite :
      F ∩ (rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P =
        ⋃ e ∈ P.1, F ∩ {x : DiagonalPoint |
          ∃ p : HexCoord,
            quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
            rgTorusProjection T x ∈
              rgTorusProjection T '' lozengeRegion
                (blackVertex p, lozengeNeighbor (blackVertex p) e.2)} := by
    ext x
    simp [rgTorusCoveredRegion]
  rw [hrewrite]
  exact Finset.measurableSet_biUnion P.1 fun e he => hforEdge e

/-- Area averaging on a quotient torus: a translated period cut can be
chosen so that the part of any measurable quotient region inside a physical
boundary strip of width `κ` is at most `12 H κ / scale` times its area
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusArea_cutBoundary_some_phase
    (T : RGTorusShape) (H : ℝ) (hH : 0 ≤ H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (W : Set (RGTorusPlane T))
    (hW : MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' W))
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ τ : TorusCutPhase,
      rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) ≤
        ENNReal.ofReal (12 * H * κ / (T.scale : ℝ)) * rgTorusArea T W := by
  classical
  let F := ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)
  let S : Set DiagonalPoint := F ∩ (rgTorusProjection T) ⁻¹' W
  have hS : MeasurableSet S := by simpa [S, F] using hW
  have hδ : 0 ≤ 3 * H * κ / (T.scale : ℝ) := by
    positivity
  obtain ⟨τ, haverage⟩ := torusCut_areaAverage_badRegion T.basis S
    (3 * H * κ / (T.scale : ℝ)) hδ hS
  have hsubset :
      F ∩ (rgTorusProjection T) ⁻¹'
        (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) ⊆
      torusCutBadSlice T.basis S (3 * H * κ / (T.scale : ℝ)) τ := by
    intro x hx
    rcases hx with ⟨hxF, hxW, hxnear⟩
    obtain ⟨y, hprojxy, hyLayer⟩ := hxnear
    have hperiod : y - x ∈ (rgPeriodLattice T.basis).map realHexHom :=
      QuotientAddGroup.eq_iff_sub_mem.mp hprojxy
    obtain ⟨p, hp, hmap⟩ := AddSubgroup.mem_map.mp hperiod
    have hdiff : realHex p = y - x := by
      simpa [realHexHom] using hmap
    have hyEq : y = x + realHex p := by
      calc
        y = (y - x) + x := by abel
        _ = realHex p + x := by rw [hdiff]
        _ = x + realHex p := by abel
    have hperiodic := torusCutBoundaryLayer_add_period T.basis p hp x τ κ
    have hxLayer : x ∈ torusCutBoundaryLayer T.basis τ κ := by
      exact hperiodic.mp (by simpa [hyEq] using hyLayer)
    have hstrips := torusCutBoundaryLayer_subset_strips T H κ hH hshape τ x hxLayer
    change x ∈ S ∧ _
    refine ⟨⟨hxF, hxW⟩, ?_⟩
    exact hstrips
  have hcut :
      rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) =
        ENNReal.ofReal (1 / Real.sqrt 3) *
          volume (F ∩ (rgTorusProjection T) ⁻¹'
            (W ∩ rgTorusCutBoundaryNeighborhood T τ κ)) := by
    rw [rgTorusArea_eq_halfOpen]
    rfl
  have hwhole : rgTorusArea T W = diagonalArea S := by
    simpa [S, F] using rgTorusArea_eq_halfOpen T W
  have hvol : volume
      (F ∩ (rgTorusProjection T) ⁻¹'
        (W ∩ rgTorusCutBoundaryNeighborhood T τ κ)) ≤
      volume (torusCutBadSlice T.basis S
        (3 * H * κ / (T.scale : ℝ)) τ) := measure_mono hsubset
  have hbound :
      diagonalArea (F ∩ (rgTorusProjection T) ⁻¹'
          (W ∩ rgTorusCutBoundaryNeighborhood T τ κ)) ≤
        ENNReal.ofReal (4 * (3 * H * κ / (T.scale : ℝ))) * diagonalArea S := by
    unfold diagonalArea
    calc
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
          volume (torusCutBadSlice T.basis S
            (3 * H * κ / (T.scale : ℝ)) τ) :=
        mul_le_mul' le_rfl hvol
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
          (ENNReal.ofReal (4 * (3 * H * κ / (T.scale : ℝ))) * volume S) :=
        mul_le_mul' le_rfl haverage
      _ = ENNReal.ofReal (4 * (3 * H * κ / (T.scale : ℝ))) *
          diagonalArea S := by
        unfold diagonalArea
        ring
  refine ⟨τ, ?_⟩
  rw [hcut, hwhole]
  have hcoef : 4 * (3 * H * κ / (T.scale : ℝ)) =
      12 * H * κ / (T.scale : ℝ) := by ring
  simpa [diagonalArea, hcoef] using hbound

/-- Translating a vertex inset by an integer lattice vector translates the
owning vertex by the same vector. -/
theorem coverageInset_translate (t : HexCoord) (v : HexVertex) (x : DiagonalPoint) :
    x + realHex t ∈ coverageInset (translateHex t v) ↔ x ∈ coverageInset v := by
  simp only [coverageInset, Set.mem_prod, Set.mem_Icc, translateHex,
    Prod.fst_add, Prod.snd_add, realHex, Int.cast_add]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Quotient projection is injective on every single fixed-area inset. -/
theorem rgTorusProjection_injOn_coverageInset (T : RGTorusShape) (v : HexVertex) :
    Set.InjOn (rgTorusProjection T) (coverageInset v) := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨w, hw, hreal⟩ := AddSubgroup.mem_map.mp hperiod
  have hwidth₁ : |x.1 - y.1| ≤ 1 / 4 := by
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    cases hb : v.2
    · simp only [coverageInset, hb, Bool.false_eq_true, ↓reduceIte] at hx₁ hy₁
      apply abs_le.mpr
      constructor <;> nlinarith [hx₁.1, hx₁.2, hy₁.1, hy₁.2]
    · simp only [coverageInset, hb, ↓reduceIte] at hx₁ hy₁
      apply abs_le.mpr
      constructor <;> nlinarith [hx₁.1, hx₁.2, hy₁.1, hy₁.2]
  have hwidth₂ : |x.2 - y.2| ≤ 1 / 4 := by
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    cases hb : v.2
    · simp only [coverageInset, hb, Bool.false_eq_true, ↓reduceIte] at hx₂ hy₂
      apply abs_le.mpr
      constructor <;> nlinarith [hx₂.1, hx₂.2, hy₂.1, hy₂.2]
    · simp only [coverageInset, hb, ↓reduceIte] at hx₂ hy₂
      apply abs_le.mpr
      constructor <;> nlinarith [hx₂.1, hx₂.2, hy₂.1, hy₂.2]
  have hreal' : realHex w = x - y := by
    simpa [realHexHom] using hreal
  have hw₁ : |(w.1 : ℝ)| < 1 := by
    have hcast : (w.1 : ℝ) = x.1 - y.1 := by
      simpa [realHex] using congrArg Prod.fst hreal'
    rw [hcast]
    have hle := abs_le.mp hwidth₁
    have hone : (1 / 4 : ℝ) < 1 := by norm_num
    exact lt_of_le_of_lt (abs_le.mpr hle) hone
  have hw₂ : |(w.2 : ℝ)| < 1 := by
    have hcast : (w.2 : ℝ) = x.2 - y.2 := by
      simpa [realHex] using congrArg Prod.snd hreal'
    rw [hcast]
    have hle := abs_le.mp hwidth₂
    have hone : (1 / 4 : ℝ) < 1 := by norm_num
    exact lt_of_le_of_lt (abs_le.mpr hle) hone
  have hw₁' : |w.1| < (1 : ℤ) := by exact_mod_cast hw₁
  have hw₂' : |w.2| < (1 : ℤ) := by exact_mod_cast hw₂
  have hw₁₀ : w.1 = 0 := Int.abs_lt_one_iff.mp hw₁'
  have hw₂₀ : w.2 = 0 := Int.abs_lt_one_iff.mp hw₂'
  have hxy' : x.1 - y.1 = 0 := by
    have h := congrArg Prod.fst hreal'
    change (w.1 : ℝ) = x.1 - y.1 at h
    have hzero : (w.1 : ℝ) = 0 := by exact_mod_cast hw₁₀
    rw [hzero] at h
    linarith
  have hxy'' : x.2 - y.2 = 0 := by
    have h := congrArg Prod.snd hreal'
    change (w.2 : ℝ) = x.2 - y.2 at h
    have hzero : (w.2 : ℝ) = 0 := by exact_mod_cast hw₂₀
    rw [hzero] at h
    linarith
  exact Prod.ext (sub_eq_zero.mp hxy') (sub_eq_zero.mp hxy'')

/-- The image of one quotient vertex's inset has exactly the fixed
positive area `a₀ = (1/√3)(1/16)`, independent of the period shape. -/
theorem rgTorusArea_vertexInset (T : RGTorusShape) (v : HexVertex) :
    rgTorusArea T
      (rgTorusProjection T '' coverageInset v) =
        ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) := by
  rw [rgTorusArea_projection_eq T (coverageInset v)
    (measurableSet_coverageInset v) (rgTorusProjection_injOn_coverageInset T v)]
  rw [diagonalArea, volume_coverageInset]

/-- The planar insets owned by a finite set of quotient triangles. -/
noncomputable def rgTorusVertexInsetLiftUnion (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) : Set DiagonalPoint :=
  ⋃ v ∈ V, coverageInset
    (quotientHexRepresentative (rgPeriodLattice T.basis) v)

/-- The quotient region made from the fixed-area inset of each vertex in a
finite set. -/
noncomputable def rgTorusVertexInsetUnion (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    Set (RGTorusPlane T) :=
  rgTorusProjection T '' rgTorusVertexInsetLiftUnion T V

private theorem rgTorusProjection_no_crossing_insets (T : RGTorusShape)
    {v w : HexVertex}
    (hvw : quotientHex (rgPeriodLattice T.basis) v ≠
      quotientHex (rgPeriodLattice T.basis) w)
    {x y : DiagonalPoint} (hx : x ∈ coverageInset v)
    (hy : y ∈ coverageInset w)
    (hxy : rgTorusProjection T x = rgTorusProjection T y) : False := by
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨t, ht, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hreal : realHex t = x - y := by simpa [realHexHom] using hmap
  have hytranslate : y = x + realHex (-t) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hreal
      dsimp [realHex] at h ⊢
      simp only [Int.cast_neg]
      linarith
    · have h := congrArg Prod.snd hreal
      dsimp [realHex] at h ⊢
      simp only [Int.cast_neg]
      linarith
  have hy' : y ∈ coverageInset (translateHex (-t) v) := by
    rw [hytranslate]
    exact (coverageInset_translate (-t) v x).2 hx
  have hvw' : translateHex (-t) v = w :=
    coverageInset_unique hy' (coverageInset_subset w hy)
  have hquot : quotientHex (rgPeriodLattice T.basis)
      (translateHex (-t) v) = quotientHex (rgPeriodLattice T.basis) v :=
    quotientHex_translate_period ((rgPeriodLattice T.basis).neg_mem ht) v
  apply hvw
  calc
    quotientHex (rgPeriodLattice T.basis) v =
        quotientHex (rgPeriodLattice T.basis) (translateHex (-t) v) := hquot.symm
    _ = quotientHex (rgPeriodLattice T.basis) w := congrArg _ hvw'

/-- The projection is injective on a finite union of quotient vertex insets.
Thus the per-vertex area identity can be summed without a boundary error. -/
theorem rgTorusProjection_injOn_vertexInsetLiftUnion (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    Set.InjOn (rgTorusProjection T) (rgTorusVertexInsetLiftUnion T V) := by
  classical
  intro x hx y hy hxy
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp hy
  by_cases hvw : v = w
  · subst w
    exact rgTorusProjection_injOn_coverageInset T
      (quotientHexRepresentative (rgPeriodLattice T.basis) v) hxv hyw hxy
  · have hquot : quotientHex (rgPeriodLattice T.basis)
        (quotientHexRepresentative (rgPeriodLattice T.basis) v) ≠
      quotientHex (rgPeriodLattice T.basis)
        (quotientHexRepresentative (rgPeriodLattice T.basis) w) := by
      simpa only [quotientHexRepresentative_spec] using hvw
    exact False.elim (rgTorusProjection_no_crossing_insets T hquot hxv hyw hxy)

/-- Exact generic vertex counting bridge: the disjoint quotient insets of a
finite set of vertices have area `a₀` times the vertex count. This holds for
every full-rank period basis and has no cut-boundary error. -/
theorem rgTorusArea_vertexInsetUnion (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    rgTorusArea T (rgTorusVertexInsetUnion T V) =
      (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) * V.card := by
  classical
  let U := rgTorusVertexInsetLiftUnion T V
  have hmeas : MeasurableSet U := by
    dsimp [U, rgTorusVertexInsetLiftUnion]
    exact Finset.measurableSet_biUnion V (fun v hv =>
      measurableSet_coverageInset (quotientHexRepresentative (rgPeriodLattice T.basis) v))
  have hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      Disjoint
        (coverageInset (quotientHexRepresentative (rgPeriodLattice T.basis) v))
        (coverageInset (quotientHexRepresentative (rgPeriodLattice T.basis) w)) := by
    intro v hv w hw hvw
    apply coverageInset_disjoint
    intro hrep
    apply hvw
    calc
      v = quotientHex (rgPeriodLattice T.basis)
          (quotientHexRepresentative (rgPeriodLattice T.basis) v) :=
            (quotientHexRepresentative_spec _ _).symm
      _ = quotientHex (rgPeriodLattice T.basis)
          (quotientHexRepresentative (rgPeriodLattice T.basis) w) := congrArg _ hrep
      _ = w := quotientHexRepresentative_spec _ _
  have hvol : volume U = ENNReal.ofReal (1 / 16) * V.card := by
    dsimp [U, rgTorusVertexInsetLiftUnion]
    calc
      volume (⋃ v ∈ V, coverageInset
          (quotientHexRepresentative (rgPeriodLattice T.basis) v)) =
          ∑ v ∈ V, volume
            (coverageInset (quotientHexRepresentative (rgPeriodLattice T.basis) v)) := by
              exact measure_biUnion_finset
                (fun v hv w hw hvw => hdisj v hv w hw hvw)
                (fun v hv => measurableSet_coverageInset _)
      _ = ENNReal.ofReal (1 / 16) * V.card := by
            simp [volume_coverageInset, mul_comm]
  change rgTorusArea T (rgTorusProjection T '' U) = _
  rw [rgTorusArea_projection_eq T U hmeas
    (rgTorusProjection_injOn_vertexInsetLiftUnion T V)]
  unfold diagonalArea
  rw [hvol]
  ring

/-- Convert any real cardinality bound on quotient vertices into the
corresponding quotient-area bound for their owning cells. -/
theorem rgTorusArea_vertexInsetUnion_le_of_card (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (B : ℝ) (hB : 0 ≤ B) (hcard : (V.card : ℝ) ≤ B) :
    rgTorusArea T (rgTorusVertexInsetUnion T V) ≤
      (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) * ENNReal.ofReal B := by
  rw [rgTorusArea_vertexInsetUnion]
  have hcard' : ENNReal.ofReal (V.card : ℝ) ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal hcard
  have hcast : (V.card : ENNReal) = ENNReal.ofReal (V.card : ℝ) := by
    simp
  rw [hcast]
  exact mul_le_mul' le_rfl hcard'

/-- The quotient image of the closed triangle owned by a quotient honeycomb
vertex, using its canonical representative. -/
@[expose] def rgTorusTriangleCell (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) : Set (RGTorusPlane T) :=
  rgTorusProjection T '' triangleRegion (quotientHexRepresentative
    (rgPeriodLattice T.basis) v)

/-- The fixed cell-area upper bound holds on every RG quotient, including
cells that meet a fundamental-domain boundary. -/
theorem rgTorusArea_triangleCell_le (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    rgTorusArea T (rgTorusTriangleCell T v) ≤ ENNReal.ofReal (1 / Real.sqrt 3) := by
  apply (rgTorusArea_projection_le T _).trans
  unfold diagonalArea
  simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.sqrt 3)))
    (volume_triangleRegion_le_one
      (quotientHexRepresentative (rgPeriodLattice T.basis) v))

/-- The area of a finite union of quotient regions is at most the sum of
their quotient areas. -/
theorem rgTorusArea_biUnion_le {ι : Type} (T : RGTorusShape)
    (V : Finset ι) (W : ι → Set (RGTorusPlane T)) :
    rgTorusArea T (⋃ v ∈ (V : Set ι), W v) ≤ ∑ v ∈ V, rgTorusArea T (W v) := by
  let F := ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis)
  have harea (v : ι) : rgTorusArea T (W v) =
      ENNReal.ofReal (1 / Real.sqrt 3) *
        volume (F ∩ (rgTorusProjection T) ⁻¹' W v) := by
    rw [rgTorusArea_eq_halfOpen]
    rfl
  have hset : F ∩ (rgTorusProjection T) ⁻¹' (⋃ v ∈ (V : Set ι), W v) =
      ⋃ v ∈ V, F ∩ (rgTorusProjection T) ⁻¹' W v := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hxF, v, hv, hxW⟩
      exact ⟨v, hv, hxF, hxW⟩
    · rintro ⟨v, hv, hxF, hxW⟩
      exact ⟨hxF, v, hv, hxW⟩
  rw [rgTorusArea_eq_halfOpen]
  change ENNReal.ofReal (1 / Real.sqrt 3) *
      volume (F ∩ (rgTorusProjection T) ⁻¹' (⋃ v ∈ (V : Set ι), W v)) ≤ _
  rw [hset]
  calc
    ENNReal.ofReal (1 / Real.sqrt 3) *
        volume (⋃ v ∈ V, F ∩ (rgTorusProjection T) ⁻¹' W v)
      ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
          ∑ v ∈ V, volume (F ∩ (rgTorusProjection T) ⁻¹' W v) :=
        mul_le_mul' le_rfl (measure_biUnion_finset_le V _)
    _ = ∑ v ∈ V,
        ENNReal.ofReal (1 / Real.sqrt 3) *
          volume (F ∩ (rgTorusProjection T) ⁻¹' W v) := by
        rw [Finset.mul_sum]
    _ = ∑ v ∈ V, rgTorusArea T (W v) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← harea v]

/-- The quotient area of a finite family of vertex cells is bounded by the
maximum cell area times its vertex count. This is the upper counting bridge
used to convert boundary-cut vertex loss into area loss. -/
theorem rgTorusArea_triangleCellUnion_le (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    rgTorusArea T (⋃ v ∈ (V : Set _), rgTorusTriangleCell T v) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * V.card := by
  calc
    _ ≤ ∑ v ∈ V, rgTorusArea T (rgTorusTriangleCell T v) :=
      rgTorusArea_biUnion_le T V (rgTorusTriangleCell T)
    _ ≤ ∑ _v ∈ V, ENNReal.ofReal (1 / Real.sqrt 3) :=
      Finset.sum_le_sum fun v _ => rgTorusArea_triangleCell_le T v
    _ = _ := by simp [mul_comm]

end TiltedIsing.Impl.RG

end

/-!
### `torusCut_areaAverage_badRegion`

Lean statement, verbatim:

```lean
theorem torusCut_areaAverage_badRegion
    (B : RGPeriodBasis) (W : Set DiagonalPoint) (δ : ℝ) (hδ : 0 ≤ δ)
    (hW : MeasurableSet W) :
    ∃ τ : TorusCutPhase,
      volume (torusCutBadSlice B W δ τ) ≤
        ENNReal.ofReal (4 * δ) * volume W
```

* Period basis and region: `B` and measurable `W` specify the geometry being cut.
* Strip width: `δ` and `hδ` give the nonnegative width in inverse period coordinates.
* Selected translate: `τ` is chosen by averaging over the normalized Haar phases.
* Area loss: the conclusion bounds the strip intersection by its pointwise probability `4δ` times `volume W`.
* Source mapping: area-based translated-boundary loss used in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statements

### `rgTorusArea_projection_le`

Lean statement, verbatim:

```lean
theorem rgTorusArea_projection_le (T : RGTorusShape) (S : Set DiagonalPoint) :
    rgTorusArea T (rgTorusProjection T '' S) ≤ diagonalArea S
```

* Torus quotient: `T` selects the general `rgPeriodLattice T.basis` quotient.
* Covering-plane set: `S` is the arbitrary set projected to that quotient.
* Conclusion: the projected quotient area is at most its planar diagonal area.

### `rgTorusArea_projection_eq`

Lean statement, verbatim:

```lean
theorem rgTorusArea_projection_eq (T : RGTorusShape) (S : Set DiagonalPoint)
    (hS : MeasurableSet S)
    (hinj : Set.InjOn (rgTorusProjection T) S) :
    rgTorusArea T (rgTorusProjection T '' S) = diagonalArea S
```

* Torus quotient: `T` determines the RG period lattice.
* Cell and measurability: `S` and `hS` give the covering-plane cell.
* Unique quotient projection: `hinj` states that this cell does not wrap over itself.
* Conclusion: its quotient area equals its exact diagonal area.

### `rgTorusProjection_injOn_coverageInset`

Lean statement, verbatim:

```lean
theorem rgTorusProjection_injOn_coverageInset (T : RGTorusShape) (v : HexVertex) :
    Set.InjOn (rgTorusProjection T) (coverageInset v)
```

* Quotient period lattice: `T`.
* Owning honeycomb vertex: `v` fixes one inset rectangle.
* Conclusion: distinct points in that inset cannot differ by a nonzero integer period.

### `rgTorusArea_vertexInset`

Lean statement, verbatim:

```lean
theorem rgTorusArea_vertexInset (T : RGTorusShape) (v : HexVertex) :
    rgTorusArea T
      (rgTorusProjection T '' coverageInset v) =
        ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)
```

* Torus quotient: `T` allows arbitrary full-rank RG periods.
* Vertex cell: `coverageInset v` is the measurable cell with area `1/16` in lattice coordinates.
* Conclusion: projection preserves the fixed physical diagonal area `(1/√3)(1/16)` exactly.

### `rgTorusArea_vertexInsetUnion`

Lean statement, verbatim:

```lean
theorem rgTorusArea_vertexInsetUnion (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    rgTorusArea T (rgTorusVertexInsetUnion T V) =
      (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) * V.card
```

* Torus shape: `T` gives an arbitrary full-rank RG period basis.
* Finite vertex family: `V` is a set of quotient honeycomb triangles.
* Owning cells: `rgTorusVertexInsetLiftUnion` chooses one planar representative per quotient triangle and its fixed-area inset.
* Conclusion: the projected union has exactly the fixed cell area times the quotient vertex count, with no cut error.

### `rgTorusArea_vertexInsetUnion_le_of_card`

Lean statement, verbatim:

```lean
theorem rgTorusArea_vertexInsetUnion_le_of_card (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (B : ℝ) (hB : 0 ≤ B) (hcard : (V.card : ℝ) ≤ B) :
    rgTorusArea T (rgTorusVertexInsetUnion T V) ≤
      (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) * ENNReal.ofReal B
```

* Torus shape and quotient support: `T` and `V` choose the finite vertex family.
* Candidate real bound: `B` is required nonnegative by `hB`.
* Cardinality estimate: `hcard` bounds the real vertex count by `B`.
* Conclusion: the cell-union area is bounded by the fixed area per vertex times `B`.

### `rgTorusArea_triangleCell_le`

Lean statement, verbatim:

```lean
theorem rgTorusArea_triangleCell_le (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    rgTorusArea T (rgTorusTriangleCell T v) ≤ ENNReal.ofReal (1 / Real.sqrt 3)
```

* Quotient torus: `T` determines the period lattice and area.
* Owned quotient triangle: `v` selects its canonical representative cell.
* Conclusion: the quotient area of the projected triangle is at most one cell's maximal area.

### `rgTorusArea_biUnion_le`

Lean statement, verbatim:

```lean
theorem rgTorusArea_biUnion_le {ι : Type} (T : RGTorusShape)
    (V : Finset ι) (W : ι → Set (RGTorusPlane T)) :
    rgTorusArea T (⋃ v ∈ (V : Set ι), W v) ≤ ∑ v ∈ V, rgTorusArea T (W v)
```

* Quotient torus: `T` fixes the common area convention.
* Finite family: `V` indexes the regions `W v`.
* Conclusion: area of their quotient union is bounded by the sum of their areas.

### `rgTorusArea_triangleCellUnion_le`

Lean statement, verbatim:

```lean
theorem rgTorusArea_triangleCellUnion_le (T : RGTorusShape)
    (V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    rgTorusArea T (⋃ v ∈ (V : Set _), rgTorusTriangleCell T v) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * V.card
```

* Finite quotient vertices: `V` selects the triangles in the union.
* Conclusion: their union area is at most the maximum single-cell area times the vertex count.

### `rgTorusArea_cutBoundary_some_phase`

Lean statement, verbatim:

```lean
theorem rgTorusArea_cutBoundary_some_phase
    (T : RGTorusShape) (H : ℝ) (hH : 0 ≤ H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (W : Set (RGTorusPlane T))
    (hW : MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' W))
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ τ : TorusCutPhase,
      rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) ≤
        ENNReal.ofReal (12 * H * κ / (T.scale : ℝ)) * rgTorusArea T W
```

* Torus and shape bound: `T`, `H`, `hH`, and `hshape` give the inverse period-coordinate bound.
* Quotient region: `W` is measured in `rgTorusArea`; `hW` records measurability of its representative in the canonical half-open cell.
* Physical strip width: `κ` and `hκ` specify the metric width around the translated cut.
* Selected cut: `τ` is chosen by averaging over the two uniform period phases.
* Area loss: the conclusion bounds the quotient area in the cut boundary neighborhood by `12 H κ / T.scale` times the region area.

### `rgTorusCoveredRegion_halfOpenCell_measurable`

Lean statement, verbatim:

```lean
theorem rgTorusCoveredRegion_halfOpenCell_measurable
    (T : RGTorusShape) (P : RGTorusPattern T) :
    MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P)
```

* Torus and pattern: `T` and its finite edge-orbit pattern `P` specify the covered quotient region.
* Fundamental-cell representative: the set is restricted to the canonical half-open basis domain.
* Measurability: the representative is a countable union of period translates of compact lozenges.

-/
