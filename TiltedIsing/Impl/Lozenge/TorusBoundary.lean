-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusGeometry
public import TiltedIsing.Impl.Lozenge.GeometryBoundary
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Periodic nearest-center contraction

The translation and disjointness steps in the proof of Lemma 3.9 [`lem:periodic-unions`].
The covering plane is the orthonormal Euclidean realization of the
same diagonal geometry. This file does not replace quotient area by infinite
covering-plane area.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric
open scoped Pointwise

/-- Nearest-center cells for a periodically lifted family of centers.
The center set includes every period translate, not just representatives. -/
def periodicNearestCell (centers : Set GeometryPlane) (c : GeometryPlane) : Set GeometryPlane :=
  {x | ∀ d ∈ centers, dist x c ≤ dist x d}

/-- Periodicity of a lifted family of centers. -/
def PeriodicCenters (L : AddSubgroup GeometryPlane) (centers : Set GeometryPlane) : Prop :=
  ∀ (t : L) (c : GeometryPlane), c+t.val ∈ centers ↔ c ∈ centers

/-- Nearest-center cells commute with every period translation. -/
theorem periodicNearestCell_translate (L : AddSubgroup GeometryPlane)
    (centers : Set GeometryPlane) (hcenters : PeriodicCenters L centers)
    (t : L) (c x : GeometryPlane) :
    x+t.val ∈ periodicNearestCell centers (c+t.val) ↔ x ∈ periodicNearestCell centers c := by
  constructor
  · intro h d hd
    have hd' := (hcenters t d).mpr hd
    simpa only [dist_add_right] using h (d+t.val) hd'
  · intro h d hd
    have hd' : d-t.val ∈ centers := by
      have he := hcenters t (d-t.val)
      apply he.mp
      simpa only [sub_add_cancel] using hd
    have h' := h (d-t.val) hd'
    have heq : dist (x+t.val) d = dist x (d-t.val) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    simpa only [dist_add_right, heq] using h'

/-- Strict contraction toward a nearest center makes that center uniquely nearest. -/
theorem periodicNearestCell_contract_strict {centers : Set GeometryPlane}
    {c d x : GeometryPlane} {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : x ∈ periodicNearestCell centers c) (hd : d ∈ centers) (hcd : c ≠ d) :
    dist (AffineMap.homothety c a x) c < dist (AffineMap.homothety c a x) d := by
  have hnear := hx d hd
  have hidentity :
      dist (AffineMap.homothety c a x) d ^ 2 -
        dist (AffineMap.homothety c a x) c ^ 2 =
      a * (dist x d ^ 2 - dist x c ^ 2) + (1-a) * dist c d ^ 2 := by
    simp only [dist_eq_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, abs_of_pos ha]
    rw [real_inner_comm d c]
    ring
  have hpos : 0 < (1-a) * dist c d ^ 2 :=
    mul_pos (sub_pos.mpr ha1) (sq_pos_of_pos (dist_pos.mpr hcd))
  have hnonneg : 0 ≤ a * (dist x d ^ 2-dist x c ^ 2) :=
    mul_nonneg ha.le (sub_nonneg.mpr (sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hnear))
  nlinarith [dist_nonneg (x := AffineMap.homothety c a x) (y := c),
    dist_nonneg (x := AffineMap.homothety c a x) (y := d)]

/-- Contraction itself commutes with translating the center and its piece. -/
theorem homothety_translate (c x t : GeometryPlane) (a : ℝ) :
    AffineMap.homothety (c+t) a (x+t) = AffineMap.homothety c a x+t := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_add_right_eq_sub]
  abel

/-- Contracted pieces of distinct quotient centers remain disjoint on the quotient.
There is no restriction to contractible unions of balls. -/
theorem periodicNearestCell_quotient_disjoint (L : AddSubgroup GeometryPlane)
    (centers : Set GeometryPlane) (hcenters : PeriodicCenters L centers)
    {c d : GeometryPlane} (hc : c ∈ centers) (hd : d ∈ centers)
    (hcd : (QuotientAddGroup.mk c : GeometryPlane ⧸ L) ≠ QuotientAddGroup.mk d)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Disjoint
      ((QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) ''
        (AffineMap.homothety c a '' periodicNearestCell centers c))
      ((QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) ''
        (AffineMap.homothety d a '' periodicNearestCell centers d)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,⟨x,hx,rfl⟩,hu⟩ ⟨v,⟨y,hy,rfl⟩,hv⟩
  have he := QuotientAddGroup.eq_iff_sub_mem.mp (hu.trans hv.symm)
  let t : L := ⟨AffineMap.homothety c a x-AffineMap.homothety d a y, he⟩
  have heq : AffineMap.homothety (d+t.val) a (y+t.val) =
      AffineMap.homothety c a x := by
    rw [homothety_translate]
    dsimp [t]
    abel
  have hne : c ≠ d+t.val := by
    intro h
    apply hcd
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [h, add_sub_cancel_left]
    exact t.property
  have hdt : d+t.val ∈ centers := (hcenters t d).mpr hd
  have hyt := (periodicNearestCell_translate L centers hcenters t d y).mpr hy
  have h₁ := periodicNearestCell_contract_strict ha ha1 hx hdt hne
  have h₂ := periodicNearestCell_contract_strict ha ha1 hyt hc hne.symm
  rw [heq] at h₂
  exact lt_asymm h₁ h₂

/-- Period saturation of a planar set. -/
def periodSaturation (L : AddSubgroup GeometryPlane) (S : Set GeometryPlane) : Set GeometryPlane :=
  ⋃ t : L, (fun x : GeometryPlane => x+t.val) '' S

/-- Quotient area computed in a fundamental domain, represented upstairs. -/
noncomputable def periodicAreaIn (L : AddSubgroup GeometryPlane)
    (F S : Set GeometryPlane) : ENNReal :=
  MeasureTheory.volume (F ∩ periodSaturation L S)

/-- Passing to the quotient can only decrease the area of a measurable planar piece. -/
theorem periodicAreaIn_le_of_fundamentalDomain (L : AddSubgroup GeometryPlane) [Countable L]
    (F S : Set GeometryPlane)
    (hF : MeasureTheory.IsAddFundamentalDomain L F MeasureTheory.volume) :
    periodicAreaIn L F S ≤ MeasureTheory.volume S := by
  have heq : F ∩ periodSaturation L S = ⋃ t : L, (t +ᵥ S) ∩ F := by
    ext x
    simp only [periodSaturation, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image,
      Set.mem_vadd_set]
    constructor
    · rintro ⟨hx,t,y,hy,rfl⟩
      exact ⟨t, ⟨y,hy,by change t.val+y = y+t.val; exact add_comm _ _⟩,hx⟩
    · rintro ⟨t,⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,t,y,hy,by change y+t.val = t.val+y; exact add_comm _ _⟩
  unfold periodicAreaIn
  rw [heq, hF.measure_eq_tsum S]
  exact MeasureTheory.measure_iUnion_le _

/-- An injectively projected piece has exactly its planar area on the quotient.
This is the measure transfer needed after proving contracted pieces disjoint. -/
theorem periodicAreaIn_eq_of_injective_of_fundamentalDomain
    (L : AddSubgroup GeometryPlane) [Countable L] (F S : Set GeometryPlane)
    (hF : MeasureTheory.IsAddFundamentalDomain L F MeasureTheory.volume)
    (hS : MeasurableSet S)
    (hinj : Set.InjOn (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) S) :
    periodicAreaIn L F S = MeasureTheory.volume S := by
  have heq : F ∩ periodSaturation L S = ⋃ t : L, (t +ᵥ S) ∩ F := by
    ext x
    simp only [periodSaturation, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image,
      Set.mem_vadd_set]
    constructor
    · rintro ⟨hx,t,y,hy,rfl⟩
      exact ⟨t, ⟨y,hy,by change t.val+y = y+t.val; exact add_comm _ _⟩,hx⟩
    · rintro ⟨t,⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,t,y,hy,by change y+t.val = t.val+y; exact add_comm _ _⟩
  have hdisj : Pairwise (fun t u : L => Disjoint ((t +ᵥ S) ∩ F) ((u +ᵥ S) ∩ F)) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y,hy,hyx⟩,_⟩ ⟨⟨z,hz,hzx⟩,_⟩
    have hyz : y = z := by
      apply hinj hy hz
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hh : y-z = u.val-t.val := by
        change t.val+y = x at hyx
        change u.val+z = x at hzx
        calc
          y-z = (t.val+y)-(u.val+z)+(u.val-t.val) := by abel
          _ = u.val-t.val := by rw [hyx,hzx,sub_self,zero_add]
      rw [hh]
      exact L.sub_mem u.property t.property
    subst z
    apply htu
    apply Subtype.ext
    change t.val+y = x at hyx
    change u.val+y = x at hzx
    exact add_right_cancel (hyx.trans hzx.symm)
  unfold periodicAreaIn
  rw [heq, MeasureTheory.measure_iUnion₀]
  · exact (hF.measure_eq_tsum S).symm
  · exact fun t u htu => (hdisj htu).aedisjoint
  · intro t
    exact (hS.const_vadd t).nullMeasurableSet.inter hF.nullMeasurableSet

/-- No contracted cell identifies with one of its nontrivial period translates. -/
theorem periodicNearestCell_contract_injective (L : AddSubgroup GeometryPlane)
    (centers : Set GeometryPlane) (hcenters : PeriodicCenters L centers)
    {c : GeometryPlane} (hc : c ∈ centers) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Set.InjOn (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L)
      (AffineMap.homothety c a '' periodicNearestCell centers c) := by
  rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩ he
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp he
  let t : L := ⟨AffineMap.homothety c a x-AffineMap.homothety c a y,hm⟩
  by_cases hz : t.val = 0
  · exact sub_eq_zero.mp hz
  · have heq : AffineMap.homothety (c+t.val) a (y+t.val) = AffineMap.homothety c a x := by
      rw [homothety_translate]
      dsimp [t]
      abel
    have hne : c ≠ c+t.val := by intro h; apply hz; exact (add_left_cancel (h.symm.trans (add_zero c).symm))
    have hct : c+t.val ∈ centers := (hcenters t c).mpr hc
    have hyt := (periodicNearestCell_translate L centers hcenters t c y).mpr hy
    have h₁ := periodicNearestCell_contract_strict ha ha1 hx hct hne
    have h₂ := periodicNearestCell_contract_strict ha ha1 hyt hc hne.symm
    rw [heq] at h₂
    exact (lt_asymm h₁ h₂).elim

/-- Periodic nearest-center pieces are closed, including infinite periodic families. -/
theorem isClosed_periodicNearestCell (centers : Set GeometryPlane) (c : GeometryPlane) :
    IsClosed (periodicNearestCell centers c) := by
  simpa only [periodicNearestCell, Set.ofPred_forall, id_eq] using
    (isClosed_iInter fun d : GeometryPlane => isClosed_iInter fun _ : d ∈ centers =>
      isClosed_le (continuous_id.dist (continuous_const : Continuous fun _ : GeometryPlane => c))
        (continuous_id.dist (continuous_const : Continuous fun _ : GeometryPlane => d)))

private theorem measurableSet_homothety_image {c : GeometryPlane} {a : ℝ}
    (ha : a ≠ 0) {S : Set GeometryPlane} (hS : MeasurableSet S) :
    MeasurableSet (AffineMap.homothety c a '' S) := by
  have hinv : AffineMap.homothety c a '' S = AffineMap.homothety c a⁻¹ ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [← AffineMap.comp_apply, ← AffineMap.homothety_mul, ha] using hy
    · intro hx
      refine ⟨AffineMap.homothety c a⁻¹ x,hx,?_⟩
      simp [← AffineMap.comp_apply, ← AffineMap.homothety_mul, ha]
  rw [hinv]
  exact hS.preimage (AffineMap.homothety_continuous c a⁻¹).measurable

/-- Each contracted periodic Voronoi piece contributes exactly its scaled
planar area to quotient area in a fundamental domain. -/
theorem periodicNearestCell_contracted_area_of_fundamentalDomain
    (L : AddSubgroup GeometryPlane) [Countable L] (F : Set GeometryPlane)
    (hF : MeasureTheory.IsAddFundamentalDomain L F MeasureTheory.volume)
    (centers : Set GeometryPlane) (hcenters : PeriodicCenters L centers)
    {c : GeometryPlane} (hc : c ∈ centers) (R : ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    periodicAreaIn L F
      (AffineMap.homothety c a '' (Metric.ball c R ∩ periodicNearestCell centers c)) =
      ENNReal.ofReal (a^2) * MeasureTheory.volume (Metric.ball c R ∩ periodicNearestCell centers c) := by
  have hS : MeasurableSet (Metric.ball c R ∩ periodicNearestCell centers c) :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_periodicNearestCell centers c).measurableSet
  rw [periodicAreaIn_eq_of_injective_of_fundamentalDomain L F _ hF
    (measurableSet_homothety_image ha.ne' hS)]
  · simp [MeasureTheory.Measure.addHaar_image_homothety, finrank_euclideanSpace,
      abs_of_nonneg (sq_nonneg a)]
  · exact (periodicNearestCell_contract_injective L centers hcenters hc ha ha1).mono
      (Set.image_mono Set.inter_subset_right)

/-- Saturating a family of representatives gives a periodic center family. -/
theorem periodSaturation_periodic (L : AddSubgroup GeometryPlane) (S : Set GeometryPlane) :
    PeriodicCenters L (periodSaturation L S) := by
  intro t c
  constructor
  · intro h
    obtain ⟨u,y,hy,he⟩ := Set.mem_iUnion.mp h
    apply Set.mem_iUnion.mpr
    refine ⟨u-t,y,hy,?_⟩
    have he' : y+u.val = c+t.val := he
    change y+(u.val-t.val) = c
    rw [← add_sub_assoc, he', add_sub_cancel_right]
  · intro h
    obtain ⟨u,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    apply Set.mem_iUnion.mpr
    exact ⟨u+t,y,hy,by change y+(u.val+t.val) = y+u.val+t.val; abel⟩

/-- Voronoi pieces around one representative per period orbit cover the
periodic ball union after saturation. Nearest centers are obtained in the
closed periodic family, rather than in a chosen cut-open period cell. -/
theorem periodicNearestCell_cover_of_closed (L : AddSubgroup GeometryPlane)
    (s : Finset GeometryPlane) (hclosed : IsClosed (periodSaturation L (s : Set GeometryPlane)))
    (R : ℝ) :
    periodSaturation L (⋃ c ∈ s, Metric.ball c R ∩
      periodicNearestCell (periodSaturation L (s : Set GeometryPlane)) c) =
      ballUnion (periodSaturation L (s : Set GeometryPlane)) R := by
  let C := periodSaturation L (s : Set GeometryPlane)
  have hC : PeriodicCenters L C := periodSaturation_periodic L (s : Set GeometryPlane)
  ext x
  constructor
  · intro h
    obtain ⟨t,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    obtain ⟨c,hc,hyc,_⟩ := Set.mem_iUnion₂.mp hy
    apply Set.mem_iUnion₂.mpr
    have hcC : c ∈ C := Set.mem_iUnion.mpr ⟨0,c,hc,by simp⟩
    refine ⟨c+t.val,(hC t c).mpr hcC,?_⟩
    simpa only [Metric.mem_ball, dist_add_right] using hyc
  · intro hx
    obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨d,hd,hmin⟩ := hclosed.exists_infDist_eq_dist ⟨e,he⟩ x
    have hnear : x ∈ periodicNearestCell C d := by
      intro z hz
      rw [← hmin]
      exact Metric.infDist_le_dist_of_mem hz
    have hxd : dist x d < R := by
      rw [← hmin]
      exact (Metric.infDist_le_dist_of_mem he).trans_lt hxe
    obtain ⟨t,c,hc,hct⟩ := Set.mem_iUnion.mp hd
    have hct' : c+t.val = d := hct
    apply Set.mem_iUnion.mpr
    refine ⟨t,x-t.val,?_,by simp⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨c,hc,?_,?_⟩
    · change dist (x-t.val) c < R
      have heq : dist (x-t.val) c = dist x (c+t.val) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rw [heq,hct']
      exact hxd
    · apply (periodicNearestCell_translate L C hC t c (x-t.val)).mp
      simpa only [sub_add_cancel, hct'] using hnear

/-- Finite unions of periodic balls satisfy the contraction estimate in a
fundamental domain. No individual ball or union is assumed contractible. -/
theorem periodicBallUnion_contraction_of_fundamentalDomain
    (L : AddSubgroup GeometryPlane) [Countable L] (F : Set GeometryPlane)
    (hF : MeasureTheory.IsAddFundamentalDomain L F MeasureTheory.volume)
    (s : Finset GeometryPlane)
    (hclosed : IsClosed (periodSaturation L (s : Set GeometryPlane)))
    (hinj : Set.InjOn (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L)
      (s : Set GeometryPlane))
    {R a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ENNReal.ofReal (a^2) *
        MeasureTheory.volume (F ∩ ballUnion (periodSaturation L (s : Set GeometryPlane)) R) ≤
      MeasureTheory.volume (F ∩ ballUnion (periodSaturation L (s : Set GeometryPlane)) (a*R)) := by
  classical
  let C := periodSaturation L (s : Set GeometryPlane)
  let P := fun c => Metric.ball c R ∩ periodicNearestCell C c
  let Q := fun c => AffineMap.homothety c a '' P c
  let E := fun c => F ∩ periodSaturation L (Q c)
  have hC : PeriodicCenters L C := periodSaturation_periodic L _
  have hcC : ∀ c ∈ s, c ∈ C := by
    intro c hc
    exact Set.mem_iUnion.mpr ⟨0,c,hc,by simp⟩
  have hQ : ∀ c, MeasurableSet (Q c) := by
    intro c
    exact measurableSet_homothety_image ha.ne'
      (Metric.isOpen_ball.measurableSet.inter (isClosed_periodicNearestCell C c).measurableSet)
  have hE : ∀ c, MeasureTheory.NullMeasurableSet (E c) MeasureTheory.volume := by
    intro c
    have heq : periodSaturation L (Q c) = ⋃ t : L, (fun x => x+t.val) '' Q c := rfl
    rw [show E c = F ∩ periodSaturation L (Q c) from rfl, heq]
    exact hF.nullMeasurableSet.inter
      (MeasurableSet.iUnion fun t : L =>
        (Homeomorph.addRight t.val).measurableEmbedding.measurableSet_image.mpr
          (hQ c)).nullMeasurableSet
  have hdisj : (s : Set GeometryPlane).PairwiseDisjoint E := by
    intro c hc d hd hcd
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hx⟩ ⟨_,hy⟩
    obtain ⟨t,u,hu,hu'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v,w,hw,hw'⟩ := Set.mem_iUnion.mp hy
    have huq : QuotientAddGroup.mk u ∈
        (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) ''
          (AffineMap.homothety c a '' periodicNearestCell C c) :=
      ⟨u, Set.image_mono Set.inter_subset_right hu,rfl⟩
    have hwq : QuotientAddGroup.mk u ∈
        (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ L) ''
          (AffineMap.homothety d a '' periodicNearestCell C d) := by
      refine ⟨w,Set.image_mono Set.inter_subset_right hw,?_⟩
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have he : w-u = t.val-v.val := by
        have hh : u+t.val = w+v.val := hu'.trans hw'.symm
        calc
          w-u = (w+v.val)-(u+t.val)+(t.val-v.val) := by abel
          _ = t.val-v.val := by rw [hh,sub_self,zero_add]
      rw [he]
      exact L.sub_mem t.property v.property
    exact Set.disjoint_left.mp
      (periodicNearestCell_quotient_disjoint L C hC (hcC c hc) (hcC d hd)
        (fun h => hcd (hinj hc hd h)) ha ha1) huq hwq
  have hsubset : (⋃ c ∈ s, E c) ⊆
      F ∩ ballUnion C (a*R) := by
    rintro x hx
    obtain ⟨c,hc,hxF,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,u,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨hxF,Set.mem_iUnion₂.mpr ⟨c+t.val,(hC t c).mpr (hcC c hc),?_⟩⟩
    change dist (AffineMap.homothety c a y+t.val) (c+t.val) < a*R
    rw [dist_add_right, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_lt_mul_of_pos_left hy.1 ha
  have hcover : F ∩ ballUnion C R = ⋃ c ∈ s, F ∩ periodSaturation L (P c) := by
    rw [← periodicNearestCell_cover_of_closed L s hclosed R]
    ext x
    simp only [periodSaturation, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨hx,t,y,⟨c,hc,hy⟩,rfl⟩
      exact ⟨c,hc,hx,t,y,hy,rfl⟩
    · rintro ⟨c,hc,hx,t,y,hy,rfl⟩
      exact ⟨hx,t,y,⟨c,hc,hy⟩,rfl⟩
  calc
    ENNReal.ofReal (a^2) * MeasureTheory.volume (F ∩ ballUnion C R) ≤
        ENNReal.ofReal (a^2) * ∑ c ∈ s, MeasureTheory.volume (P c) := by
      apply mul_le_mul_right
      rw [hcover]
      exact (MeasureTheory.measure_biUnion_finset_le s _).trans
        (Finset.sum_le_sum fun c _ => periodicAreaIn_le_of_fundamentalDomain L F (P c) hF)
    _ = ∑ c ∈ s, MeasureTheory.volume (E c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      exact (periodicNearestCell_contracted_area_of_fundamentalDomain
        L F hF C hC (hcC c hc) R ha ha1).symm
    _ = MeasureTheory.volume (⋃ c ∈ s, E c) := by
      symm
      exact MeasureTheory.measure_biUnion_finset₀
        (fun c hc d hd hcd => (hdisj hc hd hcd).aedisjoint) (fun c _ => hE c)
    _ ≤ MeasureTheory.volume (F ∩ ballUnion C (a*R)) := MeasureTheory.measure_mono hsubset

end TiltedIsing.Impl.Lozenge

end

/-!

The measure obstruction recorded below is resolved by
`TorusMeasure`, `TorusBall`, and `TorusBoundaryLayer.torusBoundaryLayer`
(the declaration is in namespace `TiltedIsing.Impl.Lozenge`).
Approach: integrate the closed integer cochain along coordinate paths and
prove uniqueness of its primitive. Periodicity then gives additive offsets.
Reconstruct occupancy, classify every surface face, and prove that these are
exactly the matching's faces. The metric argument works on entire unit faces:
monotonicity prevents two boundary points from being strictly ordered in all
three coordinates, so diagonal projection controls their full separation.
An embedded-ball inverse gives the small quotient-region lift.

The real geometric coordinates use integer-centered cube labels; adding the
common vector `(1/2,1/2,1/2)` gives the source's cube-center convention (Definition 1.1 [`def:3dIsing`]; Definition 1.2 [`def:interface-model`]). Diagonal coordinates, displacements, period homomorphisms,
and all distances in these declarations are invariant under that change.

The two source declarations and their verbatim statements are in
`TorusSurface.lean` and `TorusLocality.lean`. They have been compiled through
`TiltedIsing.Impl.Lozenge.Torus`. 

Checks:

```text
'TiltedIsing.Impl.Lozenge.periodLatticeDefinition' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicLocality_liftDiameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.steppedSurface_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicNearestCell_quotient_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicNearestCell_contracted_area_of_fundamentalDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.Lozenge.periodicNearestCell_cover_of_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Remaining obstruction: `lem:periodic-unions#torus-boundary-layer` is NOT
claimed. Its source says (the proof of Lemma 3.9 [`lem:periodic-unions`]): "The contractions proving eq. (3.2) [`eq:ball-union-boundary-layer`] commute with periods when applied to the periodically lifted centers" and "They stay in disjoint Voronoi cells …" The latter is compiled above.
The former still requires the finite-union contraction inequality for the
`flatTorusArea`. The missing measure API is an identification of that
set function with quotient area in an orthonormal fundamental domain, together
with the finite periodic cell decomposition at the level of area. In particular,
`flatTorusArea` uses `diagonalArea` in a closed real-coordinate parallelogram;
`periodicNearestCell_contracted_area_of_fundamentalDomain` instead uses Euclidean
volume and an `IsAddFundamentalDomain` proof. I could not discharge this bridge
or the resulting union-contraction estimate. The geometric translation,
quotient disjointness, single-cell area transfer, and closed-center covering
lemmas above do not establish the source's two quantitative area inequalities.
Their additional hypotheses remain confined to distinctly named helpers.

`torusSurfacePatternRegion` realizes pattern regions by
projecting actual matching faces. An explicit equality with the older
`torusCoveredRegion`, which uses unions of triangle hulls, is not supplied.
The metric theorem is stated for this actual-face realization.

No false or ambiguous source statement was identified. The unfinished node
has the specific measure API/proof gap described above.
-/
