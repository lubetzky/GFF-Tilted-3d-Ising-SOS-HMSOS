-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceLiftSum
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarks
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletEndpoints
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
import TiltedIsing.Impl.RG.CanonicalLiftGeometry
import Mathlib.Tactic

/-! # A common polydisc majorant for both ultraviolet source evaluations -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped BigOperators Classical

private theorem sampledUV_sourceLe_projectedRadius
    (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource E) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) :
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let R (e : RGTorusEdgeOrbit T) :=
      ∑ f : E, if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) = e then ρ else 0
    (∀ e, ‖torusFirstStepProjectSources T E A e‖ ≤ R e) ∧
    (∀ e, ‖torusFirstTreesPlanarSource Eₚ (A ∘ (Finset.equivMap _ E).symm) e‖ ≤
      R (rgPlanarEdgeOrbit T e)) := by
  intro Eₚ R
  constructor
  · intro e
    unfold torusFirstStepProjectSources R
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    split_ifs
    · exact (norm_le_pi_norm A f).trans hA
    · exact norm_zero.le
  · intro e
    have hsum :
        torusFirstTreesPlanarSource Eₚ (A ∘ (Finset.equivMap _ E).symm) e =
          ∑ f : E, if torusFirstStepSourceEdge f.val = e then A f else 0 := by
      unfold torusFirstTreesPlanarSource
      refine (Fintype.sum_equiv (sampledUVSourceReindex E) _ _ ?_).symm
      intro f
      change (if torusFirstStepSourceEdge f.val = e then A f else 0) =
        if ((sampledUVSourceReindex E f).val : TorusFirstTreesPlanarSourceEdge).val = e then
          A ((sampledUVSourceReindex E).symm (sampledUVSourceReindex E f)) else 0
      rw [sampledUVSourceReindex_edge, Equiv.symm_apply_apply]
    rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    by_cases he : torusFirstStepSourceEdge f.val = e
    · simpa [he] using (norm_le_pi_norm A f).trans hA
    · simp only [he, ite_false, norm_zero]
      split_ifs <;> first | exact hρ | exact le_rfl

/-- The actual product of torus source factors at the positive projection
of the polydisc radius, with its zero-source product subtracted in norm.
All interaction and free-source occurrences remain labelled. This is the
same positive profile for every lift of the regular tuple. -/
@[expose] noncomputable def hmsosSampledUVProjectedSourceMajorant
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ : ℝ)
    {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex)) : ℝ :=
  let q v := (p v).project T (hi v)
  let factor (B : CoefficientRgFiniteSource E) v := (q v).elim
    (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
    (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
  (∏ v, ‖factor (fun _ => (ρ : ℂ)) v‖) - ∏ v, ‖factor 0 v‖

private theorem sampledUV_exp_sourceFactors_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖Complex.exp z‖ ≤ Real.exp r ∧
      ‖Complex.exp z - 1‖ ≤ Real.exp r - 1 :=
  ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans h),
    sampledUV_exp_sub_one_le z h⟩

/-- Both centered physical source factors of a regular UV tuple are
bounded by the projected positive profile at the fixed radius. This also
covers a long lift on which a projected source edge is absent in the
plane. Projection may identify source labels, in which case the radius
contributions add. The subtraction keeps the zero-source product on both
charts. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrements_le_projectedMajorant
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ ρ)
    {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex)) :
    let q v := (p v).project T (hi v)
    let torus (B : CoefficientRgFiniteSource E) v := (q v).elim
      (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
      (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let plane (B : CoefficientRgFiniteSource E) v :=
      (p v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
    ‖(∏ v, torus A v) - ∏ v, torus 0 v‖ ≤ M ∧
    ‖(∏ v, plane A v) - ∏ v, plane 0 v‖ ≤ M := by
  intro q torus Eₚ plane M
  let R (e : RGTorusEdgeOrbit T) :=
    ∑ f : E, if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) = e then ρ else 0
  have hR (e) : 0 ≤ R e :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact hρ | exact le_rfl
  let B : CoefficientRgFiniteSource E := fun _ => (ρ : ℂ)
  have hB (e) : torusFirstStepProjectSources T E B e = (R e : ℂ) := by
    unfold torusFirstStepProjectSources R
    push_cast
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> rfl
  let At := torusFirstStepProjectSources T E A
  let Ap := torusFirstTreesPlanarSource Eₚ (A ∘ (Finset.equivMap _ E).symm)
  obtain ⟨hAt, hAp⟩ := sampledUV_sourceLe_projectedRadius T E A ρ hρ hA
  change (∀ e, ‖At e‖ ≤ R e) at hAt
  change (∀ e, ‖Ap e‖ ≤ R (rgPlanarEdgeOrbit T e)) at hAp
  have hpair (v : Fin n) :
      (‖torus A v‖ ≤ ‖torus B v‖ ∧
        ‖torus A v - torus 0 v‖ ≤ ‖torus B v‖ - ‖torus 0 v‖) ∧
      (‖plane A v‖ ≤ ‖torus B v‖ ∧
        ‖plane A v - plane 0 v‖ ≤ ‖torus B v‖ - ‖plane 0 v‖) ∧
      plane 0 v = torus 0 v := by
    let x := p v
    have hx : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (x.support : Set HexVertex) :=
      hi v
    change
      let q' := x.project T hx
      let t (C : CoefficientRgFiniteSource E) := q'.elim
        (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E C))
        (fun e => Complex.exp (torusFirstStepProjectSources T E C e) - 1)
      let u (C : CoefficientRgFiniteSource E) :=
        x.sourceFactor Eₚ (C ∘ (Finset.equivMap _ E).symm)
      (‖t A‖ ≤ ‖t B‖ ∧ ‖t A - t 0‖ ≤ ‖t B‖ - ‖t 0‖) ∧
      (‖u A‖ ≤ ‖t B‖ ∧ ‖u A - u 0‖ ≤ ‖t B‖ - ‖u 0‖) ∧ u 0 = t 0
    clear_value x
    cases x with
    | inl P =>
      change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex) at hx
      let Q := torusFirstTrees_projectPlanarPattern T P hx
      let s := ∑ e ∈ Q.val, R e
      let z := ∑ e ∈ Q.val, At e
      let u := ∑ e ∈ rgPlanarPatternEdges P, Ap e
      have hz : ‖z‖ ≤ s :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => hAt e)
      have hs : s = ∑ e ∈ rgPlanarPatternEdges P, R (rgPlanarEdgeOrbit T e) := by
        dsimp only [s, Q]
        rw [torusFirstStep_projectPlanarPattern_edges,
          Finset.sum_image (torusFirstStep_planarEdgeOrbit_injOn T P hx)]
      have hu : ‖u‖ ≤ s := by
        rw [hs]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => hAp e)
      have hpos : ‖rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B)‖ =
          Real.exp s := by
        simp only [rgTorusPatternSourceMultiplier, ← Complex.exp_sum, hB, ← Complex.ofReal_sum,
          Complex.norm_exp, Complex.ofReal_re, s]
      let t (C : CoefficientRgFiniteSource E) :=
        rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E C)
      let f (C : CoefficientRgFiniteSource E) :=
        rgPlanarPatternSourceMultiplier P
          (torusFirstTreesPlanarSource Eₚ (C ∘ (Finset.equivMap _ E).symm))
      change (‖t A‖ ≤ ‖t B‖ ∧ ‖t A - t 0‖ ≤ ‖t B‖ - ‖t 0‖) ∧
        (‖f A‖ ≤ ‖t B‖ ∧ ‖f A - f 0‖ ≤ ‖t B‖ - ‖f 0‖) ∧ f 0 = t 0
      have ht : t A = Complex.exp z := by
        simp only [t, z, At, rgTorusPatternSourceMultiplier, Complex.exp_sum]
      have hf : f A = Complex.exp u := by
        simp only [f, u, Ap, rgPlanarPatternSourceMultiplier, Complex.exp_sum]
      have ht₀ : t 0 = 1 := by
        simp [t, rgTorusPatternSourceMultiplier, torusFirstStepProjectSources]
      have hf₀ : f 0 = 1 := by
        simp [f, rgPlanarPatternSourceMultiplier, torusFirstTreesPlanarSource]
      change ‖t B‖ = _ at hpos
      simp only [ht, hf, ht₀, hf₀, hpos, norm_one, and_true]
      exact ⟨sampledUV_exp_sourceFactors_le hz, sampledUV_exp_sourceFactors_le hu⟩
    | inr e =>
      let g := rgPlanarEdgeOrbit T e.val
      let t (C : CoefficientRgFiniteSource E) := Complex.exp (torusFirstStepProjectSources T E C g) - 1
      let f (C : CoefficientRgFiniteSource E) :=
        Complex.exp (torusFirstTreesPlanarSource Eₚ (C ∘ (Finset.equivMap _ E).symm) e.val) - 1
      change (‖t A‖ ≤ ‖t B‖ ∧ ‖t A - t 0‖ ≤ ‖t B‖ - ‖t 0‖) ∧
        (‖f A‖ ≤ ‖t B‖ ∧ ‖f A - f 0‖ ≤ ‖t B‖ - ‖f 0‖) ∧ f 0 = t 0
      have hpos : ‖t B‖ = Real.exp (R g) - 1 := by
        change ‖Complex.exp (torusFirstStepProjectSources T E B g) - 1‖ = _
        rw [hB, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hR g)))]
      have ht₀ : t 0 = 0 := by simp [t, torusFirstStepProjectSources]
      have hf₀ : f 0 = 0 := by simp [f, torusFirstTreesPlanarSource]
      simp only [hpos, ht₀, hf₀, sub_zero, norm_zero, and_true]
      have ht : ‖t A‖ ≤ Real.exp (R g) - 1 := sampledUV_exp_sub_one_le _ (hAt g)
      have hp : ‖f A‖ ≤ Real.exp (R g) - 1 := sampledUV_exp_sub_one_le _ (hAp e.val)
      exact ⟨⟨ht, ht⟩, hp, hp⟩
  have hzero : (∏ v, ‖plane 0 v‖) = ∏ v, ‖torus 0 v‖ :=
    Finset.prod_congr rfl fun v _ => congrArg norm (hpair v).2.2
  constructor
  · exact sampledUV_prod_sub_le Finset.univ (torus A) (torus 0) (fun v => ‖torus B v‖)
      (fun v _ => (hpair v).1.1) (fun v _ => (hpair v).1.2)
  · have h := sampledUV_prod_sub_le Finset.univ (plane A) (plane 0) (fun v => ‖torus B v‖)
      (fun v _ => (hpair v).2.1.1) (fun v _ => (hpair v).2.1.2)
    rw [hzero] at h
    exact h

/-- On a fibre of the projected labelled tuple the source majorant is
constant. Its weighted lift sum therefore uses only the weighted
source-free kernel mass on that fibre. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedSourceMajorant_fibre
    {I : Type*} {n : ℕ} (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ : ℝ)
    (p₀ : Fin n → TorusFirstTreesPlanarInput)
    (hi₀ : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p₀ v).support : Set HexVertex))
    (p : I → Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ i v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p i v).support : Set HexVertex))
    (hproj : ∀ i v, (p i v).project T (hi i v) = (p₀ v).project T (hi₀ v))
    (m : I → ℝ) (hm : Summable m) :
    let M := hmsosSampledUVProjectedSourceMajorant T E ρ p₀ hi₀
    let mass i := hmsosSampledUVProjectedSourceMajorant T E ρ (p i) (hi i) * m i
    Summable mass ∧ (∑' i, mass i) = M * ∑' i, m i := by
  intro M mass
  have hf (i : I) : hmsosSampledUVProjectedSourceMajorant T E ρ (p i) (hi i) = M := by
    simp only [hmsosSampledUVProjectedSourceMajorant, M, hproj]
  have hmass : mass = fun i => M * m i := funext fun i => congrArg (· * m i) (hf i)
  rw [hmass, tsum_mul_left]
  exact ⟨hm.mul_left _, rfl⟩

/-- Translate a complete source input on the original planar lattice.
Free endpoints stay on the one-edge branch. The period lift of an
interaction keeps its entire connected support. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosSampledUVTranslateInput (d : HexCoord) :
    TorusFirstTreesPlanarInput → TorusFirstTreesPlanarInput
  | .inl P => .inl (firstBulkTranslatePattern d P)
  | .inr e => .inr ⟨rgTranslatePlanarEdge d e.val, honeycomb_translate_adj d e.property.1, e.property.2⟩

private theorem sampledUVTranslateInput_support (d : HexCoord) (p : TorusFirstTreesPlanarInput) :
    (hmsosSampledUVTranslateInput d p).support = p.support.image (translateHex d) := by
  cases p with
  | inl P =>
    exact firstBulkPlanarSupport_translate P (firstBulkTranslatePattern d P) d
      (firstBulkTranslatePattern_set d P)
  | inr e =>
    change {translateHex d e.val.1, translateHex d e.val.2} =
      ({e.val.1, e.val.2} : Finset HexVertex).image (translateHex d)
    rw [Finset.image_insert, Finset.image_singleton]

private theorem sampledUVTranslateInput_injective (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (p : TorusFirstTreesPlanarInput)
    (h : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      ((hmsosSampledUVTranslateInput d.val p).support : Set HexVertex) := by
  rw [sampledUVTranslateInput_support]
  intro a ha b hb hab
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  apply congrArg (translateHex d.val)
  apply h ha₀ hb₀
  obtain ⟨hperiod, hcolour⟩ := (quotientHex_eq_iff _ _ _).mp hab
  exact (quotientHex_eq_iff _ _ _).mpr
    ⟨by simpa only [translateHex, add_sub_add_right_eq_sub] using hperiod, hcolour⟩

private theorem sampledUVTranslateInput_project (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (p : TorusFirstTreesPlanarInput)
    (h : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    (hmsosSampledUVTranslateInput d.val p).project T (sampledUVTranslateInput_injective T d p h) =
      p.project T h := by
  cases p with
  | inl P =>
    let P' := firstBulkTranslatePattern d.val P
    have hP : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex) := h
    have hP' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P' : Set HexVertex) :=
      sampledUVTranslateInput_injective T d (.inl P) h
    apply congrArg Sum.inl
    apply Subtype.ext
    rw [torusFirstStep_projectPlanarPattern_edges T P' hP',
      torusFirstStep_projectPlanarPattern_edges T P hP]
    exact torusFirstStep_periodTranslate_edgeImage T d P
  | inr e =>
    exact congrArg Sum.inr (torusFirstStep_periodTranslate_edgeOrbit T d e.val e.property.2)

/-- All coherent period lifts of a regular physical tuple share the
same projected source majorant. The weight sum factors with the
source majorant outside the lift fibre. The conclusion includes
a free-source endpoint translated away from its original mark.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedSourceMajorant_periodLifts
    {I : Type*} {n : ℕ} (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ : ℝ)
    (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (d : I → Fin n → rgPeriodLattice T.basis) (m : I → ℝ) (hm : Summable m) :
    let lifted i v := hmsosSampledUVTranslateInput (d i v).val (p v)
    ∃ hLift : ∀ i v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        ((lifted i v).support : Set HexVertex),
      let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
      let mass i := hmsosSampledUVProjectedSourceMajorant T E ρ (lifted i) (hLift i) * m i
      (∀ i v, (lifted i v).project T (hLift i v) = (p v).project T (hi v)) ∧
        Summable mass ∧ (∑' i, mass i) = M * ∑' i, m i := by
  intro lifted
  refine ⟨fun i v => sampledUVTranslateInput_injective T (d i v) (p v) (hi v), ?_⟩
  have hproject (i : I) (v : Fin n) := sampledUVTranslateInput_project T (d i v) (p v) (hi v)
  exact ⟨hproject, hmsosSampledUVProjectedSourceMajorant_fibre T E ρ p hi lifted _ hproject m hm⟩

/-- A single absolutely summable majorant at the prescribed radius
controls the winding correction on the whole complex source polydisc.
The cutoff for the source patch can be joined to the normalization's
empty-source cutoff. The scalar kernel carries the signed planar BBF
term. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_lift_tsum_difference_le_of_majorant
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (E : Finset CoefficientRgEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ N : ℕ, ∀ (Nempty : ℕ) (T : RGTorusShape) (_hT : T ∈ F.tori),
      max Nempty N ≤ (T.scale : ℕ) →
      ∀ {r : ℕ} (S : Finset (ForestPair (Fin (r + 1)))) (_hS : S ∈ wickSpanningTrees)
        (src dst : Fin S.toList.length → Fin (r + 1)),
        (∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2)) →
        ∀ (I : Type) (k : I → ℂ) (p : I → Fin (r + 1) → TorusFirstTreesPlanarInput),
          (∀ i v, (p i v).support.Nonempty) →
          ∀ (hi : ∀ i v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
              ((p i v).support : Set HexVertex))
            (root : Fin (r + 1)) (a : HexVertex),
            (∀ i, a ∈ (p i root).support) → a ∈ hmsosSampledUVSourceSupport E →
            ∀ (c : ℝ), 0 ≤ c →
              let site i v := (p i v).support.image Prod.fst
              let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
              let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
              let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
                ∏ v, Real.exp (c * Real.sqrt (diam i v))
              let mass i := cost i * (hmsosSampledUVProjectedSourceMajorant T E ρ (p i) (hi i) * ‖k i‖)
              Summable mass →
              ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ →
                let q i v := (p i v).project T (hi i v)
                let torus i (B : CoefficientRgFiniteSource E) := ∏ v, (q i v).elim
                  (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
                  (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
                let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
                let plane i (B : CoefficientRgFiniteSource E) := ∏ v,
                  (p i v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
                let ΔT i := torus i A - torus i 0
                let ΔP i := plane i A - plane i 0
                Summable (fun i => ‖ΔT i * k i‖) ∧ Summable (fun i => ‖ΔP i * k i‖) ∧
                  Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) *
                    ‖(∑' i, ΔT i * k i) - ∑' i, ΔP i * k i‖ ≤ 2 * ∑' i, mass i := by
  obtain ⟨N, hN⟩ := hmsosSampledUVSourceIncrement_lift_tsum_difference_le_of_summable F E
  refine ⟨N, ?_⟩
  intro Nempty T hT hcut r S hS src dst hends I k p hp hi root a ha ham c hc
    site line diam cost mass hmass A hA q torus Eₚ plane ΔT ΔP
  let actual i := cost i * ((‖ΔT i‖ + ‖ΔP i‖) * ‖k i‖)
  have hle i : actual i ≤ 2 * mass i := by
    obtain ⟨hT', hP'⟩ := hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA (p i) (hi i)
    change ‖ΔT i‖ ≤ _ at hT'
    change ‖ΔP i‖ ≤ _ at hP'
    have hcost : 0 ≤ cost i := by
      unfold cost
      positivity
    calc
      _ ≤ cost i * ((_ + _) * ‖k i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hT' hP') (norm_nonneg _)) hcost
      _ = _ := by dsimp only [mass]; ring
  have hactual : Summable actual := (hmass.mul_left 2).of_nonneg_of_le
    (fun i => by unfold actual cost; positivity) hle
  obtain ⟨ht, hp', herr⟩ :=
    hN Nempty T hT hcut S hS src dst hends I k p hp hi root a ha ham c hc A hactual
  exact ⟨ht, hp', herr.trans ((hactual.tsum_le_tsum hle (hmass.mul_left 2)).trans_eq tsum_mul_left)⟩

end TiltedIsing.Impl.Transfer

end
