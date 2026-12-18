-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
public import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSeries
import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
import TiltedIsing.Impl.RG.FirstTreesGlobalMarked
import Mathlib.Tactic

/-! # Exceptional inputs in the actual signed first-step expansion -/

public section
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A torus input with no lift supplied by the common-coefficient
rule lies beyond its size threshold (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_exceptionalTorus_size
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (P : RGTorusPattern T)
    (h : ¬ (rgTorusPatternSize P : ℝ) < F.cstar * ((T.scale : ℕ) : ℝ)) :
    F.cstar * ((T.scale : ℕ) : ℝ) ≤ rgTorusPatternSize P :=
  le_of_not_gt h

/-- If a planar tuple contains an initial pattern beyond the
common-coefficient size threshold, its total canonical size already
pays that threshold. Labels and the connected tuple order are retained. -/
theorem torusFirstStep_exceptionalBulk_size
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (threshold : ℝ)
    (hex : ∃ j, threshold ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ)) :
    threshold ≤ (firstSourceTupleSize i : ℝ) := by
  obtain ⟨j, hj⟩ := hex
  refine hj.trans ?_
  exact_mod_cast (Finset.single_le_sum
    (fun k _ => Nat.zero_le (rgPlanarPatternSize (i.2 k).1)) (Finset.mem_univ j))

/-- The exceptional part of an absolutely convergent tuple series
spends the size exponent before coefficients are added. -/
theorem torusFirstStep_exceptionalBulk_tail_of_sizeMoment
    (value : FirstTreeInputTupleIndex FirstTreeCanonicalInput → ℂ)
    (c threshold : ℝ) (hc : 0 ≤ c)
    (h : Summable (fun i => Real.exp (c * firstSourceTupleSize i) * ‖value i‖)) :
    let mass (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      if ∃ j, threshold ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ) then ‖value i‖ else 0
    Summable mass ∧
      (∑' i, mass i) ≤ Real.exp (-c * threshold) *
        ∑' i, Real.exp (c * firstSourceTupleSize i) * ‖value i‖ := by
  classical
  intro mass
  have hm := h.mul_left (Real.exp (-c * threshold))
  have hpoint i : mass i ≤ Real.exp (-c * threshold) *
      (Real.exp (c * firstSourceTupleSize i) * ‖value i‖) := by
    unfold mass
    split_ifs with hi
    · rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left (torusFirstStep_exceptionalBulk_size i threshold hi) hc]))
    · positivity
  have hs := hm.of_nonneg_of_le (fun i => by dsimp only [mass]; split_ifs <;> positivity) hpoint
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hpoint hm

/-- The actual ordered bulk term of one canonical thin/fat tuple.
The exterior sign and cumulant factorial are the ones in the
zero-source effective action. -/
@[expose] noncomputable def torusFirstStepBulkOrderedTuple
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℂ :=
  initialEndpoint_orderingSign v *
    initialEndpoint_signedGlobalCoefficient (firstSourceFiniteInputMap ∅)
      (firstSourceCombinedCoefficient Q D.cutoff.weights (fun _ => 1) 0 ∅ 0 ∘
        firstSourceFiniteInputMap ∅)
      L M D.cutoff D.profile.toFun D.cutoff.d.val 1 sites
      (firstBulkZeroSourceTupleEquiv i) (Finset.univ.image v)

/-- Reindexing the actual signed bulk kernel by canonical tuples
keeps its ordered coefficient, including the sign for repeated
external occurrences. -/
theorem torusFirstStep_bulkOrdered_eq_tsum_tuples
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) :
    initialEndpoint_orderedSupport
      (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val sites) v =
    ∑' i, torusFirstStepBulkOrderedTuple Q D L M sites v i := by
  unfold initialEndpoint_orderedSupport initialEndpoint_bulkSignedKernel
    initialEndpoint_signedEffectiveKernel torusFirstStepBulkOrderedTuple
  rw [← firstBulkZeroSourceTupleEquiv.tsum_eq, tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  congr 1
  ext a
  simp

/-- The actual signed bulk row splits by the initial pattern-size
test, before cancelling any tuple terms. Its exceptional modulus
inherits the exponential tail of the canonical size moment. -/
theorem torusFirstStep_bulkOrdered_exceptionalSplit_of_sizeMoment
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (c threshold : ℝ) (hc : 0 ≤ c)
    (h : Summable (fun i => Real.exp (c * firstSourceTupleSize i) *
      ‖torusFirstStepBulkOrderedTuple Q D L M sites v i‖)) :
    let large (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      ∃ j, threshold ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ)
    let value := torusFirstStepBulkOrderedTuple Q D L M sites v
    initialEndpoint_orderedSupport
      (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val sites) v =
      (∑' i, if large i then 0 else value i) + (∑' i, if large i then value i else 0) ∧
    (∑' i, ‖if large i then value i else 0‖) ≤ Real.exp (-c * threshold) *
      ∑' i, Real.exp (c * firstSourceTupleSize i) * ‖value i‖ := by
  classical
  intro large value
  have hvalue : Summable (fun i => ‖value i‖) := h.of_nonneg_of_le (fun _ => norm_nonneg _)
    fun i => le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  have hlarge : Summable (fun i => ‖if large i then value i else 0‖) :=
    hvalue.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by split <;> simp)
  have hsmall : Summable (fun i => ‖if large i then 0 else value i‖) :=
    hvalue.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by split <;> simp)
  constructor
  · rw [torusFirstStep_bulkOrdered_eq_tsum_tuples, ← hsmall.of_norm.tsum_add hlarge.of_norm]
    apply tsum_congr
    intro i
    split <;> simp [value]
  · simpa only [large, apply_ite, norm_zero] using
      (torusFirstStep_exceptionalBulk_tail_of_sizeMoment value c threshold hc h).2

/-- The actual periodized bulk row splits on the signed joint carrier
of output lifts and canonical input tuples. The exceptional part is
charged on this carrier before summing either variable. -/
theorem torusFirstStep_bulkImageRow_exceptionalSplit_of_sizeMoment
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (n : ℕ)
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (q : TorusFirstStepImageRow Γ n) (c threshold : ℝ) (hc : 0 ≤ c) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let row (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => firstTreePlanarOccurrence (x j, q.1 j)
    let value (p : (Fin (n + 1) → Γ) × I) :=
      (∏ j, τ q.1 j (p.1 j)) * torusFirstStepBulkOrderedTuple Q D L M sites (row p.1) p.2
    let large (p : (Fin (n + 1) → Γ) × I) :=
      ∃ j, threshold ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ)
    let big (p : (Fin (n + 1) → Γ) × I) := if large p then value p else 0
    let small (p : (Fin (n + 1) → Γ) × I) := if large p then 0 else value p
    let mass (p : (Fin (n + 1) → Γ) × I) := Real.exp (c * firstSourceTupleSize p.2) * ‖value p‖
    Summable mass →
      torusFirstStepImageBulkRow Γ
        (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val sites) n τ q = (∑' p, small p) + ∑' p, big p
      ∧ Summable (fun p => ‖big p‖)
      ∧ (∑' p, ‖big p‖) ≤ Real.exp (-c * threshold) * ∑' p, mass p := by
  classical
  intro I row value large big small mass h
  have hvalue : Summable (fun p => ‖value p‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  have hsmall : Summable (fun p => ‖small p‖) :=
    hvalue.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      dsimp only [small]; split <;> simp)
  have hbig := h.mul_left (Real.exp (-c * threshold))
  have hb p : ‖big p‖ ≤ Real.exp (-c * threshold) * mass p := by
    dsimp only [big, mass]
    split_ifs with hp
    · rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left (torusFirstStep_exceptionalBulk_size p.2 threshold hp) hc]))
    · rw [norm_zero]
      positivity
  have hlarge := hbig.of_nonneg_of_le (fun p => norm_nonneg (big p)) hb
  refine ⟨?_, hlarge, by
    rw [← tsum_mul_left]
    exact hlarge.tsum_le_tsum hb hbig⟩
  rw [← hsmall.of_norm.tsum_add hlarge.of_norm]
  calc
    _ = ∑' p, value p := by
      rw [hvalue.of_norm.tsum_prod]
      unfold torusFirstStepImageBulkRow finiteVolumeRelativePeriodization
      apply tsum_congr
      intro γ
      change (∏ j, τ q.1 j (γ j)) *
        initialEndpoint_orderedSupport
          (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
            D.profile.toFun D.cutoff.d.val sites) (row γ) = _
      rw [torusFirstStep_bulkOrdered_eq_tsum_tuples, ← tsum_mul_left]
    _ = _ := tsum_congr fun p => by
      dsimp only [small, big]
      split_ifs <;> simp

/-- Part of the planar node reserve pays the total initial size in the
absolute, output-rooted series, with every exterior degree included.
The marked line retains the smaller spatial weight. Thus the reserve
can be spent before summing any signed bulk coefficients
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_bulkRooted_sizeMoment_of_rootedBound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius b a η c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hab : 2*a ≤ b) (ha₁ : 2*a ≤ 1)
    (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → HexCoord) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : HexCoord → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.weights).det ≠ 0)
    (δ : ℝ≥0∞) :
    let support (p : FirstTreeCanonicalInput) :=
      (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
    let activity := firstTreeCanonicalNodeActivity Q L M D twist ζ radius b (a+η) c W B
    let k := firstTreeFastEndpointEdges D (2*(a+η))
    (∀ x, firstTreePatternSeries support activity k x ≤ δ) →
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ))) *
        firstTreeMarkedPolynomialNorm (firstTreeCanonicalSourceSeriesTerm Q L M D twist ζ radius c site i)
          (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
      2 * (δ * (18 * ENNReal.ofReal (Real.exp (2*a)))) := by
  classical
  intro support activity k hroot
  simp only [firstTreeMarkedPolynomialNorm,
    firstTreeCanonicalSourceSeriesTerm_coordinate_norm Q L M D twist ζ radius c site hdet]
  change (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
    ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ))) *
      firstTreeMarkedPolynomialNorm (firstTreeCanonicalSeriesTerm Q L M D twist ζ radius c site i)
        (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤ _
  let base := firstTreeCanonicalNodeActivity Q L M D twist ζ radius b a c W B
  let k₀ := firstTreeFastEndpointEdges D (2*a)
  let leg := firstTreeCommonRootLeg D.weights ζ (2*radius) b (2*a)
    (colour root, firstTreeOutputCoordinate site root)
  let reserve (p : FirstTreeCanonicalInput) :=
    ENNReal.ofReal (Real.exp (12*η*(rgPlanarPatternSize p.1 : ℝ)))
  have hact (p : FirstTreeCanonicalInput) : reserve p * base p = activity p := by
    simp only [reserve, base, activity, firstTreeCanonicalNodeActivity]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hterm (r : ℕ) (p : Fin (r+1) → FirstTreeCanonicalInput) :
      ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize ⟨r,p⟩ : ℝ))) *
        firstTreeMarkedPolynomialNorm (firstTreeCanonicalSeriesTerm Q L M D twist ζ radius c site ⟨r,p⟩)
          (fun j => (colour j, firstTreeOutputCoordinate site j)) a root ≤
        2 * ((firstTreePatternTupleWeight support activity k p *
          (∑ v, ∑ x ∈ support (p v), leg x)) / ((r+1).factorial : ℝ≥0∞)) := by
    have hbase := firstTreeCanonicalCumulant_spatial_bound Q L M D twist ζ radius b a c
      ha hb hab ha₁ hc hs site hinj colour root Cg u₀ W B hgram p
    have hres : ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize ⟨r,p⟩ : ℝ))) =
        ∏ v, reserve (p v) := by
      simp only [reserve]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => Real.exp_nonneg _), ← Real.exp_sum]
      congr 2
      simp [firstSourceTupleSize, Finset.mul_sum]
    rw [firstTreeCanonicalSeriesTerm, firstTreeMarkedPolynomialNorm_factorial, hres]
    apply (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right hbase _) bot_le).trans
    change (∏ v, reserve (p v)) *
      ((firstTreePatternTupleWeight support base k₀ p * (2 * ∑ v, ∑ x ∈ support (p v), leg x)) /
        ((r+1).factorial : ℝ≥0∞)) ≤ _
    calc
      _ = 2 * ((((∏ v, reserve (p v)) * firstTreePatternTupleWeight support base k₀ p) *
          (∑ v, ∑ x ∈ support (p v), leg x)) / ((r+1).factorial : ℝ≥0∞)) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        rw [firstSourceTupleWeight_mul]
        simp_rw [hact]
        gcongr
        exact firstSourceTupleWeight_mono_kernel support activity
          (fun x y => firstTreeFastEndpointEdges_mono D (by linarith : 2*a ≤ 2*(a+η)) x y) p
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → FirstTreeCanonicalInput,
        2 * ((firstTreePatternTupleWeight support activity k p *
          (∑ v, ∑ x ∈ support (p v), leg x)) / ((r+1).factorial : ℝ≥0∞)) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum (hterm r)
    _ = 2 * (∑' r : ℕ, (∑' p : Fin (r+1) → FirstTreeCanonicalInput,
        firstTreePatternTupleWeight support activity k p * ∑ v, ∑ x ∈ support (p v), leg x) /
          ((r+1).factorial : ℝ≥0∞)) := by
      simp_rw [ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeCommonOutputRootSeries_bound support activity k
        (firstTreeFastEndpointEdges_symm D (2*(a+η))) D.weights ζ (2*radius)
        b (2*a) hb hs _ δ hroot) bot_le

/-- Exhausting the output supports preserves the same reserved
initial-size moment on the actual global paired-source summands.
The weight is charged per tuple, before the signed bulk series is formed. -/
theorem torusFirstStep_bulkGlobal_sizeMoment_of_windows
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius a η c : ℝ)
    (sites : ℕ ≃ HexCoord) (δ : ℝ≥0∞) (x : FieldOccurrence) :
    let reserve (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ)))
    (∀ n (root : Fin (2*n)), (∑' i,
      reserve i * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D twist ζ radius c (firstTreeWindowSite sites n) i)
        (firstTreeWindowOutput sites n) a root) ≤ δ) →
    (∑' i, reserve i * ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
      (‖firstTreeSourceGlobalCoefficient Q L M D twist ζ radius c sites i S‖ *
        Real.exp (a * anchoredTreeLength S)) else 0) ≤ δ := by
  classical
  intro reserve hbound
  by_cases hx : x.1 = 0 ∨ x.1 = 1
  · simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    apply ENNReal.summable.tsum_le_of_sum_le
    intro A
    let V := insert x (A.biUnion id)
    let n := firstTreeSupportWindowSize sites V
    have hxV : FirstTreePhysicalSupport ({x} : Finset FieldOccurrence) := by
      intro y hy
      simpa only [Finset.mem_singleton.mp hy] using hx
    have hxsize : firstTreeSupportWindowSize sites {x} ≤ n :=
      Finset.sup_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hxwin : x ∈ firstTreeWindowSupport sites n := by
      have hsmall := firstTreePhysicalSupport_subset_window sites {x} hxV (Finset.mem_singleton_self x)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hsmall
      exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hxsize) j,
        Finset.mem_univ _, (firstTreeWindowOutput_extend sites hxsize j).trans hj⟩
    obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp hxwin
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply le_trans _ (hbound n root)
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← hroot, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply firstTreeSourceGlobalCoefficient_finite_marked_le Q L M D twist ζ radius c sites n i a A root
    intro S hS hp
    have hle : firstTreeSupportWindowSize sites S ≤ n := by
      apply Finset.sup_mono
      intro y hy
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S, hS, hy⟩)
    intro y hy
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (firstTreePhysicalSupport_subset_window sites S hp hy)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j, Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hle j).trans hj⟩
  · have hz (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
        (if x ∈ S then ENNReal.ofReal
          (‖firstTreeSourceGlobalCoefficient Q L M D twist ζ radius c sites i S‖ *
            Real.exp (a * anchoredTreeLength S)) else 0) = 0 := by
      by_cases hS : x ∈ S
      · have hp : ¬ FirstTreePhysicalSupport S := fun h => hx (h x hS)
        simp [firstTreeSourceGlobalCoefficient, hS, hp]
      · simp [hS]
    simp only [hz, tsum_zero, mul_zero]
    exact bot_le

end TiltedIsing.Impl.RG
