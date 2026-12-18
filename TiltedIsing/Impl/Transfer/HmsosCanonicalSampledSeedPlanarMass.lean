-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarTails
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceUnmarked
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylorWeight
import Mathlib.Tactic

/-! # All-output mass of the physical planar ultraviolet remainder -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The full sum over the planar exterior window fits the padded activity.
The window is any injective list of physical sites. The bound keeps the
actual connected coefficient, the free-input chart, and the connected
factorial. A single factor of two in the external leg budget pays both
output colours (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarWindowMass_le_of_gram
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (a : ℝ) (ha : 0 ≤ a)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    {d : ℕ} (site : Fin d → HexCoord) (hsite : Function.Injective site)
    (c : ℝ) (hc : 0 ≤ c)
    (i : FirstTreeInputTupleIndex P)
    (hdet : ∀ v, coefficient (i.2 v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input (i.2 v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
      ‖firstStepFamilySourceCombinedLogCoefficient L M D member c site input coefficient i U‖) ≤
      firstTreePatternTupleWeight
        (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
          firstTreePatchVertexEquiv)
        (fun p => ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
          (firstSourceCombinedData L M (input p)).2.2 (2 * c) (coefficient p) W B))
        (firstStepFamilyEndpointEdges D (2 * a)) i.2 / ((i.1 + 1).factorial : ℝ≥0∞) := by
  let P v := (firstSourceCombinedData L M (input (i.2 v))).2.2
  let e := firstStepFamilyPatchConvolutionVector P D member c site
  let b := 2 * c
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hleg (x : FirstTreePatchLabel (fun v => (firstSourceCombinedData L M (input (i.2 v))).1)) :
      (∑ j : Fin (2 * d), ‖e x j‖) ≤ firstStepFamilyPatchExternalBudget P D member b x := by
    have hn := C.externalExponent_pos.le
    have h := firstStepFamilyPatchConvolutionVector_weighted_budget P D member 0 c hn le_rfl hn
      hc (D.external_summable member) site hsite x
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    apply h.trans_eq
    simp only [firstStepFamilyPatchExternalBudget_eq_scale]
    unfold firstTreePatchLegScale b
    split_ifs <;> ring
  have hall := firstStepFamilyPatchCumulant_separateEnvelope_bound P D member (2 * a) b
    (by positivity) hb (coefficient ∘ i.2) e Cg u W B hgram hleg
  have hsupp (v : Fin (i.1 + 1)) := firstSourceCombinedPattern_support L M (input (i.2 v))
  simp only [P] at hall
  simp_rw [hsupp] at hall
  have hsum :
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖firstStepFamilySourceCombinedLogCoefficient L M D member c site input coefficient i U‖) =
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U
          (firstStepFamilyPatchCumulant P D member (coefficient ∘ i.2) e)‖) /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
    simp_rw [firstStepFamilySourceCombinedLogCoefficient, firstStepFamilySourceCombinedSeriesTerm,
      map_smul, norm_smul, norm_inv, Complex.norm_natCast,
      firstStepFamilySourceCombinedCumulant_coordinate_norm L M D member c site
        (input ∘ i.2) (coefficient ∘ i.2) hdet,
      mul_comm (((i.1 + 1).factorial : ℝ)⁻¹), ← div_eq_mul_inv,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((i.1 + 1).factorial : ℝ)),
      ENNReal.ofReal_natCast, div_eq_mul_inv, ← Finset.sum_mul]
    rfl
  rw [hsum]
  apply ENNReal.div_le_div_right
  refine hall.trans_eq ?_
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.mul_sum, ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · intro v _
    exact firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ hb _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The physical centered coefficient can be read in any containing window.
Scaling each exterior generator by `c` multiplies it by `c ^ S.card`.
The ordering sign is attached to the same physical support in every window
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummand_scaled_eq_window
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (c : ℝ) (n : ℕ) (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites n) :
    let term (B : CoefficientRgFiniteSource E) :=
      firstStepFamilySourceCombinedLogCoefficient L M D member c (firstTreeWindowSite sites n)
        (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarInputCoefficient Q D.weights E B) i
        (firstTreeWindowLabels sites n S)
    (c : ℂ) ^ S.card * hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i =
      initialEndpoint_supportSign sites S * (term A - term 0) := by
  intro term
  let m := firstTreeSupportWindowSize sites S
  let f : Fin m → Fin n := Fin.castLE (firstTreeSupportWindowSize_le sites n S hS)
  let U := firstTreeWindowLabels sites m S
  let V := firstTreeWindowLabels sites n S
  let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
  let p := firstSourceFiniteInputMap E ∘ i.2
  let K (B : CoefficientRgFiniteSource E) (b : ℝ) (d : ℕ) :=
    movingFirstSourceCombinedCumulant L M D member b (firstTreeWindowSite sites d) p (coeff B ∘ i.2)
  have hphys := firstTreeWindowSupport_physical sites n S hS
  have hm := firstTreePhysicalSupport_subset_window sites S hphys
  have himage : U.image (firstTreeOutputIndex f) = V :=
    firstTreeWindowLabels_extend sites (firstTreeSupportWindowSize_le sites n S hS) S hm
  have hcard : U.card = S.card := by
    rw [← firstTreeWindowLabels_image sites m S hm, Finset.card_image_of_injective _
      (firstTreeWindowOutput_injective sites m)]
  have hsite : firstTreeWindowSite sites n ∘ f = firstTreeWindowSite sites m := rfl
  have hterm (B : CoefficientRgFiniteSource E) :
      term B = (c : ℂ) ^ S.card *
        firstStepFamilySourceCombinedLogCoefficient L M D member 1 (firstTreeWindowSite sites m)
          (firstSourceFiniteInputMap E) (coeff B) i U := by
    have he := firstTreeOrderedRestriction_coordinate
      (OrderEmbedding.ofStrictMono (firstTreeOutputIndex f)
        (firstTreeOutputIndex_strictMono f (fun _ _ h => h))) U (K B c n)
    change (monomialBasis m).coord U (ExteriorAlgebra.map (firstTreeOutputRestriction f) (K B c n)) =
      (monomialBasis n).coord (U.image (firstTreeOutputIndex f)) (K B c n) at he
    have hr : ExteriorAlgebra.map (firstTreeOutputRestriction f) (K B c n) = K B c m := by
      dsimp only [K]
      rw [movingFirstSourceCombinedCumulant_restrict, hsite]
    rw [hr, himage] at he
    have hk : (monomialBasis m).coord U (K B c m) =
        (c : ℂ) ^ S.card * (monomialBasis m).coord U (K B 1 m) := by
      dsimp only [K]
      rw [movingFirstSourceCombinedCumulant_scale_coordinate, hcard]
    dsimp [term, firstStepFamilySourceCombinedLogCoefficient, firstStepFamilySourceCombinedSeriesTerm]
    simp only [map_smul, smul_eq_mul]
    change _ * (monomialBasis n).coord V (K B c n) =
      _ * (_ * (monomialBasis m).coord U (K B 1 m))
    rw [← he, hk, mul_left_comm]
  rw [hterm A, hterm 0, ← mul_sub]
  unfold hmsosMovingFirstStepSourceSummand
  rw [ite_eq_left hphys]
  change _ * (initialEndpoint_supportSign sites S * _) = _
  exact mul_left_comm _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The all-output mass bound for the actual centered planar tuple,
including its two labelled interactions and physical free inputs.
The two padded activities bound the rows at `A` and at zero on the same
window. Exhausting the plane does not enlarge either activity
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummand_mass_le_of_gram
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
    let support p := (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
      firstTreePatchVertexEquiv
    let activity X p := ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
      (firstSourceCombinedData L M (input p)).2.2 (2 * c) (coeff X p) W B)
    let edge := firstStepFamilyEndpointEdges D (2 * a)
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ v, coeff X (i.2 v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input (i.2 v))).2.2 D.weights).det ≠ 0) →
    (∑' S : Finset FieldOccurrence, ENNReal.ofReal
      (c ^ S.card * ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i‖)) ≤
      (firstTreePatternTupleWeight support (activity A) edge i.2 +
        firstTreePatternTupleWeight support (activity 0) edge i.2) /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
  intro input coeff support activity edge hdet
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let s' := s.filter FirstTreePhysicalSupport
  let n := s'.sup (firstTreeSupportWindowSize sites)
  let f := firstTreeWindowLabels sites n
  let mass (S : Finset FieldOccurrence) := ENNReal.ofReal
    (c ^ S.card * ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i‖)
  let term X := firstStepFamilySourceCombinedLogCoefficient L M D member c (firstTreeWindowSite sites n)
    input (coeff X) i
  have fits {S : Finset FieldOccurrence} (h : S ∈ s') : S ⊆ firstTreeWindowSupport sites n := by
    have hsize : firstTreeSupportWindowSize sites S ≤ n := Finset.le_sup h
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (firstTreePhysicalSupport_subset_window sites S (Finset.mem_filter.mp h).2 hx)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hsize) j, Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hsize j).trans hj⟩
  have hinj : Set.InjOn f s' := by
    intro S hS R hR he
    simpa only [f, firstTreeWindowLabels_image sites n S (fits hS),
      firstTreeWindowLabels_image sites n R (fits hR)] using
      congrArg (Finset.image (firstTreeWindowOutput sites n)) he
  have hmass (S : Finset FieldOccurrence) (hS : S ∈ s') :
      mass S ≤ ENNReal.ofReal ‖term A (f S) - term 0 (f S)‖ := by
    have h := congrArg norm
      (hmsosSampledUVPlanarSummand_scaled_eq_window Q D L M sites member E A i c n S (fits hS))
    dsimp only at h
    have hs : ‖initialEndpoint_supportSign sites S‖ = 1 := by
      have hi : Function.Injective (initialEndpoint_windowTuple sites
          (firstTreeSupportWindowSize sites S)
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
        (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
      obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hi
      unfold initialEndpoint_supportSign
      rw [hσ]
      rcases Int.units_eq_one_or σ.sign with hsign | hsign <;> simp [hsign]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      norm_mul, hs, one_mul] at h
    exact ENNReal.ofReal_le_ofReal h.le
  change (∑ S ∈ s, mass S) ≤ _
  rw [← Finset.sum_filter_of_ne (p := FirstTreePhysicalSupport) (fun S _ hS => by
    by_contra hn
    exact hS (by simp [mass, hmsosMovingFirstStepSourceSummand, hn]))]
  change (∑ S ∈ s', mass S) ≤ _
  calc
    _ ≤ ∑ S ∈ s', ENNReal.ofReal ‖term A (f S) - term 0 (f S)‖ :=
      Finset.sum_le_sum hmass
    _ = ∑ U ∈ s'.image f, ENNReal.ofReal ‖term A U - term 0 U‖ :=
      by rw [Finset.sum_image hinj]
    _ ≤ ∑ U : Finset (Fin (2 * n)), ENNReal.ofReal ‖term A U - term 0 U‖ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ (∑ U, ENNReal.ofReal ‖term A U‖) + ∑ U, ENNReal.ofReal ‖term 0 U‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun U _ => (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans_eq
        (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      rw [ENNReal.add_div]
      exact add_le_add
        (hmsosSampledUVPlanarWindowMass_le_of_gram D member L M input (coeff A) a ha Cg u W B
          hgram _ (fun _ _ h => Fin.ext (sites.injective h)) c hc i (hdet A (by simp)))
        (hmsosSampledUVPlanarWindowMass_le_of_gram D member L M input (coeff 0) a ha Cg u W B
          hgram _ (fun _ _ h => Fin.ext (sites.injective h)) c hc i (hdet 0 (by simp)))

set_option backward.isDefEq.respectTransparency false in
/-- Centering vanishes at every exterior support if the labelled inputs
miss the source support. A free-edge vertex cannot occur in such a
tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummand_zero_of_disjoint
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence)
    (h : ∀ v, Disjoint (hmsosSampledUVPlanarInputSupport (i.2 v)) (hmsosSampledUVSourceSupport E)) :
    hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i = 0 := by
  by_cases hphys : FirstTreePhysicalSupport S
  · let n := firstTreeSupportWindowSize sites S
    have he := hmsosSampledUVPlanarSummand_scaled_eq_window Q D L M sites member E A i
      1 n S (firstTreePhysicalSupport_subset_window sites S hphys)
    simp only [Complex.ofReal_one, one_pow, one_mul] at he
    rw [he]
    let K (b : Fin (i.1 + 1) → ℂ) :=
      (monomialBasis n).coord (firstTreeWindowLabels sites n S)
        (((i.1 + 1).factorial : ℂ)⁻¹ • firstStepFamilySourceCombinedCumulant L M D member
          1 (firstTreeWindowSite sites n) (firstSourceFiniteInputMap E ∘ i.2) b)
    change initialEndpoint_supportSign sites S *
      (K (fun v => hmsosSampledUVPlanarInputCoefficient Q D.weights E A (i.2 v)) -
        K (fun v => hmsosSampledUVPlanarInputCoefficient Q D.weights E 0 (i.2 v))) = 0
    suffices heq : (fun v => hmsosSampledUVPlanarInputCoefficient Q D.weights E A (i.2 v)) =
        fun v => hmsosSampledUVPlanarInputCoefficient Q D.weights E 0 (i.2 v) by
      rw [heq, sub_self, mul_zero]
    funext v
    have hv := h v
    generalize i.2 v = p at hv ⊢
    have hmark (e : E) : (torusFirstStepSourceEdge e.val).1 ∈ hmsosSampledUVSourceSupport E :=
      Finset.mem_biUnion.mpr ⟨e.val, e.property, by simp⟩
    cases p with
    | inl p =>
      dsimp only [hmsosSampledUVPlanarInputCoefficient, Function.comp_apply, firstSourceFiniteInputMap,
        Sum.map_inl, id_eq, firstSourceCombinedCoefficient]
      congr 1
      unfold rgPlanarPatternSourceMultiplier
      apply Finset.prod_congr rfl
      intro g hg
      have hne (e : E) : torusFirstStepSourceEdge e.val ≠ g := by
        intro h
        have hg' : g.1 ∈ rgPlanarPatternSupportFinset p.1 :=
          (TorusFirstTreesPlanarInput.edges_spec (.inl p.1) hg).2.2.1
        exact Finset.disjoint_left.mp hv hg' (h ▸ hmark e)
      simp only [hne, ite_false, Finset.sum_const_zero]
    | inr e =>
      exact (Finset.disjoint_left.mp hv
        (show (torusFirstStepSourceEdge e.val).1 ∈ firstSourceFreeSupport e.val from
          Finset.mem_insert_self _ _) (hmark e)).elim
  · simp [hmsosMovingFirstStepSourceSummand, hphys]

private theorem sampledUVPlanarCollision_reservedTree_le
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    {E : Finset CoefficientRgEdge} {r : ℕ} (p : Fin (r + 1) → FirstSourceFiniteInput E)
    (activity : FirstSourceFiniteInput E → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) :
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    let edge b x y := firstStepFamilyEndpointEdges D b (firstTreePatchVertexEquiv x)
      (firstTreePatchVertexEquiv y)
    let reserve P := ENNReal.ofReal (Real.exp (a * (support P).card)) * activity P
    let rate := a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))
    ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (((Finset.univ.biUnion (support ∘ p)).image Prod.fst : Finset HexCoord) : Set HexCoord) →
    ENNReal.ofReal (Real.exp rate) * firstTreePatternTupleWeight support activity (edge 0) p ≤
        firstTreePatternTupleWeight support reserve (edge (2 * a)) p := by
  intro support edge reserve rate hcoll
  let input := firstSourceFiniteInputMap E
  let pattern := firstSourceCombinedPattern ∘ input
  have hs (P : FirstSourceFiniteInput E) : rgPlanarPatternSupportFinset (pattern P) = support P :=
    sampledUVPlanarPattern_support P
  have hcoll' : ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((Finset.univ.biUnion fun v => rgPlanarPatternSupportFinset (pattern (p v))).image
        Prod.fst : Finset HexCoord) : Set HexCoord) := by
    rw [show (fun v => rgPlanarPatternSupportFinset (pattern (p v))) = support ∘ p from
      funext fun v => hs (p v)]
    exact hcoll
  have h := hmsosSampledUVPlanarCollision_supportTreeWeight_le F hT pattern p hcoll' activity
    (edge 0) a ha
  have hact (P : FirstSourceFiniteInput E) :
      Real.exp (2 * a * (rgPlanarPatternSize (pattern P) : ℝ)) =
        Real.exp (a * (support P).card) := by
    rw [← hs P, rgPlanarPatternSupportFinset_card, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  dsimp only at h
  simp only [hs, hact] at h
  exact h.trans (firstSourceTupleWeight_mono_kernel support reserve
    (fun x y => sampledUVPlanarEdge_spatialReserve D a ha x y) p)

set_option backward.isDefEq.respectTransparency false in
/-- The all-output planar ultraviolet tails at a single source amplitude.
The size penalty removes omitted large patterns and the spatial penalty
removes colliding lifts. Both penalties are paid before summing the
labelled input tuples. Every surviving tuple meets the physical source
support. There is one connected factorial in each bound and the rate
has no torus or twist dependence (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummand_tails_le_of_reservedMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (a c cutoff : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (base : FirstSourceFiniteInput E → ℝ≥0∞) (δ : ℝ≥0∞) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    let activity p := 2 * base p
    let reserve p := ENNReal.ofReal (Real.exp (a * (support p).card)) * activity p
    let edge x y := firstStepFamilyEndpointEdges D (2 * a)
      (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
    let mass (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
      ∑' S : Finset FieldOccurrence, ENNReal.ofReal
        (c ^ S.card * ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i‖)
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p, coeff X p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input p)).2.2 D.weights).det ≠ 0) →
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p,
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L M (input p)).2.2 (2 * c) (coeff X p) W B) ≤ base p) →
    (∀ x, firstTreePatternSeries support reserve edge x ≤ δ) →
    (∑' i, mass i) ≤ δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) ∧
    (∑' i : {i : hmsosSampledUVEmbeddedPlanarSet T E // i.val ∉ hmsosSampledUVSmallPlanarSet T E cutoff},
      mass i.val.val) ≤ ENNReal.ofReal (Real.exp (-a * (2 * (cutoff * (T.scale : ℝ))))) *
        (δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞)) ∧
    (∑' i : ↥((hmsosSampledUVEmbeddedPlanarSet T E)ᶜ), mass i.val) ≤
      ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) *
        (δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞)) := by
  intro input coeff support activity reserve edge mass hdet hbase hroot
  let I := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
  let k x y := firstStepFamilyEndpointEdges D 0 (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  let omitted := {i : I | i ∈ hmsosSampledUVEmbeddedPlanarSet T E ∧
    i ∉ hmsosSampledUVSmallPlanarSet T E cutoff}
  have hsymm (x y) : edge x y = edge y x := firstStepFamilyEndpointEdges_symm D _ _ _
  have hvanish (i : I) (hi : ∀ v, Disjoint (support (i.2 v)) (hmsosSampledUVSourceSupport E)) :
      mass i = 0 := by
    simp only [mass, hmsosSampledUVPlanarSummand_zero_of_disjoint Q D L M sites member E A i _ hi,
      norm_zero, mul_zero, ENNReal.ofReal_zero, tsum_zero]
  have htuple (b : ℝ) (hb : 0 ≤ b) (i : I) :
      mass i ≤ firstTreePatternTupleWeight support activity
          (fun x y => firstStepFamilyEndpointEdges D (2 * b)
            (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)) i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
    let k' x y := firstStepFamilyEndpointEdges D (2 * b) (firstTreePatchVertexEquiv x)
      (firstTreePatchVertexEquiv y)
    have h := hmsosSampledUVPlanarSummand_mass_le_of_gram Q D L M sites member E A i b c hb hc
      Cg u W B hgram (fun X hX v => hdet X hX (i.2 v))
    simp only [sampledUVPlanarTreeWeight_image, sampledUVPlanarPattern_support] at h
    refine h.trans (ENNReal.div_le_div_right ?_ _)
    refine (add_le_add
      (sampledUVPlanarTupleWeight_mono_activity support (hbase A (by simp)) k' i.2)
      (sampledUVPlanarTupleWeight_mono_activity support (hbase 0 (by simp)) k' i.2)).trans ?_
    rw [← two_mul]
    exact sampledUVPlanarTupleWeight_two_le support base k' i.2
  have hsize (i : I) :
      firstTreePatternTupleWeight support reserve edge i.2 =
        ENNReal.ofReal (Real.exp (a * ∑ v, ((support (i.2 v)).card : ℝ))) *
          firstTreePatternTupleWeight support activity edge i.2 := by
    rw [← firstSourceTupleWeight_mul]
    congr 1
    rw [Finset.prod_congr rfl (fun _ _ => rfl), ← ENNReal.ofReal_prod_of_nonneg]
    · rw [← Real.exp_sum, Finset.mul_sum]
    · exact fun _ _ => Real.exp_nonneg _
  constructor
  · have hrow (i : I) : mass i ≤ firstTreePatternTupleWeight support reserve edge i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
      refine (htuple a ha i).trans (ENNReal.div_le_div_right ?_ _)
      rw [hsize]
      have hn : 0 ≤ a * ∑ v, ((support (i.2 v)).card : ℝ) :=
        mul_nonneg ha (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hn))
    have h := sampledUVPlanarMarkedTail_le_of_roots Set.univ mass reserve edge hsymm δ 1
      hroot hvanish (fun i => by rw [one_mul]; exact hrow i.val)
    simpa only [tsum_subtype, Set.indicator_univ, one_mul] using h
  constructor
  · let rate := ENNReal.ofReal (Real.exp (-a * (2 * (cutoff * (T.scale : ℝ)))))
    have h := sampledUVPlanarMarkedTail_le_of_roots omitted mass reserve edge hsymm δ rate
      hroot hvanish (fun i => by
        have hi := i.property.2
        change ¬ (∀ v P, i.val.2 v = Sum.inl P →
          (rgPlanarPatternSize P.1 : ℝ) < cutoff * (T.scale : ℝ)) at hi
        push Not at hi
        obtain ⟨v, P, hv, hl⟩ := hi
        have hs : 2 * (cutoff * (T.scale : ℝ)) ≤ ∑ v, ((support (i.val.2 v)).card : ℝ) := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun v => ((support (i.val.2 v)).card : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v))
          rw [hv]
          change _ ≤ ((rgPlanarPatternSupportFinset P.1).card : ℝ)
          rw [rgPlanarPatternSupportFinset_card, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hl (by norm_num)
        refine (htuple a ha i.val).trans ?_
        rw [← mul_div_assoc, hsize, ← mul_assoc]
        apply ENNReal.div_le_div_right
        apply le_mul_of_one_le_left'
        dsimp only [rate]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hs ha])))
    let j : {i : hmsosSampledUVEmbeddedPlanarSet T E //
        i.val ∉ hmsosSampledUVSmallPlanarSet T E cutoff} → omitted :=
      fun i => ⟨i.val.val, i.val.property, i.property⟩
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (show Function.Injective j from fun _ _ hij => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun u : omitted => u.val) hij)
      (fun i : omitted => mass i.val)).trans h
  · let rate := a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))
    rw [neg_mul]
    change _ ≤ ENNReal.ofReal (Real.exp (-rate)) * _
    refine sampledUVPlanarMarkedTail_le_of_roots (hmsosSampledUVEmbeddedPlanarSet T E)ᶜ mass reserve edge hsymm δ
      (ENNReal.ofReal (Real.exp (-rate))) hroot hvanish fun i => ?_
    have htree := sampledUVPlanarCollision_reservedTree_le hT D i.val.2 activity a ha i.property
    have hmass : mass i.val ≤ firstTreePatternTupleWeight support activity k i.val.2 /
        ((i.val.1 + 1).factorial : ℝ≥0∞) := by
      simpa only [k, mul_zero] using htuple 0 le_rfl i.val
    refine hmass.trans ?_
    rw [← mul_div_assoc]
    apply ENNReal.div_le_div_right
    have hinv : ENNReal.ofReal (Real.exp (-rate)) * ENNReal.ofReal (Real.exp rate) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    calc
      _ = ENNReal.ofReal (Real.exp (-rate)) *
          (ENNReal.ofReal (Real.exp rate) * firstTreePatternTupleWeight support activity k i.val.2) := by
        rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left htree bot_le

end TiltedIsing.Impl.Transfer

end
