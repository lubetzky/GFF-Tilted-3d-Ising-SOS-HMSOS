-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTorusTail
import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Tactic

/-! # Planar tails of the centered physical ultraviolet scalar -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- A planar scalar row can survive centering only if one of its original
physical input supports meets a physical source endpoint. In particular
the free branch is charged at its actual edge (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarRow_zero_of_disjoint
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (h : ∀ v, Disjoint (hmsosSampledUVPlanarInputSupport (i.2 v)) (hmsosSampledUVSourceSupport E)) :
    hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i = 0 := by
  rw [hmsosMovingFirstStepSourceSummand_empty_eq_source_mul]
  dsimp only
  suffices heq : (∏ v, hmsosSampledUVPlanarSource E A (firstSourceFiniteInputMap E (i.2 v))) =
      ∏ v, hmsosSampledUVPlanarSource E 0 (firstSourceFiniteInputMap E (i.2 v)) by
    rw [heq, sub_self, zero_mul]
  apply Finset.prod_congr rfl
  intro v _
  have hmark (e : E) : (torusFirstStepSourceEdge e.val).1 ∈ hmsosSampledUVSourceSupport E :=
    Finset.mem_biUnion.mpr ⟨e.val, e.property, by simp⟩
  have hv := h v
  revert hv
  generalize i.2 v = input
  intro hv
  cases input with
  | inl p =>
    change rgPlanarPatternSourceMultiplier p.1 _ = rgPlanarPatternSourceMultiplier p.1 _
    unfold rgPlanarPatternSourceMultiplier
    apply Finset.prod_congr rfl
    intro g hg
    have hne (e : E) : torusFirstStepSourceEdge e.val ≠ g := by
      intro he
      have hg' : g.1 ∈ rgPlanarPatternSupportFinset p.1 :=
        (TorusFirstTreesPlanarInput.edges_spec (.inl p.1) hg).2.2.1
      exact Finset.disjoint_left.mp hv hg' (he ▸ hmark e)
    simp only [hne, ite_false, Finset.sum_const_zero]
  | inr e =>
    exact (Finset.disjoint_left.mp hv
      (show (torusFirstStepSourceEdge e.val).1 ∈ firstSourceFreeSupport e.val from
        Finset.mem_insert_self _ _) (hmark e)).elim

private theorem sampledUVPlanarSourceSupport_card_le (E : Finset CoefficientRgEdge) :
    (hmsosSampledUVSourceSupport E).card ≤ 2 * E.card := by
  unfold hmsosSampledUVSourceSupport
  exact (Finset.card_biUnion_le_card_mul E _ 2 (fun _ _ => Finset.card_le_two)).trans_eq (Nat.mul_comm _ _)

private theorem sampledUVPlanarRow_one_le_marks
    {E : Finset CoefficientRgEdge} {n : ℕ}
    (p : Fin n → FirstSourceFiniteInput E)
    (h : ∃ v, ¬ Disjoint (hmsosSampledUVPlanarInputSupport (p v)) (hmsosSampledUVSourceSupport E)) :
    (1 : ℝ≥0∞) ≤ ∑ v, ∑ x ∈ hmsosSampledUVPlanarInputSupport (p v),
      if x ∈ hmsosSampledUVSourceSupport E then 1 else 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨x, hx, hmark⟩ := Finset.not_disjoint_iff.mp hv
  calc
    (1 : ℝ≥0∞) ≤ ∑ x ∈ hmsosSampledUVPlanarInputSupport (p v),
        if x ∈ hmsosSampledUVSourceSupport E then 1 else 0 := by
      simpa only [hmark, ite_true] using
        (Finset.single_le_sum
          (f := fun x => if x ∈ hmsosSampledUVSourceSupport E then (1 : ℝ≥0∞) else 0)
          (fun _ _ => bot_le) hx)
    _ ≤ _ := Finset.single_le_sum
      (f := fun v => ∑ x ∈ hmsosSampledUVPlanarInputSupport (p v),
        if x ∈ hmsosSampledUVSourceSupport E then (1 : ℝ≥0∞) else 0)
      (fun _ _ => bot_le) (Finset.mem_univ v)

private theorem sampledUVPlanarLeg_tsum (E : Finset CoefficientRgEdge) :
    (∑' x : HexVertex, if x ∈ hmsosSampledUVSourceSupport E then (1 : ℝ≥0∞) else 0) =
      ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := hmsosSampledUVSourceSupport E)]
  · simp
  · intro x hx
    simp [hx]

/-- The omitted embedded planar row spends its size reserve on one
large interaction. The centered vacuum coordinate supplies its own
source root, including when a free edge is present. The hypotheses
are on the original coefficients of the mixed series and the reserved
rooted tree activity. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVOmittedPlanar_le_of_rootedReserve
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ η δ a : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) (ha : 0 < a)
    (hsize : (δ * (2 * (E.card : ℝ)) / (η * a)) ^ 2 ≤ (T.scale : ℝ))
    (activity : FirstSourceFiniteInput E → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞)
    (hsymm : ∀ x z, edge x z = edge z x)
    (hroot : ∀ x, firstTreePatternSeries hmsosSampledUVPlanarInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (hmsosSampledUVPlanarInputSupport p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ)
    (htuple : ∀ A, ‖A‖ ≤ ρ → ∀ (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)),
      ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i‖ ≤
        firstTreePatternTupleWeight hmsosSampledUVPlanarInputSupport activity edge i.2 /
          ((i.1 + 1).factorial : ℝ≥0∞)) :
    ∀ A, ‖A‖ ≤ ρ →
    (∑' i : {i : hmsosSampledUVEmbeddedPlanarSet T E // i.val ∉ hmsosSampledUVSmallPlanarSet T E a},
      ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i.val.val‖) ≤
      ENNReal.ofReal (Real.exp (-(η * a) * Real.sqrt (T.scale : ℝ))) := by
  intro A hA
  let I := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
  let support := hmsosSampledUVPlanarInputSupport (E := E)
  let leg (x : HexVertex) : ℝ≥0∞ := if x ∈ hmsosSampledUVSourceSupport E then 1 else 0
  let size (i : I) := ∑ v, ((support (i.2 v)).card : ℝ)
  let val (i : I) := hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i
  let tail (i : I) :=
    (if 2 * (a * (T.scale : ℝ)) ≤ size i then
      firstTreePatternTupleWeight support activity edge i.2 * ∑ v, ∑ x ∈ support (i.2 v), leg x
    else 0) / ((i.1 + 1).factorial : ℝ≥0∞)
  have htail : (∑' i, tail i) ≤ ENNReal.ofReal (Real.exp (-η * (2 * (a * (T.scale : ℝ))))) *
      (ENNReal.ofReal δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞)) := by
    rw [← sampledUVPlanarLeg_tsum E, ENNReal.tsum_sigma']
    have h := torusFirstTrees_sizeTail_le_of_reservedRooted support activity edge hsymm leg η
      (2 * (a * (T.scale : ℝ))) hη.le (ENNReal.ofReal δ) hroot
    simpa only [tail, size, div_eq_mul_inv, ENNReal.tsum_mul_right] using h
  refine le_trans ?_ (htail.trans ?_)
  · refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective.comp Subtype.val_injective) tail)
    change ENNReal.ofReal ‖val i.val.val‖ ≤ tail i.val.val
    let j := i.val.val
    have hlarge := i.property
    change ¬ (∀ v P, j.2 v = Sum.inl P → (rgPlanarPatternSize P.1 : ℝ) < a * (T.scale : ℝ)) at hlarge
    push Not at hlarge
    obtain ⟨v, P, hP, hl⟩ := hlarge
    have hsz : 2 * (a * (T.scale : ℝ)) ≤ size j := by
      apply le_trans _ (Finset.single_le_sum (f := fun v => ((support (j.2 v)).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v))
      rw [hP]
      change _ ≤ ((rgPlanarPatternSupportFinset P.1).card : ℝ)
      rw [rgPlanarPatternSupportFinset_card, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    change ENNReal.ofReal ‖val j‖ ≤ tail j
    by_cases hm : ∀ v, Disjoint (support (j.2 v)) (hmsosSampledUVSourceSupport E)
    · rw [show val j = 0 from hmsosSampledUVPlanarRow_zero_of_disjoint Q D L M sites member E A j hm,
        norm_zero, ENNReal.ofReal_zero]
      exact bot_le
    · push Not at hm
      have hmark := sampledUVPlanarRow_one_le_marks j.2 hm
      simp only [tail, ite_eq_left hsz]
      exact (htuple A hA j).trans (ENNReal.div_le_div_right (le_mul_of_one_le_right' hmark) _)
  · have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.property
    have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
      (Real.sqrt_le_left (by positivity)).2 (by
        rw [pow_two]
        exact le_mul_of_one_le_left (by positivity) hN)
    let P := δ * (2 * (E.card : ℝ))
    have hP : 0 ≤ P := by dsimp [P]; positivity
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-η * (2 * (a * (T.scale : ℝ))))) * ENNReal.ofReal P := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        dsimp only [P]
        rw [ENNReal.ofReal_mul hδ]
        apply mul_le_mul_of_nonneg_left _ bot_le
        rw [show 2 * (E.card : ℝ) = ((2 * E.card : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
        exact_mod_cast sampledUVPlanarSourceSupport_card_le E
      _ ≤ ENNReal.ofReal (P * Real.exp (-(2 * (η * a)) * Real.sqrt (T.scale : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm _ P]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP
        rw [show -η * (2 * (a * (T.scale : ℝ))) = -(2 * (η * a)) * (T.scale : ℝ) by ring]
        exact mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (by positivity))
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (hmsosSampledUVRate_absorb_of_size (mul_pos hη ha) hP (by positivity) hsize)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVPlanarMarkedTail_le_of_roots
    {E : Finset CoefficientRgEdge}
    (s : Set (FirstTreeInputTupleIndex (FirstSourceFiniteInput E)))
    (f : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) → ℝ≥0∞)
    (activity : FirstSourceFiniteInput E → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞)
    (hsymm : ∀ x z, edge x z = edge z x) (δ rate : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries hmsosSampledUVPlanarInputSupport activity edge x ≤ δ)
    (hvanish : ∀ i, (∀ v, Disjoint (hmsosSampledUVPlanarInputSupport (i.2 v))
      (hmsosSampledUVSourceSupport E)) → f i = 0)
    (htuple : ∀ i : s, f i.val ≤ rate *
      (firstTreePatternTupleWeight hmsosSampledUVPlanarInputSupport activity edge i.val.2 /
        ((i.val.1 + 1).factorial : ℝ≥0∞))) :
    (∑' i : s, f i.val) ≤ rate * (δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞)) := by
  let I := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
  let support := hmsosSampledUVPlanarInputSupport (E := E)
  let leg (x : HexVertex) : ℝ≥0∞ := if x ∈ hmsosSampledUVSourceSupport E then 1 else 0
  let mass (i : I) :=
    (firstTreePatternTupleWeight support activity edge i.2 * ∑ v, ∑ x ∈ support (i.2 v), leg x) /
      ((i.1 + 1).factorial : ℝ≥0∞)
  have hmass : (∑' i, mass i) ≤ δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) := by
    have hs := firstTreePatternMarkedSeries_bound support activity edge hsymm leg δ hroot
    have hleg : (∑' x, leg x) = ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) :=
      sampledUVPlanarLeg_tsum E
    rw [hleg] at hs
    rw [ENNReal.tsum_sigma']
    simpa only [mass, div_eq_mul_inv, ENNReal.tsum_mul_right] using hs
  calc
    _ ≤ ∑' i : s, rate * mass i.val := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases hm : ∀ v, Disjoint (support (i.val.2 v)) (hmsosSampledUVSourceSupport E)
      · rw [hvanish _ hm]
        exact bot_le
      · push Not at hm
        have hmark := sampledUVPlanarRow_one_le_marks i.val.2 hm
        have hweight : firstTreePatternTupleWeight support activity edge i.val.2 ≤
            firstTreePatternTupleWeight support activity edge i.val.2 *
              ∑ v, ∑ x ∈ support (i.val.2 v), leg x :=
          le_mul_of_one_le_right' hmark
        have hmass' : firstTreePatternTupleWeight support activity edge i.val.2 /
            ((i.val.1 + 1).factorial : ℝ≥0∞) ≤ mass i.val :=
          ENNReal.div_le_div_right hweight _
        exact (htuple i).trans (mul_le_mul_of_nonneg_left hmass' bot_le)
    _ ≤ ∑' i, rate * mass i :=
      ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ s))) (fun i => rate * mass i)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hmass bot_le

set_option backward.isDefEq.respectTransparency false in
/-- A finite rooted activity gives absolute summability of the whole
centered planar scalar. Apply the source-endpoint charge to all tuples
with the original Taylor factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarRows_summable_of_rootedMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (activity : FirstSourceFiniteInput E → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞)
    (hsymm : ∀ x y, edge x y = edge y x) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤) :
    let row := hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    (∀ x, firstTreePatternSeries support activity edge x ≤ δ) →
    (∀ i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E),
      ENNReal.ofReal ‖row i‖ ≤ firstTreePatternTupleWeight support activity edge i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞)) →
    Summable (fun i => ‖row i‖) := by
  intro row support hroot htuple
  let f := fun i => ENNReal.ofReal ‖row i‖
  have hvanish (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
      (hi : ∀ v, Disjoint (support (i.2 v)) (hmsosSampledUVSourceSupport E)) : f i = 0 := by
    dsimp only [f, row]
    rw [hmsosSampledUVPlanarRow_zero_of_disjoint Q D L M sites member E A i hi,
      norm_zero, ENNReal.ofReal_zero]
  have h := sampledUVPlanarMarkedTail_le_of_roots Set.univ f activity edge hsymm δ 1
    hroot hvanish (fun i => by simpa only [one_mul] using htuple i.val)
  rw [tsum_subtype, Set.indicator_univ, one_mul] at h
  exact (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _)
    (ENNReal.mul_ne_top hδ (ENNReal.natCast_ne_top _)) h).1

set_option backward.isDefEq.respectTransparency false in
/-- Sum a spatially reserved collision bound at physical source
endpoints. The input to the summation is the bound on each mixed tuple
with one factorial. Its support-independent rate is halved to absorb
the number of possible marks into the size cutoff. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPlanarCollision_le_of_weightedTuple
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (ρ b δ : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hsize : (δ * (2 * (E.card : ℝ)) / b) ^ 2 ≤ (T.scale : ℝ))
    (activity : FirstSourceFiniteInput E → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞)
    (hsymm : ∀ x z, edge x z = edge z x)
    (hroot : ∀ x, firstTreePatternSeries hmsosSampledUVPlanarInputSupport activity edge x ≤
      ENNReal.ofReal δ)
    (htuple : ∀ A, ‖A‖ ≤ ρ → ∀ (i : ↥((hmsosSampledUVEmbeddedPlanarSet T E)ᶜ)),
      ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i.val‖ ≤
        ENNReal.ofReal (Real.exp (-(2 * b) * Real.sqrt (T.scale : ℝ))) *
          (firstTreePatternTupleWeight hmsosSampledUVPlanarInputSupport activity edge i.val.2 /
            ((i.val.1 + 1).factorial : ℝ≥0∞))) :
    ∀ A, ‖A‖ ≤ ρ →
      (∑' i : ↥((hmsosSampledUVEmbeddedPlanarSet T E)ᶜ),
        ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i.val‖) ≤
        ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  intro A hA
  let rate := Real.exp (-(2 * b) * Real.sqrt (T.scale : ℝ))
  let f (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
    ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i‖
  have hvanish (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
      (hi : ∀ v, Disjoint (hmsosSampledUVPlanarInputSupport (i.2 v))
        (hmsosSampledUVSourceSupport E)) : f i = 0 := by
    dsimp only [f]
    rw [hmsosSampledUVPlanarRow_zero_of_disjoint Q D L M sites member E A i hi,
      norm_zero, ENNReal.ofReal_zero]
  have htail := sampledUVPlanarMarkedTail_le_of_roots (hmsosSampledUVEmbeddedPlanarSet T E)ᶜ f
    activity edge hsymm (ENNReal.ofReal δ) (ENNReal.ofReal rate) hroot hvanish (htuple A hA)
  refine htail.trans ?_
  have hcard : ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (E.card : ℝ)) := by
    rw [show 2 * (E.card : ℝ) = ((2 * E.card : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact_mod_cast sampledUVPlanarSourceSupport_card_le E
  calc
    _ ≤ ENNReal.ofReal (rate * (δ * (2 * (E.card : ℝ)))) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hδ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard bot_le) bot_le
    _ ≤ _ := by
      rw [mul_comm]
      exact ENNReal.ofReal_le_ofReal
        (hmsosSampledUVRate_absorb_of_size hb (by positivity) (by positivity) hsize)

end TiltedIsing.Impl.Transfer

end
