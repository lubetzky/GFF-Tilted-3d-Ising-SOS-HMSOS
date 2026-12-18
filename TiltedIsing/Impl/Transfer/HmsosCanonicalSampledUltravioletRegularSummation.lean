-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTail
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Summing the regular sampled ultraviolet fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

abbrev HmsosSampledUVTorusTuple (T : RGTorusShape) (E : Finset CoefficientRgEdge) :=
  FirstTreeInputTupleIndex (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))

/-- Regularity cuts off the interaction sizes. A free edge stays on its
own branch even when the same edge occurs as an interaction. -/
@[expose] def hmsosSampledUVRegularTorusSet (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (a : ℝ) : Set (HmsosSampledUVTorusTuple T E) :=
  {i | ∀ v P, i.2 v = Sum.inl P → (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ)}

/-- The size test for the physical planar row, before taking its embedded
part. Thin and fat labels have the same size. -/
@[expose] def hmsosSampledUVSmallPlanarSet (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (a : ℝ) : Set (FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
  {i | ∀ v P, i.2 v = Sum.inl P → (rgPlanarPatternSize P.1 : ℝ) < a * (T.scale : ℝ)}

/-- Actual planar support of a labelled interaction or free-edge input. -/
@[expose] noncomputable def hmsosSampledUVPlanarInputSupport {E : Finset CoefficientRgEdge} :
    FirstSourceFiniteInput E → Finset HexVertex :=
  Sum.elim (fun P => rgPlanarPatternSupportFinset P.1) (fun e => firstSourceFreeSupport e.val)

/-- Both branches contribute their actual cells to the embedding test. -/
@[expose] noncomputable def hmsosSampledUVEmbeddedPlanarSet (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) : Set (FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
  {i | Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    (((Finset.univ.biUnion (hmsosSampledUVPlanarInputSupport ∘ i.2)).image Prod.fst :
      Finset HexCoord) : Set HexCoord)}

theorem hmsosSampledUVEmbeddedPlanar_input_injOn
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)}
    (hi : i ∈ hmsosSampledUVEmbeddedPlanarSet T E) (v : Fin (i.1 + 1)) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (hmsosSampledUVPlanarInputSupport (i.2 v) : Set HexVertex) := by
  let support := hmsosSampledUVPlanarInputSupport (E := E)
  have hcell (x : HexVertex) (hx : x ∈ support (i.2 v)) :
      x.1 ∈ (Finset.univ.biUnion (support ∘ i.2)).image Prod.fst :=
    Finset.mem_image_of_mem Prod.fst (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩)
  intro x hx x' hx' h
  exact Prod.ext (hi (hcell x hx) (hcell x' hx') (congrArg Prod.fst h))
    ((quotientHex_eq_iff _ x x').mp h).2

/-- Project the labelled interaction or free edge of an embedded tuple. -/
@[expose] noncomputable def hmsosSampledUVProjectInput (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) :
    (j : FirstSourceFiniteInput E) →
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (hmsosSampledUVPlanarInputSupport j : Set HexVertex) →
      TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
  | .inl P, h => .inl (torusFirstTrees_projectPlanarPattern T P.1 h)
  | .inr e, _ => .inr ⟨rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val),
      Finset.mem_image_of_mem _ e.property⟩

set_option backward.isDefEq.respectTransparency false in
/-- Interaction projection preserves size and the interaction tag. -/
theorem hmsosSampledUVProjectInput_size (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (j : FirstSourceFiniteInput E)
    (hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (hmsosSampledUVPlanarInputSupport j : Set HexVertex))
    (P : RGTorusPattern T) (h : hmsosSampledUVProjectInput T E j hj = Sum.inl P) :
    ∃ u : FirstTreeCanonicalInput, j = Sum.inl u ∧ rgTorusPatternSize P = rgPlanarPatternSize u.1 := by
  cases j with
  | inl u =>
    change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset u.1 : Set HexVertex) at hj
    have he : torusFirstTrees_projectPlanarPattern T u.1 hj = P := Sum.inl.inj h
    exact ⟨u, rfl, he ▸ torusFirstStep_projectPlanarPattern_size T u.1 hj⟩
  | inr e =>
    simp [hmsosSampledUVProjectInput] at h

/-- Projection of an embedded small planar tuple lands in the regular torus
row and preserves the activity order. -/
@[expose] noncomputable def hmsosSampledUVRegularProjection (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) (a : ℝ)
    (i : {i : hmsosSampledUVEmbeddedPlanarSet T E // i.val ∈ hmsosSampledUVSmallPlanarSet T E a}) :
    hmsosSampledUVRegularTorusSet T E a := by
  let p := i.val.val
  let h (v : Fin (p.1 + 1)) := hmsosSampledUVEmbeddedPlanar_input_injOn i.val.property v
  let q v := hmsosSampledUVProjectInput T E (p.2 v) (h v)
  refine ⟨⟨p.1, q⟩, ?_⟩
  intro v P hv
  obtain ⟨u, hu, hsize⟩ := hmsosSampledUVProjectInput_size T E (p.2 v) (h v) P hv
  rw [hsize]
  exact i.property v u hu

set_option backward.isDefEq.respectTransparency false in
/-- Every physical input in a mixed regular fibre is a unique period
translate of its reference input. The interaction tag is selected on the
plane, and the free branch uses the actual source edge in the tuple. -/
theorem hmsosSampledUVProjectInput_existsUnique_periodLift
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    (E : Finset CoefficientRgEdge)
    (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hsmall : ∀ P, p = Sum.inl P → (rgPlanarPatternSize P : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (j : FirstSourceFiniteInput E)
    (hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (hmsosSampledUVPlanarInputSupport j : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val (hmsosSampledUVProjectInput T E j hj)) :
    ∃! d : rgPeriodLattice T.basis, ∃ b : Bool, firstSourceFiniteInputMap E j =
      (hmsosSampledUVTranslateInput d.val p).combined b := by
  cases p with
  | inl P =>
    cases j with
    | inr e => simp [TorusFirstTreesPlanarInput.project, hmsosSampledUVProjectInput] at hq
    | inl u =>
      let P' := torusFirstTrees_projectPlanarPattern T P hi
      change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset u.1 : Set HexVertex) at hj
      have he : torusFirstTrees_projectPlanarPattern T u.1 hj = P' := (Sum.inl.inj hq).symm
      have hp : torusFirstStepPlanarPatternProjection T P = some P' :=
        (torusFirstStepPlanarPatternProjection_eq_some_iff T P P').mpr ⟨hi, rfl⟩
      have hu : torusFirstStepPlanarPatternProjection T u.1 = some P' :=
        (torusFirstStepPlanarPatternProjection_eq_some_iff T u.1 P').mpr ⟨hj, he⟩
      let e := torusFirstStepPeriodLiftEquiv F T hT P (hsmall P rfl) P' hp
      let d := e.symm ⟨u.1, hu⟩
      have hd : firstBulkTranslatePattern d.val P = u.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨u.1, hu⟩)
      refine ⟨d, ⟨u.2, ?_⟩, ?_⟩
      · change Sum.inl u = (Sum.inl (firstBulkTranslatePattern d.val P, u.2) : FirstSourceCombinedInput)
        exact congrArg Sum.inl (Prod.ext hd.symm rfl)
      · rintro d' ⟨b, hb⟩
        change Sum.inl u = (Sum.inl (firstBulkTranslatePattern d'.val P, b) : FirstSourceCombinedInput) at hb
        apply e.injective
        apply Subtype.ext
        exact (congrArg Prod.fst (Sum.inl.inj hb)).symm.trans hd.symm
  | inr e =>
    cases j with
    | inl P => simp [TorusFirstTreesPlanarInput.project, hmsosSampledUVProjectInput] at hq
    | inr f =>
      have hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) =
          rgPlanarEdgeOrbit T e.val := (Sum.inr.inj hq).symm
      have hmem : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈
          (TorusFirstTreesPlanarInput.edges (.inr e)).image (rgPlanarEdgeOrbit T) := by
        rw [hf]
        exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
      obtain ⟨d, hd, huniq⟩ :=
        hmsosSampledUVSourceEdge_existsUnique_period T (.inr e) hi f.val hmem
      let lifted (z : rgPeriodLattice T.basis) : TorusFirstTreesPlanarSourceEdge :=
        ⟨rgTranslatePlanarEdge z.val e.val, honeycomb_translate_adj z.val e.property.1, e.property.2⟩
      have hiff (z : rgPeriodLattice T.basis) (b : Bool) :
          torusFirstStepSourceEdge f.val ∈
            (hmsosSampledUVTranslateInput z.val (.inr e)).edges ↔
          firstSourceFiniteInputMap E (.inr f) = (hmsosSampledUVTranslateInput z.val (.inr e)).combined b := by
        change torusFirstStepSourceEdge f.val ∈ ({(lifted z).val} : Finset (HexVertex × HexVertex)) ↔
          (Sum.inr f.val : FirstSourceCombinedInput) = Sum.inr (torusFirstTreesPlanarSourceEquiv (lifted z))
        rw [Finset.mem_singleton, Sum.inr.injEq]
        change (torusFirstTreesPlanarSourceEquiv.symm f.val).val = (lifted z).val ↔ _
        rw [Subtype.val_inj, ← torusFirstTreesPlanarSourceEquiv.apply_eq_iff_eq,
          torusFirstTreesPlanarSourceEquiv.apply_symm_apply]
      exact ⟨d, ⟨false, (hiff d false).mp hd⟩, fun z ⟨b, hz⟩ => huniq z ((hiff z b).mpr hz)⟩

private theorem sampledUV_tsum_fibres {I J : Type} (project : J → I) (plane : J → ℂ)
    (hp : Summable plane) :
    (∑' i : I, ∑' j : project ⁻¹' {i}, plane j.val) = ∑' j, plane j := by
  let e := Equiv.sigmaFiberEquiv project
  have hs := e.summable_iff.mpr hp
  have hf (i : I) : Summable (fun j : project ⁻¹' {i} => plane j.val) :=
    hp.comp_injective Subtype.val_injective
  exact (hs.tsum_sigma' hf).symm.trans (e.tsum_eq plane)

/-- Absolute torus summability follows from the saturated physical
tuple bound and a finite reserved rooted mass. The source is centered
before applying the marked sum, which also includes source-only tuples. -/
theorem hmsosSampledUVTorusRows_summable_norm_of_saturatedRoots
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) (E : Finset CoefficientRgEdge) (ρ η δ : ℝ) (hη : 0 ≤ η) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let X := QuotientHexVertex (rgPeriodLattice T.basis)
    ∀ (activity : TorusFirstTreesInput T S → ℝ≥0∞) (edge : X → X → ℝ≥0∞),
    (∀ x x', edge x x' = edge x' x) →
    (∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ (i : HmsosSampledUVTorusTuple T E),
      ENNReal.ofReal (‖hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)))‖ *
        ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity edge i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞)) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ →
      Summable (fun i : HmsosSampledUVTorusTuple T E =>
        ‖(hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
          hmsosSampledUVTupleSource i.2 0) * hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅‖) := by
  intro S X activity edge hsymm hroot htuple A hA
  let q (e : E) := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)
  let R (e : RGTorusEdgeOrbit T) := ∑ x : E, if q x = e then ρ else 0
  let Aₜ := torusFirstStepProjectSources T E A
  have hR (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ R e := by
    unfold Aₜ torusFirstStepProjectSources R
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : q x = e
    · simpa [q, hx] using (norm_le_pi_norm A x).trans hA
    · simp [q, hx]
  have hprofile : (fun e => (R e : ℂ)) =
      torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)) := by
    funext e
    unfold R torusFirstStepProjectSources
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q x = e <;> simp_all [q]
  have hsupport (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩))
  have hsize (i : HmsosSampledUVTorusTuple T E) :
      True → (0 : ℝ) ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) :=
    fun _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h := hmsosSampledUVMarkedSizeTail_le_of_rootedReserve F β ξ T hT w y P S R ∅
    activity edge hsymm η hη (ENNReal.ofReal δ) hroot
    (fun r p => by simpa only [hprofile] using htuple ⟨r,p⟩) (fun _ => True) 0 hsize Aₜ hsupport hR
  simp only [ite_true, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
  exact (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) h).1

/-- Sum the literal embedded planar row by the actual quotient fibres.
A rooted bound on the signed error in each regular fibre is sufficient
for the regular conjunct of the UV disc estimate. The summed constant
uses the number of physical source edges and the reserved rooted mass
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularDisc_le_of_fibreMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {Cf : FirstStepFamilyConstants}
    (Kf : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a c κ δ η : ℝ)
    (hη : 0 < η) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x x', edge x x' = edge x' x) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := HmsosSampledUVTorusTuple T E
    let IP := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
    let regular := hmsosSampledUVRegularTorusSet T E a
    let embedded := hmsosSampledUVEmbeddedPlanarSet T E
    let small := hmsosSampledUVSmallPlanarSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : IP) :=
      hmsosMovingFirstStepSourceSummand Q Kf L packing sites z E A ∅ i
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let inc (r : ℕ) := ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2)
    let mass (i : IT) :=
      (inc i.1 * firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let Cr := κ * (((E.card : ℝ) / η + 2) * (δ * E.card))
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) edge x ≤ ENNReal.ofReal δ) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i : regular => torus A i.val) ∧ Summable (plane A)) →
    (∀ A, ‖A‖ ≤ ρ → ∀ i : regular,
      ENNReal.ofReal ‖torus A i.val - ∑' j : project ⁻¹' {i}, plane A j.val.val.val‖ ≤
        ENNReal.ofReal (κ * rate) * mass i.val) →
    ∀ A, ‖A‖ ≤ ρ →
      Summable (fun i : regular => ‖torus A i.val‖) ∧
      Summable (fun i => ‖plane A i‖) ∧
      ‖(∑' i : regular, torus A i.val) -
        ∑' i : {i : embedded // i.val ∈ small}, plane A i.val.val‖ ≤ Cr * rate := by
  intro S IT IP regular embedded small project torus plane marks leg support inc mass rate Cr
    hroot hsumm hlocal A hA
  obtain ⟨ht, hp⟩ := hsumm A hA
  refine ⟨ht.norm, hp.norm, ?_⟩
  let plane' (j : {j : embedded // j.val ∈ small}) := plane A j.val.val
  have hpinj : Function.Injective (fun j : {j : embedded // j.val ∈ small} => j.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hp' : Summable plane' := hp.comp_injective hpinj
  have hfib := sampledUV_tsum_fibres project plane' hp'
  let err (i : regular) := torus A i.val - ∑' j : project ⁻¹' {i}, plane' j.val
  have hleg : (∑' x, leg x) ≤ (E.card : ℝ≥0∞) := by
    have hsum : (∑' x, leg x) = (marks.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := marks)]
      · simp [leg]
      · intro x hx
        simp [leg, hx]
    rw [hsum]
    exact_mod_cast (Finset.card_image_le : marks.card ≤ E.card)
  have hnonempty (j : TorusFirstTreesInput T S) : (support j).Nonempty := by
    cases j with
    | inl P =>
      obtain ⟨e, he⟩ := P.property.1
      exact ⟨_, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
    | inr e => exact ⟨_, Finset.mem_insert_self _ _⟩
  have htotal :=
    hmsosSampledUVSourceIncidence_rootedSeries_le support hnonempty activity edge hsymm leg
      E hη (ENNReal.ofReal δ) hroot
  have hmass : (∑' i : regular, mass i.val) ≤
      ENNReal.ofReal ((E.card : ℝ) / η + 2) * (ENNReal.ofReal δ * (E.card : ℝ≥0∞)) := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective mass).trans ?_
    change (∑' i : IT, mass i) ≤ _
    rw [ENNReal.tsum_sigma']
    simp only [mass, inc]
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact htotal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleg bot_le) bot_le)
  have hbound : (∑' i, ENNReal.ofReal ‖err i‖) ≤ ENNReal.ofReal (Cr * rate) := by
    refine (ENNReal.tsum_le_tsum (hlocal A hA)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_natCast E.card, ← ENNReal.ofReal_mul hδ,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity [Real.exp_pos])]
    congr 1
    dsimp only [Cr]
    ring
  obtain ⟨he, hsum⟩ := torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (err i))
    ENNReal.ofReal_ne_top hbound
  have hrate : 0 ≤ Cr * rate := by dsimp only [Cr, rate]; positivity
  rw [ENNReal.toReal_ofReal hrate] at hsum
  have hb : Summable (fun i : regular => ∑' j : project ⁻¹' {i}, plane' j.val) := by
    convert ht.sub he.of_norm using 1
    ext i
    exact (sub_sub_cancel _ _).symm
  have hdiff : (∑' i, err i) = (∑' i : regular, torus A i.val) -
      (∑' j : {j : embedded // j.val ∈ small}, plane A j.val.val) := by
    rw [show (∑' i, err i) = (∑' i : regular, torus A i.val) -
      ∑' i : regular, ∑' j : project ⁻¹' {i}, plane' j.val from ht.tsum_sub hb, hfib]
  rw [← hdiff]
  exact (norm_tsum_le_tsum_norm he).trans hsum

end TiltedIsing.Impl.Transfer

end
