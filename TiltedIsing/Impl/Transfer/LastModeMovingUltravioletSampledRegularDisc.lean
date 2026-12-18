-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRootedFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceRootedActivity
import Mathlib.Tactic

/-! # The regular sampled ultraviolet disc from canonically reserved activities -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Dimers Lozenge
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The signed regular fibre bound with the canonical interaction activity and
centred free-edge activity. Its conclusion supplies the pointwise hypothesis of
`hmsosSampledUVRegularDisc_le_of_fibreMass`.

The root is chosen among physical source marks on the fibre. The incidence factor
counts their possible occurrences. The common fast bounds give the winding rate,
and the free-edge charge uses the square of the two-slot constant
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularFibreMass_of_reservedCanonicalActivities
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hbare : (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights)
    {a₀ C₀ Cfast : ℝ} (hfast : LastModeMovingFastBounds fast a₀ C₀ Cfast)
    {Cf : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (hw : D.weights = cut.cutoff.weights)
    (hkernel : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement fast z x)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a s c₀ η : ℝ)
    (hρ : 0 ≤ ρ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (hN : 18 * F.shapeConstant < (T.scale : ℝ))
    (hs : 0 < s) (hsa : s ≤ a₀) (hexp : 2 * s ≤ Cf.rowExponent)
    (hc₀ : 0 < c₀) (hη : 0 < η)
    (K₀ pressure Rfree : ℝ) :
    let w := cut.cutoff.weights
    let Γ := rgPeriodLattice T.basis
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let Vₑ := (Eₚ.biUnion (fun e => {e.val.1, e.val.2})).image Prod.fst
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := HmsosSampledUVTorusTuple T E
    let regular := hmsosSampledUVRegularTorusSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
      hmsosMovingFirstStepSourceSummand Q D L packing sites z E A ∅ i
    let marks := E.image (fun e => quotientHex Γ (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let base := lastModeUV_regularInteractionActivity Q hT K₀ pressure a (ha.trans (min_le_left _ _))
    let activity := torusFirstTreesCombinedActivity (F := S) w y (fun _ => (ρ : ℂ))
      (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
      (ENNReal.ofReal (Rfree ^ 2))
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let mode := lastModeUVModeSupportEquiv T
    let kernel u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let edge x y := kernel (mode x) (mode y)
    let inc (r : ℕ) := ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2)
    let mass (i : IT) :=
      (inc i.1 * firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let κ := C₀ * (2 / η ^ 2) + 1
    let c := s / Real.sqrt (6 * F.shapeConstant)
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let B₀ := max 1 (max (3 * Cf.ordinaryMass) (3 * (Cfast + 1)) / c₀)
    (∀ x ∈ Vₑ, ∀ u ∈ Vₑ, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * F.shapeConstant)) →
    Function.Injective (fun f : Eₚ => rgPlanarEdgeOrbit T f.val.val) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
    (∀ (P : RGPlanarPattern) (hi : Set.InjOn (quotientHex Γ)
        (rgPlanarPatternSupportFinset P : Set HexVertex)),
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) →
      let p (b : Bool) : FirstTreeCanonicalInput := (P, b)
      let patch b := (firstTreeCanonicalInputData L packing (p b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L packing (p b) hi
      let det b := (rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let coef (u : Fin 3 → ℂ) b := firstTreeCanonicalInputCoefficient Q w u (p b)
      (∀ b, (coef y b ≠ 0 → det b ≠ 0) ∧
        (coef (fun _ => 1) b ≠ 0 → (selectedPatchMatrix (patch b) w).det ≠ 0)) ∧
      (∑ b : Bool, ENNReal.ofReal (Real.exp (ρ * rgPlanarPatternSize P) * lastMode_movingVacuumNodeBudget
        (patch b) (coef y b) (det b) c₀ B₀ (2 * s + η))) ≤
        lastMode_movingVacuumActiveActivity Q K₀ pressure P) →
    (∀ (e : FirstSourceEdge) (hi : Set.InjOn (quotientHex Γ)
        (rgPlanarPatternSupportFinset (firstSourceFreePattern e) : Set HexVertex))
        (u : ℂ), ‖u‖ ≤ ρ →
      let p : FirstTreeCanonicalInput := (firstSourceFreePattern e, false)
      let patch := (firstTreeCanonicalInputData L packing p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L packing p hi
      let det := (rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let coef := rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e))
      ENNReal.ofReal (‖Complex.exp u - 1‖ * lastMode_movingVacuumNodeBudget patch coef det c₀ B₀
        (2 * s + η)) ≤ ENNReal.ofReal (Rfree ^ 2) *
          ENNReal.ofReal ‖coef * (Complex.exp (ρ : ℂ) - 1)‖) →
    ∀ A, ‖A‖ ≤ ρ → ∀ i : regular,
      ENNReal.ofReal ‖torus A i.val - ∑' j : project ⁻¹' {i}, plane A j.val.val.val‖ ≤
        ENNReal.ofReal (κ * rate) * mass i.val := by
  intro w Γ Eₚ Vₑ S IT regular project torus plane marks leg base activity support mode kernel edge inc mass κ c rate B₀
    hdist hprojE hsumm hinter hfree
  refine hmsosSampledUVRegularFibreMass_of_canonicalChartCosts Q hT cut y hy₀ hy₁ hy₂ fast z hbare hfast
    D hw hkernel L packing sites E ρ a s c₀ η hρ ha hN hs hsa hexp hc₀ hη activity hdist hprojE hsumm ?_
  intro A hA q p hi hproj hsT hsP input chart hj patch ST K coef cost
  have hAnorm (e : RGTorusEdgeOrbit T) : ‖torusFirstStepProjectSources T E A e‖ ≤ ρ := by
    let B := A ∘ (Finset.equivMap torusFirstTreesPlanarSourceEquiv.symm.toEmbedding E).symm
    have h := torusFirstTrees_projectedSource_norm_le T Eₚ B ρ hρ
      (fun t => (norm_le_pi_norm A _).trans hA) hprojE e
    rw [hmsosSampledUVProjectedSource_eq_literal T E A] at h
    exact h
  revert hi hproj hsT hsP input chart hj patch ST K coef cost
  cases p with
  | inl P =>
    intro hi hproj hsT hsP input chart hj patch ST K coef cost
    cases q with
    | inr e => cases hproj
    | inl Qp =>
      have hq : torusFirstTrees_projectPlanarPattern T P hi = Qp := Sum.inl.inj hproj
      have hP := hsP P rfl
      have hC := hinter P hi hP.1
      have hsize := torusFirstStep_projectPlanarPattern_size T P hi
      rw [hq] at hsize
      have hbase : base Qp = lastMode_movingVacuumActiveActivity Q K₀ pressure P := by
        have hp := lastModeUV_regularInteractionActivity_eq_of_projectedLift Q hT K₀ pressure a
          (ha.trans (min_le_left _ _)) P hi hP.2 (hq.symm ▸ hsT Qp rfl)
        rwa [hq] at hp
      refine ⟨hC.1, ?_⟩
      have hcard : Qp.val.card = rgPlanarPatternSize P := hsize
      have hnode : (∑ b : Bool, ENNReal.ofReal (Real.exp (ρ * Qp.val.card) *
        lastMode_movingVacuumNodeBudget (patch b) (coef b) (K b).det c₀ B₀ (2 * s + η))) ≤ base Qp := by
        rw [hbase, hcard]
        exact hC.2
      have hsat : 1 ≤ ‖rgTorusPatternSourceMultiplier Qp (fun _ => (ρ : ℂ))‖ := by
        rw [rgTorusPatternSourceMultiplier, norm_prod]
        simp only [Complex.norm_exp, Complex.ofReal_re]
        rw [← Real.exp_sum]
        exact Real.one_le_exp (Finset.sum_nonneg fun _ _ => hρ)
      refine hnode.trans (le_mul_of_one_le_left bot_le ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hsat
  | inr e =>
    intro hi hproj hsT hsP input chart hj patch ST K coef cost
    cases q with
    | inl P => cases hproj
    | inr f =>
      let e' := torusFirstTreesPlanarSourceEquiv e
      have hq : rgPlanarEdgeOrbit T e.val = f.val := Sum.inr.inj hproj
      have hsrc : torusFirstStepSourceEdge e' = e.val :=
        congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
      have horbit : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e') = f.val := by rw [hsrc, hq]
      let u := torusFirstStepProjectSources T E A f.val
      have hs' : (rgPlanarPatternSize (firstSourceFreePattern e') : ℝ) <
          (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
        rw [firstSourceFreePattern_size, Nat.cast_one, ← div_eq_inv_mul]
        apply (lt_div_iff₀ (by positivity [F.shapeConstant_pos])).2
        simpa using hN
      have hd := lastMode_movingVacuum_canonicalPatch_det_norm F hT L packing
        (firstSourceFreePattern e', false) (hj ()) hs' w y hy₀ hy₁ hy₂
      have hunit : selectedPatchMatrix (patch ()) w = 1 :=
        firstTreeCanonicalInputData_thin_matrix L packing (firstSourceFreePattern e') w
      have hdetP : (selectedPatchMatrix (patch ()) w).det = 1 := by rw [hunit, Matrix.det_one]
      have hdetT : (K ()).det ≠ 0 := by
        change ‖(K ()).det‖ = ‖(selectedPatchMatrix (patch ()) w).det‖ at hd
        apply norm_pos_iff.mp
        rw [hd, hdetP, norm_one]
        exact one_pos
      refine ⟨fun b => by cases b; exact ⟨fun _ => hdetT, fun _ => by rw [hdetP]; exact one_ne_zero⟩, ?_⟩
      let _ : Unique (HmsosSampledUVLabel (.inr e)) := inferInstanceAs (Unique Unit)
      rw [Fintype.sum_unique]
      have hf := hfree e' (hj ()) u (hAnorm _)
      change ENNReal.ofReal (‖Complex.exp u - 1‖ *
        lastMode_movingVacuumNodeBudget (patch ()) (coef ()) (K ()).det c₀ B₀ (2 * s + η)) ≤
        ENNReal.ofReal (Rfree ^ 2) *
          ENNReal.ofReal ‖rgBerezinEdgeCoefficient T w y f.val * (Complex.exp (ρ : ℂ) - 1)‖
      rw [← horbit]
      exact hf

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed regular fibres using their reserved rooted mass. The incidence
reserve gives the factor `E.card / η + 2`, and summing over physical source marks
gives the factor `E.card` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularDisc_le_of_reservedCanonicalActivities
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hbare : (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights)
    {a₀ C₀ Cfast : ℝ} (hfast : LastModeMovingFastBounds fast a₀ C₀ Cfast)
    {Cf : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (hw : D.weights = cut.cutoff.weights)
    (hkernel : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement fast z x)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a s c₀ η : ℝ)
    (hρ : 0 ≤ ρ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (hN : 18 * F.shapeConstant < (T.scale : ℝ))
    (hs : 0 < s) (hsa : s ≤ a₀) (hexp : 2 * s ≤ Cf.rowExponent)
    (hc₀ : 0 < c₀) (hη : 0 < η)
    (K₀ pressure Rfree : ℝ) :
    let w := cut.cutoff.weights
    let Γ := rgPeriodLattice T.basis
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let Vₑ := (Eₚ.biUnion (fun e => {e.val.1, e.val.2})).image Prod.fst
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := HmsosSampledUVTorusTuple T E
    let regular := hmsosSampledUVRegularTorusSet T E a
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
      hmsosMovingFirstStepSourceSummand Q D L packing sites z E A ∅ i
    let base := lastModeUV_regularInteractionActivity Q hT K₀ pressure a (ha.trans (min_le_left _ _))
    let activity := torusFirstTreesCombinedActivity (F := S) w y (fun _ => (ρ : ℂ))
      (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
      (ENNReal.ofReal (Rfree ^ 2))
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let mode := lastModeUVModeSupportEquiv T
    let kernel u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let edge x y := kernel (mode x) (mode y)
    let κ := C₀ * (2 / η ^ 2) + 1
    let c := s / Real.sqrt (6 * F.shapeConstant)
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let B₀ := max 1 (max (3 * Cf.ordinaryMass) (3 * (Cfast + 1)) / c₀)
    (∀ x ∈ Vₑ, ∀ u ∈ Vₑ, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * F.shapeConstant)) →
    Function.Injective (fun f : Eₚ => rgPlanarEdgeOrbit T f.val.val) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
    (∀ (P : RGPlanarPattern) (hi : Set.InjOn (quotientHex Γ)
        (rgPlanarPatternSupportFinset P : Set HexVertex)),
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) →
      let p (b : Bool) : FirstTreeCanonicalInput := (P, b)
      let patch b := (firstTreeCanonicalInputData L packing (p b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L packing (p b) hi
      let det b := (rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let coef (u : Fin 3 → ℂ) b := firstTreeCanonicalInputCoefficient Q w u (p b)
      (∀ b, (coef y b ≠ 0 → det b ≠ 0) ∧
        (coef (fun _ => 1) b ≠ 0 → (selectedPatchMatrix (patch b) w).det ≠ 0)) ∧
      (∑ b : Bool, ENNReal.ofReal (Real.exp (ρ * rgPlanarPatternSize P) * lastMode_movingVacuumNodeBudget
        (patch b) (coef y b) (det b) c₀ B₀ (2 * s + η))) ≤
        lastMode_movingVacuumActiveActivity Q K₀ pressure P) →
    (∀ (e : FirstSourceEdge) (hi : Set.InjOn (quotientHex Γ)
        (rgPlanarPatternSupportFinset (firstSourceFreePattern e) : Set HexVertex))
        (u : ℂ), ‖u‖ ≤ ρ →
      let p : FirstTreeCanonicalInput := (firstSourceFreePattern e, false)
      let patch := (firstTreeCanonicalInputData L packing p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L packing p hi
      let det := (rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let coef := rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e))
      ENNReal.ofReal (‖Complex.exp u - 1‖ * lastMode_movingVacuumNodeBudget patch coef det c₀ B₀
        (2 * s + η)) ≤ ENNReal.ofReal (Rfree ^ 2) *
          ENNReal.ofReal ‖coef * (Complex.exp (ρ : ℂ) - 1)‖) →
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) edge x ≤ 1) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i : regular => torus A i.val)) →
    ∀ A, ‖A‖ ≤ ρ →
      Summable (fun i : regular => ‖torus A i.val‖) ∧
      Summable (fun i => ‖plane A i‖) ∧
      ‖(∑' i : regular, torus A i.val) -
        ∑' i : {j : hmsosSampledUVEmbeddedPlanarSet T E // j.val ∈ hmsosSampledUVSmallPlanarSet T E a},
          plane A i.val.val‖ ≤ κ * (((E.card : ℝ) / η + 2) * E.card) * rate := by
  intro w Γ Eₚ Vₑ S IT regular torus plane base activity support mode kernel edge κ c rate B₀
    hdist hprojE hsumm hinter hfree hroot htorusSum
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity [hfast.column_pos]
  have hroot' : ∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) edge x ≤ ENNReal.ofReal 1 := by
    simpa only [ENNReal.ofReal_one] using hroot
  have h := hmsosSampledUVRegularDisc_le_of_fibreMass Q hT w y fast z D L packing sites
    E ρ a c κ 1 η hη hκ zero_le_one activity edge
    (fun x y => congrArg (2 * ·) ((lastMode_movingVacuumSupportEdge_bounds D _).1 (mode x) (mode y)))
    hroot' (fun A hA => ⟨htorusSum A hA, (hsumm A hA).of_norm⟩)
    (hmsosSampledUVRegularFibreMass_of_reservedCanonicalActivities Q hT cut y hy₀ hy₁ hy₂ fast z hbare hfast
      D hw hkernel L packing sites E ρ a s c₀ η hρ ha hN hs hsa hexp hc₀ hη K₀ pressure Rfree
      hdist hprojE hsumm hinter hfree)
  simpa only [one_mul] using h

end TiltedIsing.Impl.Transfer

end
