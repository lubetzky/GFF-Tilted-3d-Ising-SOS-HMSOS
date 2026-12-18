-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLiftReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarCoefficient
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreGeometry
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceIncidence
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import Mathlib.Tactic

/-! # A physical source pin for a regular positive-degree fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- A regular quotient input containing an actual source orbit has a
small injective lift containing that particular planar edge. Translating
the reference lift by one period keeps the size and the buffered
projection chart (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularInput_exists_lift_at_source
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (E : Finset CoefficientRgEdge)
    (a : ℝ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (q : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hsmall : ∀ P, q = Sum.inl P → (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ))
    (f : E) (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈
      torusFirstTreesInputSourceEdges q) :
    ∃ (p : TorusFirstTreesPlanarInput)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)),
      p.project T hi = Sum.map id Subtype.val q ∧
      torusFirstStepSourceEdge f.val ∈ p.edges ∧
      ∀ P, p = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord) := by
  obtain ⟨p, hi, hproj, hlocal⟩ := lastModeUV_regularInput_exists_lift F hT E a ha q hsmall
  rw [← lastModeUV_projectInput_sourceEdges p q hi hproj] at hf
  obtain ⟨d, hd, -⟩ := hmsosSampledUVSourceEdge_existsUnique_period T p hi f.val hf
  refine ⟨hmsosSampledUVTranslateInput d.val p, sampledUVTranslateInput_injective T d p hi,
    (sampledUVTranslateInput_project T d p hi).trans hproj, hd, ?_⟩
  intro P hP
  cases hp : p with
  | inr e =>
    rw [hp] at hP
    cases hP
  | inl P₀ =>
    have he : firstBulkTranslatePattern d.val P₀ = P := by
      rw [hp] at hP
      exact Sum.inl.inj hP
    have hs : (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
      rw [← he, torusFirstStep_translatePattern_size]
      exact (hlocal P₀ hp).1
    refine ⟨hs, ?_⟩
    apply torusFirstStep_injOn_of_jetShellSite_lt F hT
    intro x hx y hy
    have hdiam := torusFirstStep_planarPattern_liftChart_diameter P x y hx hy
    have hone : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
      rw [← rgPlanarPatternEdges_card P]
      obtain ⟨e, he⟩ := P.nonempty
      exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
    have hshape := F.shapeConstant_pos
    rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 18 * F.shapeConstant)] at hs
    rw [lt_div_iff₀ (by positivity : 0 < 6 * F.shapeConstant)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) hshape.le, mul_le_mul_of_nonneg_right hdiam
      (show 0 ≤ 6 * F.shapeConstant by positivity)]

/-- If a torus input tuple contains none of the projected physical
source edges, its centred multiplier is zero for every amplitude.
The vanishing is at the level of the multiplier so it holds for every
output degree, including when the twisted partition function vanishes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTupleSource_eq_zeroInput_of_noOrbit
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : HmsosSampledUVTorusTuple T E)
    (h : ∀ v (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∉
      torusFirstTreesInputSourceEdges (i.2 v)) :
    hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) =
      hmsosSampledUVTupleSource i.2 0 := by
  unfold hmsosSampledUVTupleSource
  apply Finset.prod_congr rfl
  intro v _
  apply lastModeUV_torusSourceFactor_congr
  intro e he
  change torusFirstStepProjectSources T E A e = 0
  unfold torusFirstStepProjectSources
  apply Finset.sum_eq_zero
  intro f _
  have hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ≠ e :=
    fun hf => h v f (hf ▸ he)
  exact ite_eq_right hf

/-- When all projected source edges are absent from a quotient tuple,
the planar source increment vanishes on every lift with that
projection, even before the output periods are summed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSourceIncrement_zero_of_noOrbit
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : HmsosSampledUVTorusTuple T E)
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.2 v))
    (h : ∀ v (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∉
      torusFirstTreesInputSourceEdges (i.2 v)) :
    hmsosSampledUVPlanarSourceIncrement E A p = 0 := by
  dsimp only [hmsosSampledUVPlanarSourceIncrement]
  apply sub_eq_zero.mpr
  apply Finset.prod_congr rfl
  intro v _
  apply lastModeUV_planarSourceFactor_congr
  intro e he
  have horbit : rgPlanarEdgeOrbit T e ∈ torusFirstTreesInputSourceEdges (i.2 v) := by
    rw [← lastModeUV_projectInput_sourceEdges (p v) (i.2 v) (hi v) (hproj v)]
    exact Finset.mem_image_of_mem _ he
  unfold torusFirstTreesPlanarSource
  apply Finset.sum_congr rfl
  intro f _
  have hne : f.val.val ≠ e := by
    intro hf
    let g := torusFirstTreesPlanarSourceEquiv f.val
    have hg : g ∈ E := by
      obtain ⟨k, hk, hfk⟩ := Finset.mem_map.mp f.property
      change torusFirstTreesPlanarSourceEquiv.symm k = f.val at hfk
      change torusFirstTreesPlanarSourceEquiv f.val ∈ E
      rwa [← hfk, Equiv.apply_symm_apply]
    have hphys : torusFirstStepSourceEdge g = f.val.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply f.val)
    exact h v ⟨g, hg⟩ ((hphys.trans hf).symm ▸ horbit)
  rw [ite_eq_right hne, ite_eq_right hne]

set_option backward.isDefEq.respectTransparency false in
/-- The physical planar coefficient vanishes at every exterior support
on an ultraviolet fibre with no projected source occurrence. This
includes the free branch and needs no bound on the outgoing rows
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularPlanarSummand_eq_zero_of_noOrbit
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (a : ℝ)
    (i : hmsosSampledUVRegularTorusSet T E a)
    (h : ∀ v (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∉
      torusFirstTreesInputSourceEdges (i.val.2 v))
    (j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}) (S : Finset FieldOccurrence) :
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A S j.val.val.val = 0 := by
  by_cases hS : FirstTreePhysicalSupport S
  · let input := j.val.val.val
    let V := Fin (input.1 + 1)
    let Γ := rgPeriodLattice T.basis
    let hi (v : V) := hmsosSampledUVEmbeddedPlanar_input_injOn j.val.val.property v
    let q (v : V) := hmsosSampledUVProjectInput T E (input.2 v) (hi v)
    let J : HmsosSampledUVTorusTuple T E := ⟨input.1, q⟩
    have hJ : J = i.val := congrArg Subtype.val (Set.mem_singleton_iff.mp j.property)
    let P (u : FirstSourceFiniteInput E) : TorusFirstTreesPlanarInput :=
      u.elim (fun b => .inl b.1) (fun f => .inr (torusFirstTreesPlanarSourceEquiv.symm f.val))
    let tag (u : FirstSourceFiniteInput E) := u.elim Prod.snd (fun _ => false)
    have hsupport (u : FirstSourceFiniteInput E) : (P u).support = hmsosSampledUVPlanarInputSupport u := by
      cases u <;> rfl
    let p (v : V) := P (input.2 v)
    let ip (v : V) : Set.InjOn (quotientHex Γ) ((p v).support : Set HexVertex) := by
      dsimp only [p]
      rw [hsupport]
      exact hi v
    have hproject (u : FirstSourceFiniteInput E)
        (h₁ : Set.InjOn (quotientHex Γ) (hmsosSampledUVPlanarInputSupport u : Set HexVertex))
        (h₂ : Set.InjOn (quotientHex Γ) ((P u).support : Set HexVertex)) :
        (P u).project T h₂ = Sum.map id Subtype.val (hmsosSampledUVProjectInput T E u h₁) := by
      cases u <;> rfl
    have hinput (u : FirstSourceFiniteInput E) :
        firstSourceFiniteInputMap E u = (P u).combined (tag u) := by
      cases u with
      | inl b => rfl
      | inr f =>
        change Sum.inr f.val = Sum.inr (torusFirstTreesPlanarSourceEquiv
          (torusFirstTreesPlanarSourceEquiv.symm f.val))
        rw [Equiv.apply_symm_apply]
    have hJmiss : ∀ v (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∉
        torusFirstTreesInputSourceEdges (J.2 v) := hJ.symm ▸ h
    rw [hmsosMovingFirstStepSourceSummand_eq_liftIncrement_mul Q D z L M sites E A S hS
      input p (tag ∘ input.2) (fun v => hinput (input.2 v)),
      hmsosSampledUVPlanarSourceIncrement_zero_of_noOrbit E A J p ip
        (fun v => hproject (input.2 v) (hi v) (ip v)) hJmiss, zero_mul]
  · simp [hmsosMovingFirstStepSourceSummand, hS]

end TiltedIsing.Impl.Transfer

end
