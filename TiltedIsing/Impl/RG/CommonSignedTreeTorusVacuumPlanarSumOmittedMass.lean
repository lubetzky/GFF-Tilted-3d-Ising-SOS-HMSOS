-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import Mathlib.Tactic

/-! # Joint absolute mass of the original and omitted planar rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

private theorem vacuumPlanarOmitted_forget_injective
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    (e : Fin 2 → CoefficientRgEdge) :
    Function.Injective
      (fun i : (Σ k, VacuumOmittedPlanarCutoffHistory D T e k) =>
        (⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1⟩ : Σ k, VacuumFullPlanarCutoffHistory T e k)) := by
  rintro ⟨k,a,u,h,v⟩ ⟨k',a',u',h',v'⟩ eq
  obtain rfl : k = k' := congrArg Sigma.fst eq
  have eq₁ := eq_of_heq (Sigma.mk.inj eq).2
  obtain rfl : a = a' := congrArg Sigma.fst eq₁
  apply congrArg (fun z => (⟨k,a,z⟩ : Σ k, VacuumOmittedPlanarCutoffHistory D T e k))
  have eq₂ := eq_of_heq (Sigma.mk.inj eq₁).2
  obtain rfl : u = u' := congrArg Sigma.fst eq₂
  have eq₃ := eq_of_heq (Sigma.mk.inj eq₂).2
  change h = h' at eq₃
  subst h'
  have hn : ¬ VacuumPlanarTupleRegular D u := by
    intro hr
    obtain ⟨P, hP, hsize⟩ := v.property.1
    exact (not_lt_of_ge hsize) (hr v.val P hP)
  have hv : v = v' :=
    Subtype.ext ((vacuumPlanarTuple_existsUnique_firstLarge D u hn).unique v.property v'.property)
  rw [hv]

/-- At both absorbed cutoffs the original planar history family and its
first-large-endpoint subfamily have joint absolute mass, given the
rooted estimates for the actual split patch activities. No summability
hypothesis on an expanded history or on a grouped output row occurs. -/
theorem physicalVacuumBarePlanarCutoff_jointMass_of_splitActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (e : Fin 2 → CoefficientRgEdge)
    (hroot : ∀ j, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P) *
        (1 + (P.edges.card : ℝ≥0∞)))
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j))
      (blackVertex (e 0).1) ≠ ⊤) :
    let I := Σ r, VacuumFullPlanarCutoffHistory T e r
    let J := Σ r, VacuumOmittedPlanarCutoffHistory D T e r
    let row (j : Fin 2) (i : I) :=
      physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e i.2.1 i.2.2.1 i.2.2.2 j
    let omitted (j : Fin 2) (i : J) :=
      physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e i.2.1 i.2.2.1 i.2.2.2.1 j
    (∃ bound : I → ℝ, Summable bound ∧ ∀ j i, ‖row j i‖ ≤ bound i) ∧
      Summable (fun v : Fin 2 × J => ‖omitted v.1 v.2‖) := by
  classical
  intro I J row omitted
  let f j := physicalVacuumNativeLatticeRow S.family S.member O j
  let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
  have hsum (j : Fin 2) : Summable (fun i => ‖row j i‖) := by
    have hline (v w : HexVertex) : vacuumPlanarAbsorbedLine (f j) v w =
        vacuumPlanarAbsorbedLine (f j) w v := by
      unfold vacuumPlanarAbsorbedLine
      dsimp only
      rw [add_comm]
    have hbound := vacuumFullPlanarCutoff_mass_le_of_tupleBound T e
      (fun i => ((a ^ 2 : ℝ) : ℂ) * row j i) A (vacuumPlanarAbsorbedLine (f j)) hline
      (physicalVacuumBarePlanarCutoff_tupleBound_of_localMass Q S O j K hK u W B hGram L M
        m a hm ha ha₁ hdet (hlocal j) (hmass j) e)
    have hscaled := ENNReal.summable_toReal (ne_top_of_le_ne_top (hroot j) hbound)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a),
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg a) (norm_nonneg _))] at hscaled
    exact (summable_mul_left_iff (pow_ne_zero 2 ha.ne')).mp hscaled
  let forget (i : J) : I := ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1⟩
  have hom (j : Fin 2) : Summable (fun i : J => ‖omitted j i‖) := by
    change Summable (fun i : J => ‖row j (forget i)‖)
    exact (hsum j).comp_injective (vacuumPlanarOmitted_forget_injective D T e)
  refine ⟨⟨fun i => ‖row 0 i‖ + ‖row 1 i‖, (hsum 0).add (hsum 1), fun j i => ?_⟩, ?_⟩
  · fin_cases j
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  · exact (summable_prod_of_nonneg (fun v : Fin 2 × J => norm_nonneg (omitted v.1 v.2))).mpr
      ⟨hom, Summable.of_finite⟩

/-- The per-cutoff and per-order summability used by the signed torus
order identity is a restriction of the joint omitted family. -/
theorem vacuumPlanar_omittedSummable_of_jointMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    (e : Fin 2 → CoefficientRgEdge)
    (row : ∀ (j : Fin 2) (k : ℕ), VacuumOmittedPlanarCutoffHistory D T e k → ℂ)
    (h : Summable (fun v : Fin 2 × (Σ r, VacuumOmittedPlanarCutoffHistory D T e r) =>
      ‖row v.1 v.2.1 v.2.2‖))
    (j : Fin 2) (k : ℕ) :
    Summable (fun v => ‖row j k v‖) := by
  let g (v : VacuumOmittedPlanarCutoffHistory D T e k) :
      Fin 2 × (Σ r, VacuumOmittedPlanarCutoffHistory D T e r) := (j, ⟨k,v⟩)
  have hg : Function.Injective g := by
    intro v v' he
    have hh : (⟨k,v⟩ : Σ r, VacuumOmittedPlanarCutoffHistory D T e r) = ⟨k,v'⟩ :=
      congrArg Prod.snd he
    exact eq_of_heq (Sigma.mk.inj hh).2
  exact h.comp_injective hg

end TiltedIsing.Impl.RG.Packet3

