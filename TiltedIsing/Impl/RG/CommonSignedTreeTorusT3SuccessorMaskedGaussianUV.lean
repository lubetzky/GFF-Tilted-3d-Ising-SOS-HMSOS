-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import Mathlib.Tactic

/-! # The pointwise UV seed of the independently masked Gaussian preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem exteriorSingle {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (degrees : Finset ℕ) (v : QuotientWord T) (hv : v.1 ∈ degrees) (c : ℂ) :
    quotientExteriorEvaluation G A degrees
        (fun u => if v = u ∧ u.1 ≠ 0 then (u.1.factorial : ℂ) * c else 0) =
      if v.1 = 0 then 0 else
        c • ExteriorAlgebra.ιMulti ℂ v.1 (physicalT3SiteGenerator G A ∘ v.2) := by
  obtain ⟨d, u⟩ := v
  change d ∈ degrees at hv
  unfold quotientExteriorEvaluation
  rw [Finset.sum_eq_single_of_mem d hv]
  · by_cases h : d = 0
    · subst d
      simp
    · rw [ite_eq_right h, Finset.sum_eq_single u]
      · simp only [eq_self, true_and, ite_eq_left h]
        have hd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      · intro v _ hv
        have hne : (⟨d, u⟩ : QuotientWord T) ≠ ⟨d, v⟩ :=
          fun h => hv (Sigma.mk.inj_iff.mp h).2.eq.symm
        simp [hne]
      · simp
  · intro n _ hn
    have hne (v : Fin n → JetLeg × Q[T]) : (⟨d, u⟩ : QuotientWord T) ≠ ⟨n, v⟩ :=
      fun h => hn (congrArg Sigma.fst h).symm
    simp [hne]

private theorem exterior_sum_fibres {T : RGTorusShape} {B : Type*} [Fintype B]
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (degrees : Finset ℕ) (emit : B → QuotientWord T) (c : B → ℂ)
    (hc : ∀ b, (emit b).1 ∈ degrees) :
    quotientExteriorEvaluation G A degrees
        (fun v => if v.1 = 0 then 0 else ∑ b : {b // emit b = v}, (v.1.factorial : ℂ) * c b.val) =
      ∑ b, if (emit b).1 = 0 then 0 else
        c b • ExteriorAlgebra.ιMulti ℂ (emit b).1 (physicalT3SiteGenerator G A ∘ (emit b).2) := by
  have he (v : QuotientWord T) :
      (if v.1 = 0 then 0 else ∑ b : {b // emit b = v}, (v.1.factorial : ℂ) * c b.val) =
        ∑ b, if emit b = v ∧ v.1 ≠ 0 then (v.1.factorial : ℂ) * c b else 0 := by
    by_cases hv : v.1 = 0
    · simp [hv]
    · rw [ite_eq_right hv, ← Finset.sum_filter]
      exact (Finset.sum_subtype (p := fun b : B => emit b = v)
        (Finset.univ.filter fun b : B => emit b = v ∧ v.1 ≠ 0)
        (fun b => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left hv])
        (fun b => (v.1.factorial : ℂ) * c b)).symm
  simp_rw [he]
  rw [show (∑ b, if (emit b).1 = 0 then 0 else
      c b • ExteriorAlgebra.ιMulti ℂ (emit b).1 (physicalT3SiteGenerator G A ∘ (emit b).2)) =
      ∑ b, quotientExteriorEvaluation G A degrees
        (fun u => if emit b = u ∧ u.1 ≠ 0 then (u.1.factorial : ℂ) * c b else 0)
    from Finset.sum_congr rfl fun b _ => (exteriorSingle G A degrees (emit b) (hc b) (c b)).symm]
  simp only [quotientExteriorEvaluation, Finset.mul_sum, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private theorem center_wedge {d n : ℕ} (v : Fin n → GeneratorSpace d) (c : ℂ) :
    c • ExteriorAlgebra.ιMulti ℂ n v -
      grassmannScalarPart d (c • ExteriorAlgebra.ιMulti ℂ n v) • 1 =
        if n = 0 then 0 else c • ExteriorAlgebra.ιMulti ℂ n v := by
  by_cases hn : n = 0
  · subst n
    rw [ExteriorAlgebra.ιMulti_zero_apply, map_smul]
    simp [grassmannScalarPart_eq_augmentation]
  · rw [ite_eq_right hn, map_smul, vacuumPlanarSpatial_scalarPart_wedge_eq_zero (Nat.pos_of_ne_zero hn),
      smul_zero, zero_smul, sub_zero]

private theorem center_sum {d : ℕ} {I : Type*} [Fintype I] (f : I → Algebra d) :
    (∑ i, f i) - grassmannScalarPart d (∑ i, f i) • 1 =
      ∑ i, (f i - grassmannScalarPart d (f i) • 1) := by
  rw [map_sum, Finset.sum_smul, Finset.sum_sub_distrib]

section

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
variable (inputs : Finset (TorusFirstTreesInput T J[T,E]))
variable (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
  (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
variable (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
  GeneratorSpace G.modes)
variable (k : ℕ)

private noncomputable def emittedUVWord (b : UVQuotientPointwiseAddress G inputs k) :
    QuotientWord T := physicalT3OuterSiteWord G b.1.val b.2

private noncomputable def uvSiteAmplitude (b : UVQuotientPointwiseAddress G inputs k) : ℂ :=
  physicalT3OuterEmissionAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) C L b.1.val *
    ∏ i, physicalT3AssignedSlotSiteCoefficient G (b.1.val.2.2.2.2 i) (b.2 i)

private theorem uvSeedAtOrder_eq_siteFibre (v : QuotientWord T) :
    uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k X v =
      if v.1 = 0 then 0 else
        ∑ b : {b : UVQuotientPointwiseAddress G inputs k // emittedUVWord G inputs k b = v},
          (v.1.factorial : ℂ) * uvSiteAmplitude D β ξ hT cut y G X inputs C L k b.val := by
  simp only [uvQuotientPointwiseAtOrder, emittedUVWord, uvSiteAmplitude]
  split
  · rfl
  · apply Finset.sum_congr rfl
    intro b _
    ring

private noncomputable def uvCenteredSiteWord (b : UVQuotientPointwiseAddress G inputs k) :
    Algebra G.modes :=
  let v := emittedUVWord G inputs k b
  if v.1 = 0 then 0 else uvSiteAmplitude D β ξ hT cut y G X inputs C L k b •
    ExteriorAlgebra.ιMulti ℂ v.1 (physicalT3SiteGenerator G A ∘ v.2)

private theorem evalUVSeed (degrees : Finset ℕ)
    (hdeg : ∀ b : UVQuotientPointwiseAddress G inputs k,
      (emittedUVWord G inputs k b).1 ∈ degrees) :
    quotientExteriorEvaluation G A degrees
        (uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k X) =
      ∑ b : UVQuotientPointwiseAddress G inputs k,
        uvCenteredSiteWord D β ξ hT cut y G A X inputs C L k b := by
  refine (congrArg (quotientExteriorEvaluation G A degrees)
    (funext (uvSeedAtOrder_eq_siteFibre D β ξ hT cut y G X inputs C L k))).trans ?_
  exact exterior_sum_fibres G A degrees _ _ hdeg

private theorem centeredUVLog_eq_siteWords :
    let U := physicalT3OuterLogOrderAtInputs D β ξ hT cut y X inputs C L (k+1)
    U - grassmannScalarPart G.modes U • 1 =
      ∑ b : UVQuotientPointwiseAddress G inputs k,
        uvCenteredSiteWord D β ξ hT cut y G A X inputs C L k b := by
  intro U
  let H := {h : PhysicalTorusOuterHistory J[T,E] (k+1) G.modes // ∀ i, h.1 i ∈ inputs}
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let a (h : H) := physicalT3OuterEmissionAmplitude D β ξ hT cut y
    (torusFirstStepProjectSources T E X) C L h.val
  have hU : U = ∑ h : H, physicalT3OuterSiteEmission G A h.val (a h) :=
    physicalT3OuterLogOrderAtInputs_eq_sitePolynomial D β ξ hT cut y G A X inputs C L k
  let term (b : UVQuotientPointwiseAddress G inputs k) :=
    uvCenteredSiteWord D β ξ hT cut y G A X inputs C L k b
  let center (v : Algebra G.modes) := v - grassmannScalarPart G.modes v • 1
  let W (h : H) (x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T]) : Algebra G.modes :=
    uvSiteAmplitude D β ξ hT cut y G X inputs C L k ⟨h, x⟩ •
      ExteriorAlgebra.ιMulti ℂ _ (physicalT3SiteGenerator G A ∘ (emittedUVWord G inputs k ⟨h, x⟩).2)
  have hWord (h : H) (x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T]) :
      center (W h x) = term ⟨h, x⟩ := center_wedge _ _
  have hLog (h : H) : center (physicalT3OuterSiteEmission G A h.val (a h)) =
      ∑ x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T], term ⟨h, x⟩ := by
    change center (∑ x, W h x) = _
    exact (center_sum (W h)).trans (Finset.sum_congr rfl (fun x _ => hWord h x))
  have hSum : (∑ b : UVQuotientPointwiseAddress G inputs k, term b) =
      ∑ h : H, ∑ x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T], term ⟨h, x⟩ :=
    Fintype.sum_sigma _
  change center U = ∑ b : UVQuotientPointwiseAddress G inputs k, term b
  calc
    _ = center (∑ h : H, physicalT3OuterSiteEmission G A h.val (a h)) :=
      congrArg center hU
    _ = ∑ h : H, center (physicalT3OuterSiteEmission G A h.val (a h)) := center_sum _
    _ = ∑ h : H, ∑ x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T], term ⟨h, x⟩ :=
      Finset.sum_congr rfl (fun h _ => hLog h)
    _ = _ := hSum.symm

end

/-- The independent UV log at any positive formal order has the same
centered exterior polynomial as the pointwise UV seed. The degree set
contains the emitted degrees of the retained primitive histories. -/
theorem uvQuotientPointwiseAtOrder_exterior_of_complete_degrees
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace G.modes)
    (k : ℕ) (degrees : Finset ℕ)
    (hdeg : ∀ b : UVQuotientPointwiseAddress G inputs k,
      physicalT3OuterEmittedDegree b.1.val ∈ degrees) :
    let U := physicalT3OuterLogOrderAtInputs D β ξ hT cut y X inputs C L (k+1)
    quotientExteriorEvaluation G A degrees
        (uvQuotientPointwiseAtOrder D β ξ hT cut y G inputs C L k X) =
      U - grassmannScalarPart G.modes U • 1 := by
  intro U
  exact (evalUVSeed D β ξ hT cut y G A X inputs C L k degrees hdeg).trans
    (centeredUVLog_eq_siteWords D β ξ hT cut y G A X inputs C L k).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

