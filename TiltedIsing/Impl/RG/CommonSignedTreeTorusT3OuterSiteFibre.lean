-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission

/-! # Native allocated UV occurrences at prescribed ordered quotient slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The receiving slots of a fixed Fourier assignment. The zero jets
are the site basis used for the Fourier inversion. -/
@[expose] noncomputable def physicalT3OuterSiteWord {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (h : PhysicalTorusOuterHistory J k G.modes)
    (x : Fin (physicalT3OuterEmittedDegree h) → Q[T]) :
    Σ d : ℕ, Fin d → JetLeg × Q[T] :=
  ⟨physicalT3OuterEmittedDegree h, fun i =>
    ((physicalT3AssignedSlotLabel G (h.2.2.2.2 i), JetMultiIndex.zero), x i)⟩

/-- Reindex an allocated UV history with its site assignment by the
exact ordered word it emits. The inverse forgets only the word tag,
and returns the original history, allocation and site assignment. -/
@[expose] noncomputable def physicalT3OuterSiteWordEquiv {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (inputs : Finset (TorusFirstTreesInput T J)) :
    let H := {h : PhysicalTorusOuterHistory J k G.modes // ∀ v, h.1 v ∈ inputs}
    let emit (a : Σ h : H, (Fin m → Fin k) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])) :=
      physicalT3OuterSiteWord G a.1.val a.2.2
    (Σ h : H, (Fin m → Fin k) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])) ≃
      Σ v : {v // v ∈ Set.range emit}, {a // emit a = v.val} := by
  intro H emit
  let e := Equiv.sigmaFiberEquiv (fun a => (⟨emit a, ⟨a, rfl⟩⟩ : Set.range emit))
  exact e.symm.trans (Equiv.sigmaCongrRight fun v =>
    Equiv.subtypeEquivRight (fun a => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩))

/-- The cutoff UV child coefficient at an absolute ordered quotient
word. The native history still owns the Wick and deletion factors,
and the source allocation is attached before the slot test. -/
@[expose] noncomputable def physicalT3OuterQuotientChild
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (v : Σ d : ℕ, Fin d → JetLeg × Q[T]) : ℂ :=
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let H := {h : PhysicalTorusOuterHistory J (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let P := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
  let emit (a : P) := physicalT3OuterSiteWord G a.1.val a.2.2
  ∑ a : {a : P // emit a = v},
    physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L a.val.1.val a.val.2.1 *
      ∏ i, physicalT3AssignedSlotSiteCoefficient G (a.val.1.val.2.2.2.2 i) (a.val.2.2 i)

/-- Distribution over the exact emitted words preserves each native
allocated amplitude. The test can be any function of the ordered site
word, so no exterior collection is needed for the reindexing. -/
theorem physicalT3OuterQuotientChild_weightedSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (test : (Σ d : ℕ, Fin d → JetLeg × Q[T]) → ℂ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let P := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
    let emit (a : P) := physicalT3OuterSiteWord G a.1.val a.2.2
    letI : Fintype (Set.range emit) := (Set.finite_range emit).fintype
    let amplitude (a : P) :=
      physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L a.1.val a.2.1 *
        ∏ i, physicalT3AssignedSlotSiteCoefficient G (a.1.val.2.2.2.2 i) (a.2.2 i)
    (∑ a : P, amplitude a * test (emit a)) =
      ∑ v : Set.range emit,
        physicalT3OuterQuotientChild F β ξ hT cut y G w inputs C L k v.val * test v.val := by
  intro J H P emit amplitude
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  letI : Fintype (Set.range emit) := (Set.finite_range emit).fintype
  letI (v : Set.range emit) : Fintype {a : P // emit a = v.val} := Subtype.fintype _
  let B := Σ v : Set.range emit, {a : P // emit a = v.val}
  let e : P ≃ B := physicalT3OuterSiteWordEquiv G (k := k + 1) (m := m) inputs
  let term (v : B) :=
    amplitude v.2.val * test v.1.val
  have hrow (a : P) : term (e a) = amplitude a * test (emit a) := rfl
  simp_rw [← hrow]
  rw [e.sum_comp term]
  change (∑ v : Σ v : Set.range emit, {a : P // emit a = v.val}, term v) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  simp only [physicalT3OuterQuotientChild, term, Finset.sum_mul, amplitude]
  exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

/-- The independent cutoff UV readout equals the exterior readout of
its ordered quotient child coefficients. The support is the image of
the original finite addresses, with each coefficient a full fibre sum. -/
theorem physicalT3OuterLogOrderAtInputs_eq_quotientChildSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (I : Finset (Fin (2 * G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let P := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
    let emit (a : P) := physicalT3OuterSiteWord G a.1.val a.2.2
    letI : Fintype (Set.range emit) := (Set.finite_range emit).fintype
    let coord (v : Σ d : ℕ, Fin d → JetLeg × Q[T]) := (monomialBasis G.modes).coord I
      (ExteriorAlgebra.ιMulti ℂ v.1 (physicalT3SiteGenerator G A ∘ v.2))
    physicalT3PreparedInteractionReadout
        (fun X => physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1)) w I =
      ∑ v : Set.range emit,
        physicalT3OuterQuotientChild F β ξ hT cut y G w inputs C L k v.val * coord v.val := by
  intro J H P emit coord
  rw [physicalT3OuterLogOrderAtInputs_eq_siteEmissionSum F β ξ hT cut y G A w inputs C L k I]
  rw [← physicalT3OuterQuotientChild_weightedSum F β ξ hT cut y G w inputs C L k coord]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, map_sum, physicalT3OuterSiteEmission,
    map_smul, smul_eq_mul, coord, physicalT3OuterSiteWord, Function.comp_def]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro x _
  rfl

end TiltedIsing.Impl.RG.Packet3

