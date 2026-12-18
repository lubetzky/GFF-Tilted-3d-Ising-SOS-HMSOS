-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorMovingCylinder
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # Rooted-height convergence from the finite orientation comparisons -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge MeasureTheory Filter Topology Transfer
open scoped ENNReal Classical

/-- A rooted-height test uses a finite orientation window. Its mass is
the sum over the orientation patterns that realize the height test
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgHeight_convergesLocally_of_orientationCylinders
    (P : ℕ+ → Measure PlaneHoneycombMatching) (ν : Measure PlaneHoneycombMatching)
    [∀ k, IsFiniteMeasure (P k)] [IsFiniteMeasure ν]
    (h : ∀ (V : Finset HexVertex) (σ : V → Fin 3),
      Tendsto (fun k => (P k).real {M | ∀ v : V, M.val v.val = σ v}) atTop
        (𝓝 (ν.real {M | ∀ v : V, M.val v.val = σ v}))) :
    ConvergesLocally (fun k => (P k).map matchingHeight) (ν.map matchingHeight) := by
  intro W η
  obtain ⟨V, hV⟩ := hmsosPalmPatchObservation_finiteDependence W
  let H : Set (HexCoord → ℤ) := {g | ∀ x ∈ W, g x = η x}
  let E : Set PlaneHoneycombMatching := matchingHeight ⁻¹' H
  let pattern (M : PlaneHoneycombMatching) : V → Fin 3 := fun v => M.val v.val
  let Good := pattern '' E
  let A (σ : Good) : Set PlaneHoneycombMatching := pattern ⁻¹' {σ.val}
  letI : Fintype Good := Fintype.ofFinite _
  have hp : Continuous pattern :=
    continuous_pi fun v => (continuous_apply v.val).comp continuous_subtype_val
  have hH : MeasurableSet H := by
    have he : H = (W.restrict : (HexCoord → ℤ) → W → ℤ) ⁻¹' {W.restrict η} := by
      ext g
      simp [H, funext_iff]
    rw [he]
    exact (Finset.measurable_restrict W) (measurableSet_singleton _)
  have hheight : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hE : E = ⋃ σ : Good, A σ := by
    ext M
    simp only [Set.mem_iUnion]
    constructor
    · intro hM
      exact ⟨⟨pattern M, ⟨M, hM, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨σ, N, hN, rfl⟩, hM⟩
      have hobs := hV M N (fun v hv => congrFun (show pattern M = pattern N from hM) ⟨v, hv⟩)
      intro x hx
      exact (congrArg Prod.snd (congrFun hobs ⟨x, hx⟩)).trans (hN x hx)
  have hdis : Pairwise fun σ τ => Disjoint (A σ) (A τ) := by
    intro σ τ hne
    exact Set.disjoint_left.2 fun M hM hM' => hne
      (Subtype.ext ((show pattern M = σ.val from hM).symm.trans hM'))
  have hmeas (σ : Good) : MeasurableSet (A σ) := hp.measurable (measurableSet_singleton _)
  have hl (σ : Good) : Tendsto (fun k => P k (A σ)) atTop (𝓝 (ν (A σ))) := by
    rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)]
    have he : A σ = {M | ∀ v : V, M.val v.val = σ.val v} := by
      ext M
      simp [A, pattern, funext_iff]
    simpa only [he, ← measureReal_def] using h V σ.val
  change Tendsto (fun k => ((P k).map matchingHeight) H) atTop (𝓝 ((ν.map matchingHeight) H))
  simp only [Measure.map_apply hheight hH, ← show E = matchingHeight ⁻¹' H from rfl,
    hE, measure_iUnion hdis hmeas, tsum_fintype]
  exact tendsto_finsetSum Finset.univ (fun σ _ => hl σ)

end TiltedIsing.Impl.RG
