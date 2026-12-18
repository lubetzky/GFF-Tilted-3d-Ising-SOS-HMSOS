-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkKernelTerms
import Mathlib.Tactic

/-! # Eventual convergence of an actual bulk term on its chart -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- A common-index term only needs an eventual embedding. Its entire
twist and source polydisc can use the same threshold in that embedding. -/
theorem torusFirstTrees_commonKernelTerm_eventually_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (ε : ℝ) (hε : 0 < ε) :
    let H := F.biUnion (fun e => {e.val.1,e.val.2})
    let R := torusFirstStepModeCoordinates
    let out (j : Fin (2*d)) := let z := torusFirstTreesPlanarChartOutput site j
      (R.symm z.1,z.2)
    ∀ᶠ m : ℕ in atTop, ∃ hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
        (i.positions H : Set HexCoord),
      ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ source : F → ℂ, (∀ f, ‖source f‖ ≤ ρ) →
      let Γ := rgPeriodLattice (T m).basis
      let phase := (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
        (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹
      ‖phase * torusFirstTreesTorusKernelTerm A β ξ (hT m) D y c
          (torusFirstTreesProjectedSource (T m) F source) (quotientHex Γ ∘ out) U
          (i.projectFullInputs H (T m) hi) -
        torusFirstTreesPlanarKernelTerm A β ξ D L M F source c site U i.inputs‖ < ε := by
  intro H R out
  obtain ⟨K,hK⟩ := eventually_atTop.mp (torusFirstTrees_planarRootedIndex_eventually_embeds
    (torusFirstTreesAdmissibleTorusFamily A T hT hscale) i H)
  let T' (n : ℕ) := T (n+K)
  have hi (n : ℕ) : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T' n).basis))
      (i.positions H : Set HexCoord) := hK _ (by omega)
  obtain ⟨N,hN⟩ := torusFirstTrees_commonKernelTerm_uniform A T' (fun n => hT (n+K))
    (hscale.comp (tendsto_add_atTop_nat K)) β hβ ξ hξ i F ρ hρ D hprofile L M c site U hi ε hε
  refine eventually_atTop.mpr ⟨N+K,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ : ∃ n, m = n+K := ⟨m-K,by omega⟩
  exact ⟨hi n,hN n (by omega)⟩

end TiltedIsing.Impl.RG
