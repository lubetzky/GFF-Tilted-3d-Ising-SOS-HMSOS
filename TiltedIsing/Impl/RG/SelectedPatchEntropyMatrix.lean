-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropyNode
public import TiltedIsing.Impl.RG.SelectedPatchGain
import Mathlib.Tactic

/-! # Link an actual entropy-selected region to the patch matrix

See the proof of Proposition 5.5 [`prop:fat_pattern`]. The single-block matrix below uses exactly the
canonical black/white enumeration of the actual selected region.
No patch gain is inserted into the carrier.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- A single actual boundary-deleted region as an enumerated selected
patch support, with no complement block (the proof of Proposition 5.5 [`prop:fat_pattern`]). -/
@[expose] noncomputable def selectedPatchSupportOfEntropy (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) : SelectedPatchSupport (entropyInteriorSize L T) 1 where
  black := fun i => ((entropyInteriorEnumeration L T).black i).val.1
  white := fun i => ((entropyInteriorEnumeration L T).white i).val.1
  black_injective := by
    intro i j he
    apply (entropyInteriorEnumeration L T).black.injective
    apply Subtype.ext
    exact Prod.ext he (((entropyInteriorEnumeration L T).black i).property.2.trans
      ((entropyInteriorEnumeration L T).black j).property.2.symm)
  white_injective := by
    intro i j he
    apply (entropyInteriorEnumeration L T).white.injective
    apply Subtype.ext
    exact Prod.ext he (((entropyInteriorEnumeration L T).white i).property.2.trans
      ((entropyInteriorEnumeration L T).white j).property.2.symm)
  patch := fun _ => some 0

/-- The constructed selected-patch matrix is the actual finite
Kasteleyn kernel, including its zero nonedge entries. -/
theorem selectedPatchMatrix_ofEntropy (L : ℕ) (T : Dimers.PlaneHoneycombMatching)
    (w : LiquidHoneycombWeights) :
    selectedPatchMatrix (selectedPatchSupportOfEntropy L T) w =
      bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
        (fun e => (entropyInteriorKernel L T w e : ℂ)) 0 := by
  classical
  let E := entropyInteriorEnumeration L T
  ext i j
  have hblack : (E.black i).val = blackVertex (E.black i).val.1 :=
    Prod.ext rfl (E.black i).property.2
  have hwhite : (E.white j).val = whiteVertex (E.white j).val.1 :=
    Prod.ext rfl (E.white j).property.2
  by_cases hij : (i,j) ∈ E.graph.edges
  · simp [selectedPatchMatrix, selectedPatchSupportOfEntropy, bipartiteSourceKernel,
      bipartiteSourceWeight, entropyInteriorKernel, E, hij]
  · have hzero : (planeEdgeWeight w (E.black i).val.1 (E.white j).val.1 : ℂ) = 0 := by
      rw [selectedPatch_edgeWeight_sum]
      apply Finset.sum_eq_zero
      intro r _
      apply if_neg
      intro he
      apply hij
      apply (E.mem_graph_edges i j).mpr
      rw [hblack]
      apply (honeycomb_adj_black_iff _ _).mpr
      refine ⟨r, ?_⟩
      rw [hwhite, he]
    simp [selectedPatchMatrix, selectedPatchSupportOfEntropy, bipartiteSourceKernel,
      E, hij, hzero]

/-- The determinant gain of an actual entropy patch transfers to the
same `K_I` used by the matrix and exterior-product construction. -/
theorem selectedPatchSupportOfEntropy_gain_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching,
        Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤
          ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L T) w).det‖ := by
  obtain ⟨_,_,hnode⟩ := entropyPatchNode_of_externalInputs hexistence hpressure
  obtain ⟨L₀,hL₀⟩ := hnode δ hδ
  refine ⟨L₀,?_⟩
  intro L hL w
  obtain ⟨T,_,_,_,hdet,hgain⟩ := hL₀ L hL w
  refine ⟨T,?_⟩
  rw [selectedPatchMatrix_ofEntropy, hdet]
  exact hgain

end TiltedIsing.Impl.RG
