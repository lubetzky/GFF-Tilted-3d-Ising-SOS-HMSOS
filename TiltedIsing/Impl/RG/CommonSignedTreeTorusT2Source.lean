-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusSourcePeriodization
import Mathlib.Tactic

/-! # Ordered source coordinates of the physical chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open scoped BigOperators

/-- At the black source anchor the reflected ordered lift of the physical
bare edge carries the outgoing white Fermi phase (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem physicalT2_edgePhase (A : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (r : Fin 3) (ω ω' : Fin 2) :
    let e : FirstSourceEdge := (0, r)
    let E := torusFirstStepSourceEdge e
    let x : Fin 2 → Pt := ![-(firstTreePlanarOccurrence E.1).2, -(firstTreePlanarOccurrence E.2).2]
    let d := rgIntegerDisplacement (selectedPatchFourierCoord (honeycombNeighborCoord 0 r))
    rgPlanarBerezinEdgeCoefficient w (fun _ => 1) E *
      infraredFermiPhase A.shell.p ![jetBlackLabel ω, jetWhiteLabel ω'] x =
    (planeEdgeWeight w 0 (honeycombNeighborCoord 0 r) : ℂ) *
      Complex.exp (-Complex.I * (sourceMomentumDot (A.shell.p ω') d : ℂ))
    := by
  intro e E x d
  have hE : E = (blackVertex 0, whiteVertex (honeycombNeighborCoord 0 r)) := rfl
  rw [hE, rgPlanarBerezinEdgeCoefficient_blackNeighbor]
  congr 1
  have hx₀ : x 0 = 0 := rfl
  have hx₁ : rgIntegerDisplacement (x 1) = d := by
    ext <;> simp [x, E, e, d, torusFirstStepSourceEdge, firstTreePlanarOccurrence,
      whiteVertex, selectedPatchFourierCoord, rgIntegerDisplacement]
  have hfw : infraredLabelFlavor (jetWhiteLabel ω') = ω' := by
    apply Fin.ext
    simp only [infraredLabelFlavor, jetWhiteLabel]
    omega
  have hw : (jetWhiteLabel ω').val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hcoord : rgIntegerDisplacement (x 0) = 0 := by
    rw [hx₀]
    simp [rgIntegerDisplacement]
  unfold infraredFermiPhase
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hcoord, hx₁, hfw]
  simp only [infraredSignedMomentum, hw, ite_false]
  have hangle (p : ℝ × ℝ) : sourceMomentumDot p 0 = 0 := by simp [sourceMomentumDot]
  rw [hangle, Complex.ofReal_zero, zero_add]
  have hneg : sourceMomentumDot (-A.shell.p ω') d = -sourceMomentumDot (A.shell.p ω') d := by
    simp [sourceMomentumDot]
    ring
  rw [hneg, Complex.ofReal_neg]
  congr 1
  ring

private theorem physicalT2_subword_pair (e : CoefficientRgEdge) (u v i : Fin 2) :
    subword [e,e] ![u,v] i =
      (if u = i then [e] else []) ++ (if v = i then [e] else []) := by
  simp [subword, List.ofFn_succ, List.filterMap_cons]
  split_ifs <;> rfl

/-- Two coincident marks contribute one contact on each child and one
split term. This is the allocation before the independent sibling factorial. -/
theorem physicalT2_repeatedAllocation (e : CoefficientRgEdge) (U : SourceWord → Raw)
    (row : (Fin 2 → Raw) → ℂ) :
    allocate [e,e] U row =
      row ![U [e,e], U []] + row ![U [e], U [e]] + row ![U [], U [e,e]]
    := by
  classical
  unfold allocate
  let f := fun g : Fin 2 → Fin 2 =>
    (∏ i, (((subword [e,e] g i).length.factorial : ℕ) : ℂ)) * row (fun i => U (subword [e,e] g i))
  have hsum : (∑ g : Fin 2 → Fin 2, f g) =
      ∑ a : Fin 2, ∑ b : Fin 2, f ![a,b] := by
    calc
      _ = ∑ ab : Fin 2 × Fin 2, f ![ab.1,ab.2] :=
        (Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f).symm
      _ = _ := Fintype.sum_prod_type (fun ab : Fin 2 × Fin 2 => f ![ab.1,ab.2])
  change ((2 : ℕ).factorial : ℂ)⁻¹ * (∑ g : Fin 2 → Fin 2, f g) = _
  rw [hsum]
  simp only [Fin.sum_univ_two, f, Fin.prod_univ_two, physicalT2_subword_pair]
  norm_num
  have h00 : (fun i : Fin 2 => U ((if (0 : Fin 2) = i then [e] else []) ++
      (if (0 : Fin 2) = i then [e] else []))) = ![U [e,e], U []] := by
    funext i
    fin_cases i <;> rfl
  have h11 : (fun i : Fin 2 => U ((if (1 : Fin 2) = i then [e] else []) ++
      (if (1 : Fin 2) = i then [e] else []))) = ![U [], U [e,e]] := by
    funext i
    fin_cases i <;> rfl
  have h01 : (fun i : Fin 2 => U ((if (0 : Fin 2) = i then [e] else []) ++
      (if (1 : Fin 2) = i then [e] else []))) = ![U [e], U [e]] := by
    funext i
    fin_cases i <;> rfl
  have h10 : (fun i : Fin 2 => U ((if (1 : Fin 2) = i then [e] else []) ++
      (if (0 : Fin 2) = i then [e] else []))) = ![U [e], U [e]] := by
    funext i
    fin_cases i <;> rfl
  rw [h00,h11,h01,h10]
  ring

/-- The marginal two-field one-source remainder is anchored at the
source on the same native sampler as the ordinary history. -/
theorem physicalT2_sourceRemainder (A : AdaptedInfraredCutoffData)
    (j : ℕ) (e : CoefficientRgEdge) (K : Raw) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    bilinear e (C.sourceR (j+1) e K) = sourceBilinearF54Remainder D (j+1) (bilinear e K)
    := by
  intro D C
  exact C.sourceGraph D rfl rfl j e K

/-- The contact and split rows already summed in the first shell feed the
second shell in its own field units. A repeated word bypasses the one-source
bilinear localization and retains its ordered slots. -/
theorem physicalT2_repeat_secondInput (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : PosWord → Raw) (e : CoefficientRgEdge) :
    let C := physicalKernelChart A false
    let u := PhysicalT2BulkHistory.state A V
    let get := C.measuredSource u R (fun _ _ _ => 0)
    let U (j : ℕ) := C.sourceInput (u j) (get j).1 (get j).2
    U 1 [e,e] = sourceRGRawNormalize (PhysicalT2BulkHistory.divisor A V 0)
      (orderedField (C.pair (u 0).1) (U 0) [e,e])
    := by
  intro C u get U
  change sourceRGRawAdd (sourceRGRawNormalize _ (C.sourceNext (u 0).1 (U 0) (e,[e])))
    (fun _ _ _ => 0) = _
  funext n a x
  simp only [KernelChart.sourceNext, sourceRGRawAdd, add_zero]
  rfl

/-- The outgoing bulk row of any ordered word periodizes in the actual
leg characters of the grid. Absolute convergence is needed
in all field positions, including the first source-relative leg. -/
theorem physicalT2_orderedRow_periodized_of_summable
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (R : PosWord → Raw)
    (j : ℕ) (word : SourceWord) {d : ℕ} :
    let C := physicalKernelChart A false
    let F := physicalKernelGrid G A
    letI _sites := F.sites
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0) j
    let K := orderedField (C.pair (u j).1) (C.sourceInput (u j) carry.1 carry.2) word
    ∀ (a : Fin d → Fin 4 × AddChar (Pt ⧸ F.period) ℂ) (m : Fin d → JetMultiIndex),
      let α := Prod.fst ∘ a
      let row := K d (fun i => (α i, m i))
      let q i := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor (α i),(a i).2)
      let χ i := finiteVolumeJetChargeCharacter (α i) (q i)
      Summable (fun x => ‖row x‖) →
      (∑' x, row x * jetSymbolPhase α q x) =
        ∑ y : Fin d → Pt ⧸ F.period,
          finiteVolumeRelativePeriodization F.period (fun i => F.legBoundaryCharacter (α i)) row y *
            ∏ i, χ i (infraredTorusImageEquiv F.period (y i, 0))
    := by
  intro C F u carry K a m α row q χ hrow
  exact F.source_row_eq_periodized a row hrow

end TiltedIsing.Impl.RG.Packet3
