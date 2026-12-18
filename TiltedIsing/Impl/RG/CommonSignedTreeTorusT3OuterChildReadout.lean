-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAllocatedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations

/-! # Labelled torus UV children at a fixed connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- The ordered source readout at an original outer history distributes
over the assignments of the original labelled source slots. The owner
map stays in the sum index as the coordinate is evaluated. -/
theorem physicalT3_outerHistoryRow_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (I : Finset (Fin (2 * n)))
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n) :
    coefficientRgSourceTaylorReadout (fun X => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E X) C L I i) w =
      ∑ owner : Fin m → Fin k, physicalTorusFieldAllocatedCutoffRow D β ξ hT cut y C w L I i owner := by
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let c := torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
    (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
    (L ∘ physicalTorusOuterWordVector ∘ label) I i.2
  let endpoint v (X : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut y
    (torusFirstStepProjectSources T E X) (i.1 v)
  have ha (v : Fin k) : AnalyticAt ℂ (endpoint v) 0 :=
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) 0
  let f (X : CoefficientRgFiniteSource E) := ∏ v, endpoint v X
  have hf : AnalyticAt ℂ f 0 := Finset.univ.analyticAt_fun_prod (fun v _ => ha v)
  have hrow :
      (fun X => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E X) C L I i) =
      fun X => ((k.factorial : ℂ)⁻¹ * c) • f X := by
    funext X
    change ((k.factorial : ℂ)⁻¹ * f X) * c = _
    rw [smul_eq_mul]
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hrow, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  change _ * (_ * iteratedFDeriv ℂ m (fun X => ∏ v, endpoint v X) 0 (fun j => Pi.single (w j) 1)) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations endpoint ha, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  unfold physicalTorusFieldAllocatedCutoffRow
  dsimp only [endpoint, c, word, label]
  ring

/-- At either absorbed cutoff, the independent formal logarithm
at one positive connected order has the finite sum on the original
outer histories and their labelled allocations. The patch index uses
the native quotient matching and connectivity conditions. -/
theorem physicalT3_UVSiteFieldLogOrder_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (j : Fin 2) (k : ℕ) (I : Finset (Fin (2 * G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let H := PhysicalTorusOuterHistory J (k + 1) G.modes
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalT3PreparedInteractionReadout
        (fun X => physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k + 1)) w I =
      ∑ i : H, ∑ owner : Fin m → Fin (k + 1),
        physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C w L I i owner := by
  intro J C L H
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let row (i : H) (X : CoefficientRgFiniteSource E) :=
    physicalTorusOuterHistoryRow F β ξ hT cut G.twist (torusFirstStepProjectSources T E X) C L I i
  have hsum : (fun X => (monomialBasis G.modes).coord I
      (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k + 1))) =
      (fun X => ∑ i : H, row i X) := by
    funext X
    have h := physicalTorusUVSiteFieldLogOrder_coord_hasSum_history F β ξ hT G S O cut r out X j k I
    exact h.tsum_eq.symm.trans (tsum_fintype (f := fun i : H => row i X))
  have ha (i : H) : ContDiffAt ℂ m (row i) 0 :=
    (physicalTorusOuterHistoryRow_analyticAt F β ξ hT cut G.twist C L I i 0).contDiffAt
  rw [physicalT3PreparedInteractionReadout, coefficientRgSourceTaylorReadout, hsum,
    iteratedFDeriv_fun_sum_apply (fun i _ => ha i)]
  simp only [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact physicalT3_outerHistoryRow_eq_allocatedSum F β ξ hT cut G.twist w C L I i

end TiltedIsing.Impl.RG.Packet3

