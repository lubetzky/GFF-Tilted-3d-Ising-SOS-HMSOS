-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGroupedWords
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGroupedWords

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Restrict the signed cutoff-zero coordinate to a prescribed set of
relative images. The selection is made on the original planar tuple
and so is common to every outgoing Fourier assignment. -/
theorem physicalFieldBarePlanar_cutoffZero_imageSlice_eq_wordCoordinates_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (I : Finset (Fin (2*G.modes)))
    (hI : 2 ≤ I.card) (keep : (Fin m → rgPeriodLattice T.basis) → Prop) :
    let P := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), VacuumPlanarTuple T e owner
    let H (p : P) := PhysicalFieldBarePlanarHistory p.2.2.val.1 G.modes
    let F (p : P) := UVPlaneFastTupleHistory p.2.2.val.1
    let row (i : Σ p, H p) :=
      physicalFieldBarePlanarCutoffRow D β ξ w G S O e i.1.2.1 i.1.2.2 i.2 0 I
    let word (p : P) (h : F p) :=
      physicalFieldBarePlanarBBFFactor D β ξ w G S O e p.2.1 p.2.2 h *
        (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ h.degree (fun j =>
          physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter j).2))
    let chosen : Set P := {p | keep p.2.2.val.2}
    Summable (fun i => ‖row i‖) →
    (∑' i : Σ p : chosen, H p.val, row ⟨i.1.val,i.2⟩) =
      ∑' p : chosen, ∑' h : {h : F p.val // 2 ≤ h.degree}, word p.val h.val := by
  classical
  intro P H F row word chosen hAbs
  let incl (i : Σ p : chosen, H p.val) : Σ p : P, H p := ⟨i.1.val,i.2⟩
  have hIncl : Function.Injective incl := by
    rintro ⟨⟨p,hp⟩,a⟩ ⟨⟨q,hq⟩,b⟩ h
    change (⟨p,a⟩ : Σ p : P, H p) = ⟨q,b⟩ at h
    cases h
    rfl
  have hRow := hAbs.of_norm.comp_injective hIncl
  change (∑' i, (row ∘ incl) i) = _
  rw [hRow.tsum_sigma]
  apply tsum_congr
  intro q
  let p := q.val
  let A := barePlanarAssignmentsEquiv (d := G.modes) p.2.2.val.1
  let assigned (j : Σ h : F p, Fin h.degree → Fin (2*G.modes)) := row ⟨p, A j⟩
  have hSummable : Summable assigned := (hAbs.of_norm.sigma_factor p).comp_injective A.injective
  calc
    (∑' h : H p, row ⟨p,h⟩) = ∑' i, assigned i := (A.tsum_eq (fun h => row ⟨p,h⟩)).symm
    _ = ∑' h : F p, word p h := by
      rw [hSummable.tsum_sigma]
      apply tsum_congr
      intro h
      rw [tsum_fintype]
      exact physicalFieldBarePlanar_sum_assignments_eq_word D β ξ w G S O e p.2.1 p.2.2 h I
    _ = ∑' h : {h : F p // 2 ≤ h.degree}, word p h.val := by
      change _ = ∑' h : ↥{h : F p | 2 ≤ h.degree}, word p h.val
      rw [tsum_subtype]
      apply tsum_congr
      intro h
      by_cases hh : 2 ≤ h.degree
      · simp [Set.indicator, hh]
      · have hne : h.degree ≠ I.card := ne_of_lt ((Nat.lt_of_not_ge hh).trans_le hI)
        have hz : word p h = 0 := by
          unfold word
          rw [externalCoordinate_eq_sum_labels, Finset.mul_sum]
          apply Finset.sum_eq_zero
          intro i _
          rw [physicalFieldBare_emittedAssignment_eq_zero_of_degree_ne _ i I hne, mul_zero]
        simp [Set.indicator, hh, hz]

end TiltedIsing.Impl.RG.Packet3
