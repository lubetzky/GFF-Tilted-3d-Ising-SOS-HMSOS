-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum

/-! # Absolute relative-position sums after collecting each vacuum allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The absolute joint BBF sum controls the signed allocation readouts at
all relative anchors simultaneously. Their sum is the connected scalar
with the original sibling and source factorials. -/
theorem routeB_pairVacuumAllocation_relativeMass_of_BBFRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (c : Fin 2 → Fin 3)
    (hRows : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g U [(0,c 0),(z.1,c 1)] z.2‖)) :
    let I := Σ r : ℕ, Σ d : SourceRGVacuumColorDatum (r+1), Fin 2 → Fin (r+1)
    let f (z : Pt) (i : I) :=
      let ⟨r,d,owner⟩ := i
      let w : SourceWord := [(0,c 0),(z,c 1)]
      ((((r+1).factorial : ℂ)⁻¹ * (w.length.factorial : ℂ)⁻¹ *
        ∏ l, (((subword w owner l).length.factorial : ℕ) : ℂ))) *
        sourceRGVacuumContraction g (r+1) d (fun l => U (subword w owner l))
    (Summable (fun z : Pt × I => ‖f z.1 z.2‖)) ∧
      ∀ z, connectedScalar g U [(0,c 0),(z,c 1)] = ∑' i, f z i := by
  intro I f
  let T (i : I) := BulkVacuumOccurrences i.2.1 ×
    JetKernelOneStepWickHistories i.2.1.family.blackVertex i.2.1.family.whiteVertex
  let E : (Σ v : Pt × I, T v.2) ≃ Pt × BulkVacuumRowIndex 2 :=
    ⟨fun ⟨⟨z, r, d, o⟩, y, h⟩ => (z, ⟨r, d, o, y, h⟩),
     fun ⟨z, r, d, o, y, h⟩ => ⟨(z, ⟨r, d, o⟩), y, h⟩,
     by rintro ⟨⟨z, r, d, o⟩, y, h⟩; rfl,
     by rintro ⟨z, r, d, o, y, h⟩; rfl⟩
  let row (v : Pt × I) (t : T v.2) :=
    bulkVacuumBBFRow g U [(0,c 0),(v.1,c 1)] ⟨v.2.1, v.2.2.1, v.2.2.2, t.1, t.2⟩
  have h := hRows.comp_injective E.injective
  have hSigma : Summable (fun q : Σ v : Pt × I, T v.2 => ‖row q.1 q.2‖) :=
    h.congr (by rintro ⟨⟨z,r,d,o⟩,y,h⟩; rfl)
  have hFiber := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hSigma
  have hFibre (v : Pt × I) : HasSum (row v) (f v.1 v.2) := by
    rcases v with ⟨z,r,d,o⟩
    exact bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable g U
      [(0,c 0),(z,c 1)] r d o (hFiber.1 ⟨z,r,d,o⟩)
  refine ⟨hFiber.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun v =>
    (hFibre v).norm_le_of_bounded (hFiber.1 v).hasSum (fun _ => le_rfl), ?_⟩
  intro z
  have hz := hRows.prod_factor z
  let E₀ : (Σ i : I, T i) ≃ BulkVacuumRowIndex 2 :=
    ⟨fun ⟨⟨r,d,o⟩,y,h⟩ => ⟨r,d,o,y,h⟩,
     fun ⟨r,d,o,y,h⟩ => ⟨⟨r,d,o⟩,y,h⟩,
     by rintro ⟨⟨r,d,o⟩,y,h⟩; rfl,
     by rintro ⟨r,d,o,y,h⟩; rfl⟩
  let F (v : Σ i : I, T i) := row (z,v.1) v.2
  have hSum : Summable F := ((hz.comp_injective E₀.injective).congr
    (show ∀ v, (‖bulkVacuumBBFRow g U [(0,c 0),(z,c 1)] (E₀ v)‖) = ‖F v‖ by
      rintro ⟨⟨r,d,o⟩,y,h⟩; rfl)).of_norm
  calc
    _ = ∑' v : BulkVacuumRowIndex 2, bulkVacuumBBFRow g U [(0,c 0),(z,c 1)] v :=
      (bulkVacuumBBFRows_hasSum_of_summable g U (e := [(0,c 0),(z,c 1)])
        (by simp) hz).tsum_eq.symm
    _ = ∑' v, F v := by
      refine (E₀.tsum_eq (bulkVacuumBBFRow g U [(0,c 0),(z,c 1)])).symm.trans ?_
      apply tsum_congr
      rintro ⟨⟨r,d,o⟩,y,h⟩
      rfl
    _ = ∑' i, f z i := by
      rw [hSum.tsum_sigma]
      exact tsum_congr (fun i => (hFibre (z,i)).tsum_eq)

end TiltedIsing.Impl.RG.Packet3
