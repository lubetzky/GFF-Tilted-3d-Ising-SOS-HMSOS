-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTorusHeight
import Mathlib.Tactic

/-! # One black site per occupied orientation-labelled orbit -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators

noncomputable local instance (T : RGTorusShape) : Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

/-- At a black quotient site, the unique incident orbit has that site
as its black endpoint (Definition 4.3 [`def:rg-admissible`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgTorusPerfectMatchingIncidentEdge_black_site {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (x : HexCoord ⧸ rgPeriodLattice T.basis) :
    (rgTorusPerfectMatchingIncidentEdge M (x, true)).1.1 = (x, true) := by
  let e := rgTorusPerfectMatchingIncidentEdge M (x, true)
  have hm := (rgTorusPerfectMatchingIncidentEdge_mem M (x, true)).2
  have h : (x, true) = e.1.1 ∨ (x, true) = rgTorusEdgeWhiteEndpoint e := by
    simpa only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] using hm
  rcases h with h | h
  · exact h.symm
  · have hcolor := congrArg Prod.snd h
    have he : e.1.1.2 = true := e.1.2
    simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, he] at hcolor

/-- Each occupied orbit of orientation `i` is counted once when
summing the orientation indicators over black quotient sites. The
count respects the orientation labels even for parallel short-period
orbits (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgTorusPerfectMatchingOrientationCounts_eq_black_sites {T : RGTorusShape}
    [Fintype (HexCoord ⧸ rgPeriodLattice T.basis)]
    (M : RGTorusPerfectEdgeMatching T) (i : Fin 3) :
    rgTorusPerfectMatchingOrientationCounts M i =
      (Finset.univ.filter fun x : HexCoord ⧸ rgPeriodLattice T.basis =>
        rgTorusPerfectMatchingOrientationAt M (x, true) = i).card := by
  classical
  let G := HexCoord ⧸ rgPeriodLattice T.basis
  let target : Finset G :=
    Finset.univ.filter fun x => rgTorusPerfectMatchingOrientationAt M (x, true) = i
  change (M.1.filter fun e => e.2 = i).card = target.card
  have hsite (e : RGTorusEdgeOrbit T) : e.1.1 = (e.1.1.1, true) := Prod.ext rfl e.1.2
  have hread (e : RGTorusEdgeOrbit T) (he : e ∈ M.1) :
      rgTorusPerfectMatchingIncidentEdge M (e.1.1.1, true) = e := by
    have hs := rgTorusPerfectMatchingIncidentEdge_mem M (e.1.1.1, true)
    apply rgTorusPerfectMatching_incident_edge_unique M hs.1 he hs.2
    rw [← hsite e]
    simp [rgTorusEdgeOrbitSupport]
  apply Finset.card_bij (fun e _ => e.1.1.1)
  · intro e he
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      rw [rgTorusPerfectMatchingOrientationAt, hread e hm]
      exact hi⟩
  · intro e he f hf hef
    have hm := (Finset.mem_filter.mp he).1
    have hn := (Finset.mem_filter.mp hf).1
    exact (hread e hm).symm.trans ((congrArg
      (fun x : G => rgTorusPerfectMatchingIncidentEdge M (x, true)) hef).trans (hread f hn))
  · intro x hx
    let e := rgTorusPerfectMatchingIncidentEdge M (x, true)
    refine ⟨e, Finset.mem_filter.mpr ⟨(rgTorusPerfectMatchingIncidentEdge_mem M _).1,
      (Finset.mem_filter.mp hx).2⟩, ?_⟩
    exact congrArg Prod.fst (rgTorusPerfectMatchingIncidentEdge_black_site M x)


/-- The sum of the actual finite-sector black-site marginals is the
prescribed count. This identity uses only the support of the sector PMF,
so a separate translation proof can identify each individual marginal
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorLaw_sum_blackSiteMarginals
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) [Fintype (HexCoord ⧸ rgPeriodLattice T.basis)]
    [Fintype (RGTorusPerfectEdgeMatching T)]
    (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (i : Fin 3) :
    let p := coefficientRgSectorLaw F hβ hξ T hT k hk
    (∑ x : HexCoord ⧸ rgPeriodLattice T.basis, ∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationAt M (x, true) = i then (p M).toReal else 0) =
      (k i : ℝ) := by
  classical
  intro p
  rw [Finset.sum_comm]
  have hs (M : RGTorusPerfectEdgeMatching T) :
      (∑ x : HexCoord ⧸ rgPeriodLattice T.basis,
        if rgTorusPerfectMatchingOrientationAt M (x, true) = i then (p M).toReal else 0) =
        (p M).toReal * (k i : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, ← rgTorusPerfectMatchingOrientationCounts_eq_black_sites]
    by_cases hM : rgTorusPerfectMatchingOrientationCounts M = k
    · rw [hM, mul_comm]
    · have hp : p M = 0 := by
        rw [coefficientRgSectorLaw_apply]
        simp [coefficientRgSectorWeight, hM]
      simp [hp]
  simp_rw [hs, ← Finset.sum_mul]
  have hp : (∑ M, (p M).toReal) = 1 := by
    have hp' := p.tsum_coe
    rw [tsum_fintype] at hp'
    have hr := congrArg ENNReal.toReal hp'
    rw [ENNReal.toReal_sum (fun M _ => p.apply_ne_top M), ENNReal.toReal_one] at hr
    exact hr
  rw [hp, one_mul]

end TiltedIsing.Impl.RG
