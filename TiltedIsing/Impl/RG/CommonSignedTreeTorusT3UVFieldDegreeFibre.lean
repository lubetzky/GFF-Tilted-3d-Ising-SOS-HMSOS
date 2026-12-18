-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Collecting signed native receiving histories by exterior degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

private theorem uvReceivingDegree_cast_sum
    {Q B : Type*} [Fintype Q] [AddCommMonoid B] [SMul ℂ B]
    (v : (d : ℕ) → (Fin d → Fin 4) → (Fin d → Q) → B)
    {d e : ℕ} (h : d = e) (a : (Fin e → Fin 4) → (Fin e → Q) → ℂ) :
    (∑ α : Fin d → Fin 4, ∑ x : Fin d → Q,
      a (fun i => α (Fin.cast h.symm i)) (fun i => x (Fin.cast h.symm i)) • v d α x) =
      ∑ α : Fin e → Fin 4, ∑ x : Fin e → Q, a α x • v e α x := by
  subst e
  rfl

/-- Before reading a positive-degree polynomial, collect the signed
histories at each prescribed degree, label word and site tuple. Degrees
above the grid dimension have zero exterior readout. -/
theorem physicalT3_uvReceivingDegreeFibre_readout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {H : Type*} [Fintype H] (degree : H → ℕ)
    (a : (h : H) → (Fin (degree h) → Fin 4) → (Fin (degree h) → Q[T]) → ℂ) :
    let v (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) :=
      ExteriorAlgebra.ιMulti ℂ d (fun i => physicalT3SiteGenerator G D
        ((α i, JetMultiIndex.zero), x i))
    let c (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) :=
      ∑ h, if e : d = degree h then a h (fun i => α (Fin.cast e.symm i))
        (fun i => x (Fin.cast e.symm i)) else 0
    (∑ h, if 2 ≤ degree h then
      ∑ α, ∑ x, a h α x • v (degree h) α x else 0) =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ α, ∑ x, c (n+2) α x • v (n+2) α x := by
  intro v c
  have hcap (d : ℕ) (hd : 2 * G.modes < d) (α : Fin d → Fin 4) (x : Fin d → Q[T]) :
      v d α x = 0 := by
    apply (monomialBasis G.modes).ext_elem
    intro I
    rw [map_zero]
    have hI : I.card ≤ 2 * G.modes := I.card_le_univ.trans_eq (Fintype.card_fin _)
    exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by omega)
  let term (n : ℕ) (h : H) : Algebra G.modes :=
    ∑ α : Fin (n+2) → Fin 4, ∑ x : Fin (n+2) → Q[T],
      (if e : n+2 = degree h then a h (fun i => α (Fin.cast e.symm i))
        (fun i => x (Fin.cast e.symm i)) else 0) • v (n+2) α x
  have hfibre (n : ℕ) :
      (∑ α, ∑ x, c (n+2) α x • v (n+2) α x) = ∑ h, term n h := by
    dsimp only [c, term]
    simp only [Finset.sum_smul]
    calc
      _ = ∑ α : Fin (n+2) → Fin 4, ∑ h, ∑ x : Fin (n+2) → Q[T],
          (if e : n+2 = degree h then a h (fun i => α (Fin.cast e.symm i))
            (fun i => x (Fin.cast e.symm i)) else 0) • v (n+2) α x := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp_rw [hfibre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hn : degree h - 2 ∈ Finset.range (2 * G.modes)
  · rw [Finset.sum_eq_single (degree h - 2)]
    · by_cases hd : 2 ≤ degree h
      · have e : degree h - 2 + 2 = degree h := by omega
        simp only [term, hd, ite_true, dite_eq_left e]
        exact (uvReceivingDegree_cast_sum v e (a h)).symm
      · simp [term, hd, show degree h - 2 + 2 ≠ degree h by omega]
    · intro n _ hne
      have e : n + 2 ≠ degree h := by omega
      simp [term, e]
    · exact fun hnot => (hnot hn).elim
  · have hz : (∑ n ∈ Finset.range (2 * G.modes), term n h) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn'
      have e : n + 2 ≠ degree h := by
        intro e
        apply hn
        simpa only [← e, Nat.add_sub_cancel] using hn'
      simp [term, e]
    rw [hz]
    by_cases hd : 2 ≤ degree h
    · have he : 2 * G.modes < degree h := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp only [hd, ite_true, hcap _ he, smul_zero, Finset.sum_const_zero]
    · simp only [hd, ite_false]

end TiltedIsing.Impl.RG.Packet3
