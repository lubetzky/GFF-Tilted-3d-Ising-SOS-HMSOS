-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedTests
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import Mathlib.Tactic

/-!
# Routing a complete matching to the marked word

The external permutation relabels the retained tests. A matched pair
crossing the marked vertex uses its outside endpoint intact. A pair
internal to that vertex uses the same splitting variables on both legs.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Black occurrence paired to white occurrence `k`. -/
@[expose] def jetWickMatchedBlack {q n : ℕ}
    (σ : Equiv.Perm (Fin q)) (k : Fin q) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.castAdd q (σ k))

/-- Original white occurrence in the complete word. -/
@[expose] def jetWickMatchedWhite {q n : ℕ} (k : Fin q) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.natAdd q k)

/-- The row at a complete occurrence. The frozen configuration is
queried only at endpoints outside the marked word when this function
is restricted to occurrences of that word. -/
@[expose] noncomputable def jetWickRouteMarkedLeg {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    Fin (q + q + n) → JetWickMarkedLeg n :=
  Fin.addCases
    (Fin.addCases
      (fun b =>
        let k := σ.symm b
        if a.whiteVertex k = i then .splitBlack (z k).1 (z k).2
        else .crossing true (v (jetWickMatchedWhite k)))
      (fun k =>
        if a.blackVertex (σ k) = i then .splitWhite (z k).1 (z k).2
        else .crossing false (v (jetWickMatchedBlack σ k))))
    (fun j => .retained (π j))

/-- The rows seen by the marked vertex are independent of the marked
coordinates. The opposite endpoint of a crossing row really is outside. -/
theorem jetWickRouteMarkedLeg_congr_outside {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v v' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ))
    (h : ∀ j, a.owner j ≠ i → v j = v' j) (j : Fin (q + q + n)) :
    jetWickRouteMarkedLeg a i π σ v z j = jetWickRouteMarkedLeg a i π σ v' z j := by
  refine Fin.addCases ?_ ?_ j
  · intro t
    refine Fin.addCases ?_ ?_ t
    · intro b
      simp only [jetWickRouteMarkedLeg, Fin.addCases_left]
      split_ifs with hb
      · rfl
      · exact congrArg (JetWickMarkedLeg.crossing true) (h (jetWickMatchedWhite (σ.symm b)) hb)
    · intro k
      simp only [jetWickRouteMarkedLeg, Fin.addCases_left, Fin.addCases_right]
      split_ifs with hw
      · rfl
      · exact congrArg (JetWickMarkedLeg.crossing false) (h (jetWickMatchedBlack σ k) hw)
  · intro j
    simp only [jetWickRouteMarkedLeg, Fin.addCases_right]

/-- At a proper marked vertex of a connected matching there is a
matched pair from that vertex to another vertex. -/
theorem jetWick_exists_crossing_of_connected {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (i j : Fin s) (hij : j ≠ i)
    (hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :
    ∃ k, (a.blackVertex (σ k) = i ∧ a.whiteVertex k ≠ i) ∨
      (a.whiteVertex k = i ∧ a.blackVertex (σ k) ≠ i) := by
  by_contra! h
  let P := Setoid.ker (fun t : Fin s => t = i)
  have hP : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid ≤ P := by
    apply (diracWickContractionGraph_partition _ _ _ _).mpr
    intro k
    change (a.blackVertex (σ k) = i) = (a.whiteVertex k = i)
    exact propext ⟨(h k).1, (h k).2⟩
  have hrel : P i j := hP (by rw [hconn]; trivial : _)
  exact hij (Eq.mp (show (i = i) = (j = i) from hrel) rfl)

/-- A crossing in the connected graph anchors the entire marked word.
For a graph with one vertex, the retained summable test anchors it. -/
theorem jetWickRouteMarkedLeg_exists_anchor {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ))
    {R : ℝ} (φ : JetLowFamily R n) (hφ : ∃ j : Fin n, ∀ l, Summable (fun x => ‖φ.jetValue j l x‖))
    (hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :
    ∃ j : Fin (a.words i).length,
      match jetWickRouteMarkedLeg a i π σ v z ((a.words i).get j) with
      | .retained k => ∀ l, Summable (fun x => ‖φ.jetValue k l x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False := by
  have hslot (t : Fin (q + q + n)) (ht : a.owner t = i) :
      ∃ u : Fin (a.words i).length, (a.words i).get u = t := by
    subst i
    exact a.exists_word_slot t
  by_cases h : ∃ j : Fin s, j ≠ i
  · obtain ⟨j, hj⟩ := h
    obtain ⟨k, hk | hk⟩ := jetWick_exists_crossing_of_connected a σ i j hj hconn
    · obtain ⟨u, hu⟩ := hslot (jetWickMatchedBlack σ k) hk.1
      refine ⟨u, ?_⟩
      rw [hu]
      simp only [jetWickMatchedBlack, jetWickRouteMarkedLeg, Fin.addCases_left,
        Equiv.symm_apply_apply, ite_eq_right hk.2]
    · obtain ⟨u, hu⟩ := hslot (jetWickMatchedWhite k) hk.1
      refine ⟨u, ?_⟩
      rw [hu]
      simp only [jetWickMatchedWhite, jetWickRouteMarkedLeg, Fin.addCases_left,
        Fin.addCases_right, ite_eq_right hk.2]
  · push Not at h
    obtain ⟨k, hk⟩ := hφ
    obtain ⟨u, hu⟩ := hslot (Fin.natAdd (q + q) (π.symm k)) (h _)
    refine ⟨u, ?_⟩
    rw [hu]
    simpa only [jetWickRouteMarkedLeg, Fin.addCases_right, Equiv.apply_symm_apply] using hk

end TiltedIsing.Impl.RG
