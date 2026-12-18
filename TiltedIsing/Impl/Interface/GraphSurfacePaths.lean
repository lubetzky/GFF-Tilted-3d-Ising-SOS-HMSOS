-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryConnectivity

/-! # Paths along complete reference walls

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]: consecutive graph columns are joined
by their complete wall. This module works before diagonal projection,
so negative walls and folds retain their actual oriented face labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- Physical edge adjacency of oriented faces, §3.2.1 [`sec:sos-histories`]. -/
def physicalFaceGraph : SimpleGraph OrientedReferenceFace where
  Adj q r := TiltedIsing.PlaquetteAdj q.1 r.1
  symm := ⟨fun _ _ h => physicalPlaquetteAdj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Reachability using only faces of the specified patch. Membership of both
endpoints is retained even for a path of length zero. -/
def PatchFaceReach (P : Set OrientedReferenceFace) (q r : OrientedReferenceFace) : Prop :=
  ∃ (hq : q ∈ P) (hr : r ∈ P),
    (physicalFaceGraph.induce P).Reachable ⟨q, hq⟩ ⟨r, hr⟩

theorem PatchFaceReach.refl {P : Set OrientedReferenceFace} {q : OrientedReferenceFace}
    (hq : q ∈ P) : PatchFaceReach P q q := ⟨hq, hq, .refl _⟩

theorem PatchFaceReach.symm {P : Set OrientedReferenceFace} {q r : OrientedReferenceFace}
    (h : PatchFaceReach P q r) : PatchFaceReach P r q := by
  obtain ⟨hq, hr, h⟩ := h
  exact ⟨hr, hq, h.symm⟩

theorem PatchFaceReach.trans {P : Set OrientedReferenceFace} {q r s : OrientedReferenceFace}
    (h : PatchFaceReach P q r) (h' : PatchFaceReach P r s) : PatchFaceReach P q s := by
  obtain ⟨hq, hr, h⟩ := h
  obtain ⟨_, hs, h'⟩ := h'
  exact ⟨hq, hs, h.trans h'⟩

theorem PatchFaceReach.of_adj {P : Set OrientedReferenceFace} {q r : OrientedReferenceFace}
    (hq : q ∈ P) (hr : r ∈ P) (ha : TiltedIsing.PlaquetteAdj q.1 r.1) :
    PatchFaceReach P q r := ⟨hq, hr, SimpleGraph.Adj.reachable ha⟩

/-- The cube in sorting column `v` at level `k`. -/
def axisColumnCube (i : Fin 3) (v : Square) (k : ℤ) : Cube :=
  setCubeCoord (axisDefectSupport.axisFiberBase i v) i k

@[simp] theorem axisColumnCube_plane (i : Fin 3) (v : Square) (k : ℤ) :
    axisPlanePoint i (axisColumnCube i v k) = v := by
  fin_cases i <;> rfl

@[simp] theorem axisColumnCube_succ (i : Fin 3) (v : Square) (k : ℤ) :
    axisColumnCube i v (k + 1) = axisColumnCube i v k + TiltedIsing.unitVec i := by
  fin_cases i <;> simp [axisColumnCube, axisDefectSupport.axisFiberBase,
    setCubeCoord, TiltedIsing.unitVec]

/-- The column reached by a positive unit step transverse to the sorting axis. -/
def axisColumnNeighbor (i j : Fin 3) (v : Square) : Square :=
  axisPlanePoint i (axisColumnCube i v 0 + TiltedIsing.unitVec j)

theorem axisColumnCube_neighbor (i j : Fin 3) (hij : i ≠ j) (v : Square) (k : ℤ) :
    axisColumnCube i (axisColumnNeighbor i j v) k =
      axisColumnCube i v k + TiltedIsing.unitVec j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [axisColumnCube, axisColumnNeighbor, axisDefectSupport.axisFiberBase,
      setCubeCoord, axisPlanePoint, TiltedIsing.unitVec, Prod.add_def]

/-- The upward dot at the top of a graph column of height `m`. -/
def axisColumnDot (i : Fin 3) (v : Square) (m : ℤ) : OrientedReferenceFace :=
  ((axisColumnCube i v (m - 1), i), true)

/-- A wall face at level `k` on the transverse edge `(v,v+e_j)`.
The occupied-side label may be false. -/
def axisColumnWall (i j : Fin 3) (v : Square) (k : ℤ) (b : Bool) : OrientedReferenceFace :=
  ((axisColumnCube i v k, j), b)

/-- Graph-column characterization with the source's height convention. -/
def AxisHeightGraph (i : Fin 3) (σ : Cube → Bool) (h : Square → ℤ) : Prop :=
  ∀ v k, σ (axisColumnCube i v k) = decide (k < h v)

/-- Decreasing columns with the prescribed two ends have precisely this height graph. -/
theorem axisHeightGraph_of_antitone (i : Fin 3) (σ : Cube → Bool)
    (hσ : AntitoneIn i σ) (hends : HasFiberEnds i σ) :
    AxisHeightGraph i σ (fun v => charge (axisDefectSupport.axisFiber i σ v)) := by
  intro v k
  let b := axisDefectSupport.axisFiberBase i v
  let ω := fiber i σ b
  have hω : HasEnds ω := hends b
  have ha : Antitone ω := antitone_int_of_succ_le (by
    intro k
    have hk := hσ (setCubeCoord b i k)
    fin_cases i <;> simpa [ω, fiber, stepCube, cubeCoord, setCubeCoord] using hk)
  exact congrFun (sorted_unique ω hω ω hω ha rfl) k

/-- Every reference dot over a selected column belongs to the actual footprint. -/
theorem axisColumnDot_mem (i : Fin 3) (σ : Cube → Bool) (h : Square → ℤ)
    (hg : AxisHeightGraph i σ h) (N : Set Square) (v : Square) (hv : v ∈ N) :
    axisColumnDot i v (h v) ∈ axisReferenceFootprint i σ N := by
  have ht := hg v (h v - 1)
  have hf := hg v (h v)
  have he : axisColumnCube i v (h v - 1) + TiltedIsing.unitVec i =
      axisColumnCube i v (h v) := by rw [← axisColumnCube_succ]; congr 1; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change σ (axisColumnCube i v (h v - 1)) ≠
      σ (axisColumnCube i v (h v - 1) + TiltedIsing.unitVec i)
    rw [he, ht, hf]
    simp
  · change σ (axisColumnCube i v (h v - 1)) = true
    rw [ht]; simp
  · simpa [axisColumnDot] using hv
  · change axisPlanePoint i (axisColumnCube i v (h v - 1) + TiltedIsing.unitVec i) ∈ N
    simpa [he] using hv

/-- All wall levels between the two column tops occur, with their actual orientation. -/
theorem axisColumnWall_mem (i j : Fin 3) (hij : i ≠ j)
    (σ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (N : Set Square) (v : Square) (hv : v ∈ N)
    (hw : axisColumnNeighbor i j v ∈ N) (k : ℤ)
    (hk : min (h v) (h (axisColumnNeighbor i j v)) ≤ k ∧
      k < max (h v) (h (axisColumnNeighbor i j v))) :
    axisColumnWall i j v k (decide (k < h v)) ∈ axisReferenceFootprint i σ N := by
  have he := axisColumnCube_neighbor i j hij v k
  have ht := hg v k
  have hf := hg (axisColumnNeighbor i j v) k
  refine ⟨⟨?_, ht⟩, ?_, ?_⟩
  · change σ (axisColumnCube i v k) ≠
      σ (axisColumnCube i v k + TiltedIsing.unitVec j)
    rw [← he, ht, hf]
    by_cases hm : h v ≤ h (axisColumnNeighbor i j v)
    · have h₀ : h v ≤ k := by simpa [min_eq_left hm] using hk.1
      have h₁ : k < h (axisColumnNeighbor i j v) := by
        simpa [max_eq_right hm] using hk.2
      simp [not_lt.mpr h₀, h₁]
    · have h₀ : h (axisColumnNeighbor i j v) ≤ k := by
        simpa [min_eq_right (le_of_not_ge hm)] using hk.1
      have h₁ : k < h v := by simpa [max_eq_left (le_of_not_ge hm)] using hk.2
      simp [not_lt.mpr h₀, h₁]
  · simpa [axisColumnWall] using hv
  · change axisPlanePoint i (axisColumnCube i v k + TiltedIsing.unitVec j) ∈ N
    simpa [← he] using hw

/-- Consecutive wall levels share a physical edge. -/
theorem axisColumnWall_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (k : ℤ) (b b' : Bool) :
    TiltedIsing.PlaquetteAdj (axisColumnWall i j v k b).1
      (axisColumnWall i j v (k + 1) b').1 := by
  refine ⟨?_, axisColumnCube i v k, i, j, hij, Or.inr (Or.inl rfl), ?_⟩
  · intro he
    have hc := congrArg (fun q : Bond => cubeCoord q.1 i) he
    fin_cases i <;>
      simp [axisColumnWall, axisColumnCube, axisDefectSupport.axisFiberBase,
        setCubeCoord, cubeCoord] at hc
  · exact Or.inr (Or.inr (Or.inr (by simp [axisColumnWall])))

/-- A dot on the first column attaches to the wall immediately above it. -/
theorem axisColumnDot_wall_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (m : ℤ) (b : Bool) :
    TiltedIsing.PlaquetteAdj (axisColumnDot i v m).1
      (axisColumnWall i j v m b).1 := by
  refine ⟨?_, axisColumnCube i v (m - 1), i, j, hij, Or.inl rfl, ?_⟩
  · exact fun he => hij (congrArg Prod.snd he)
  · exact Or.inr (Or.inr (Or.inr (by
      change (axisColumnCube i v m, j) = _
      rw [← axisColumnCube_succ]; congr 2; omega)))

/-- A dot on the first column also attaches to the wall immediately below it. -/
theorem axisColumnDot_lowerWall_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (m : ℤ) (b : Bool) :
    TiltedIsing.PlaquetteAdj (axisColumnDot i v m).1
      (axisColumnWall i j v (m - 1) b).1 :=
  ⟨fun he => hij (congrArg Prod.snd he), axisColumnCube i v (m - 1), i, j,
    hij, Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- At the second column the wall below its dot shares the dot's edge. -/
theorem axisColumnWall_dot_neighbor_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (m : ℤ) (b : Bool) :
    TiltedIsing.PlaquetteAdj (axisColumnWall i j v (m - 1) b).1
      (axisColumnDot i (axisColumnNeighbor i j v) m).1 := by
  refine ⟨?_, axisColumnCube i v (m - 1), i, j, hij, Or.inr (Or.inl rfl), ?_⟩
  · exact fun he => hij ((congrArg Prod.snd he).symm)
  · exact Or.inr (Or.inr (Or.inl (by
      change (axisColumnCube i (axisColumnNeighbor i j v) (m - 1), i) = _
      rw [axisColumnCube_neighbor i j hij])))

/-- The wall above the second column's dot shares the dot's edge. -/
theorem axisColumnWall_dot_neighbor_upper_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (m : ℤ) (b : Bool) :
    TiltedIsing.PlaquetteAdj (axisColumnWall i j v m b).1
      (axisColumnDot i (axisColumnNeighbor i j v) m).1 := by
  refine ⟨?_, axisColumnCube i v (m - 1), i, j, hij, ?_, ?_⟩
  · exact fun he => hij ((congrArg Prod.snd he).symm)
  · exact Or.inr (Or.inr (Or.inr (by
      change (axisColumnCube i v m, j) = _
      rw [← axisColumnCube_succ]; congr 2; omega)))
  · exact Or.inr (Or.inr (Or.inl (by
      change (axisColumnCube i (axisColumnNeighbor i j v) (m - 1), i) = _
      rw [axisColumnCube_neighbor i j hij])))

/-- Equal-height neighboring dots share an edge, with a zero-length wall. -/
theorem axisColumnDot_neighbor_adj (i j : Fin 3) (hij : i ≠ j)
    (v : Square) (m : ℤ) :
    TiltedIsing.PlaquetteAdj (axisColumnDot i v m).1
      (axisColumnDot i (axisColumnNeighbor i j v) m).1 := by
  refine ⟨?_, axisColumnCube i v (m - 1), i, j, hij, Or.inl rfl, ?_⟩
  · intro he
    have hc := congrArg (fun q : Bond => axisPlanePoint i q.1) he
    fin_cases i <;> fin_cases j <;>
      simp [axisColumnDot, axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, axisPlanePoint, setCubeCoord, TiltedIsing.unitVec,
        Prod.add_def, Prod.ext_iff] at hc hij
  · exact Or.inr (Or.inr (Or.inl (by
      change (axisColumnCube i (axisColumnNeighbor i j v) (m - 1), i) = _
      rw [axisColumnCube_neighbor i j hij])))

/-- An interval of actual wall faces is a path inside the same footprint. -/
theorem axisColumnWall_interval (i j : Fin 3) (hij : i ≠ j)
    (P : Set OrientedReferenceFace) (v : Square) (b : ℤ → Bool)
    (a c : ℤ) (hac : a ≤ c)
    (hm : ∀ k, a ≤ k → k ≤ c → axisColumnWall i j v k (b k) ∈ P) :
    PatchFaceReach P (axisColumnWall i j v a (b a)) (axisColumnWall i j v c (b c)) := by
  have aux : ∀ m : ℕ, a + m ≤ c →
      PatchFaceReach P (axisColumnWall i j v a (b a))
        (axisColumnWall i j v (a + m) (b (a + m))) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using PatchFaceReach.refl (hm a le_rfl hac)
    | succ m ih =>
      intro hmc
      have he : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by omega
      rw [he]
      exact (ih (by omega)).trans (PatchFaceReach.of_adj
        (hm (a + m) (by omega) (by omega))
        (hm (a + m + 1) (by omega) (by omega))
        (axisColumnWall_adj i j hij v (a + m) _ _))
  have he : a + ((c - a).toNat : ℤ) = c := by omega
  simpa only [he] using aux (c - a).toNat (by omega)

/-- The complete wall joins neighboring reference dots inside the actual
footprint, for both height orders and also when the wall has length zero
(§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem axisReferenceFootprint_neighborDots (i j : Fin 3) (hij : i ≠ j)
    (σ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (N : Set Square) (v : Square) (hv : v ∈ N)
    (hw : axisColumnNeighbor i j v ∈ N) :
    PatchFaceReach (axisReferenceFootprint i σ N)
      (axisColumnDot i v (h v))
      (axisColumnDot i (axisColumnNeighbor i j v) (h (axisColumnNeighbor i j v))) := by
  have hd := axisColumnDot_mem i σ h hg N v hv
  have hd' := axisColumnDot_mem i σ h hg N (axisColumnNeighbor i j v) hw
  rcases lt_trichotomy (h v) (h (axisColumnNeighbor i j v)) with hl | he | hl
  · have hm := fun (k : ℤ) (hk : h v ≤ k) (hk' : k ≤ h (axisColumnNeighbor i j v) - 1) => axisColumnWall_mem i j hij σ h hg N v hv hw k
      (show min (h v) (h (axisColumnNeighbor i j v)) ≤ k ∧
        k < max (h v) (h (axisColumnNeighbor i j v)) from by
        rw [min_eq_left hl.le, max_eq_right hl.le]; omega)
    exact (PatchFaceReach.of_adj hd (hm (h v) le_rfl (by omega))
      (axisColumnDot_wall_adj i j hij v (h v) _)).trans
      ((axisColumnWall_interval i j hij _ v (fun k => decide (k < h v))
        (h v) (h (axisColumnNeighbor i j v) - 1) (by omega) hm).trans
        (PatchFaceReach.of_adj (hm _ (by omega) le_rfl) hd'
          (axisColumnWall_dot_neighbor_adj i j hij v _ _)))
  · rw [← he] at hd' ⊢
    exact PatchFaceReach.of_adj hd hd' (axisColumnDot_neighbor_adj i j hij v _)
  · have hm := fun (k : ℤ) (hk : h (axisColumnNeighbor i j v) ≤ k) (hk' : k ≤ h v - 1) => axisColumnWall_mem i j hij σ h hg N v hv hw k
      (show min (h v) (h (axisColumnNeighbor i j v)) ≤ k ∧
        k < max (h v) (h (axisColumnNeighbor i j v)) from by
        rw [min_eq_right hl.le, max_eq_left hl.le]; omega)
    exact (PatchFaceReach.of_adj hd (hm (h v - 1) (by omega) le_rfl)
      (axisColumnDot_lowerWall_adj i j hij v (h v) _)).trans
      ((axisColumnWall_interval i j hij _ v (fun k => decide (k < h v))
        (h (axisColumnNeighbor i j v)) (h v - 1) (by omega) hm).symm.trans
        (PatchFaceReach.of_adj (hm _ le_rfl (by omega)) hd'
          (axisColumnWall_dot_neighbor_upper_adj i j hij v _ _)))

end TiltedIsing.Impl.Interface
