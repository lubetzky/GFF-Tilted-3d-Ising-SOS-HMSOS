-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation

import Mathlib.Tactic

/-!
# Diagonal-projection geometry for copying contour clusters between cylinders

The lifting step of `prop:ising-admissible-perturbation` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]) uses three elementary facts about the diagonal projection `Υ` of unit faces and
cubes to the triangles of the honeycomb:

* two edge-adjacent unit faces project to lozenges which share a triangle or contain two
  adjacent triangles (the shared edge projects to a side of both lozenges);
* the projection of a unit cube is a hexagon of six triangles, consecutive ones adjacent;
* the diagonal line through a generic point of a hexagon triangle crosses, from the cube upwards,
  a periodic sequence of faces all of whose projections contain that triangle ("Every generic diagonal ray from a filled cube crosses its boundary
  before reaching the zero end",
  the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

noncomputable section

theorem mem_projectedPlaquetteTriangles_iff (b : Bond) (v : HexVertex) :
    v ∈ projectedPlaquetteTriangles b ↔
      v = (plaquetteEdge b.1 b.2).1 ∨ v = (plaquetteEdge b.1 b.2).2 := by
  simp [projectedPlaquetteTriangles]

theorem diagProj_add' (x y : Cube) : diagProj (x + y) = diagProj x + diagProj y := by
  simp only [diagProj, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  congr 1 <;> ring

theorem diagProj_diagonal (K : ℤ) : diagProj (K • ((1, 1, 1) : Cube)) = 0 := by
  simp [diagProj]

theorem translateHex_zero' (v : HexVertex) : translateHex 0 v = v := by
  rcases v with ⟨p, b⟩
  simp [translateHex]

/-- Membership of a triangle in the projection of a translated face. -/
theorem mem_projectedPlaquetteTriangles_translate (t : Cube) (b : Bond) (v : HexVertex) :
    v ∈ projectedPlaquetteTriangles (interfaceTranslateBond t b) ↔
      ∃ u ∈ projectedPlaquetteTriangles b, v = translateHex (diagProj t) u := by
  have h := congrArg (fun s : Set HexVertex => v ∈ s)
    (projectedPlaquetteTriangles_translateBond t b)
  simpa [interfaceTranslateHexSet] using h

/-- Projections are unchanged by a vertical translation. -/
theorem projectedPlaquetteTriangles_vertical (t : Cube) (ht : diagProj t = 0) (b : Bond) :
    projectedPlaquetteTriangles (interfaceTranslateBond t b) = projectedPlaquetteTriangles b := by
  ext v
  rw [mem_projectedPlaquetteTriangles_translate, ht]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [translateHex_zero']
  · intro hv
    exact ⟨v, hv, (translateHex_zero' v).symm⟩

/-- Translation invariance of honeycomb adjacency. -/
theorem honeycomb_adj_translateHex (t : HexCoord) {u v : HexVertex}
    (h : honeycomb.Adj u v) : honeycomb.Adj (translateHex t u) (translateHex t v) := by
  rcases u with ⟨p, b⟩
  cases b
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff p v).mp h
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨i, ?_⟩
    fin_cases i <;> ext <;>
      simp [translateHex, blackVertex, whiteVertex, honeycombWhiteNeighborCoord] <;> omega
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p v).mp h
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨i, ?_⟩
    fin_cases i <;> ext <;>
      simp [translateHex, blackVertex, whiteVertex, honeycombNeighborCoord] <;> omega

/-- Cubic plaquette adjacency is invariant under translations. -/
theorem plaquetteAdj_interfaceTranslate (t : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (interfaceTranslateBond t b) (interfaceTranslateBond t b') :=
  interfacePlaquetteAdj_translate t h

/-- **Touching lemma.** Edge-adjacent unit faces project to lozenges that share a triangle or
contain two adjacent triangles. -/
theorem plaquetteAdj_projection_touch {b b' : Bond} (h : TiltedIsing.PlaquetteAdj b b') :
    ∃ u ∈ projectedPlaquetteTriangles b, ∃ u' ∈ projectedPlaquetteTriangles b',
      u = u' ∨ honeycomb.Adj u u' := by
  obtain ⟨-, c, i, j, hij, hb, hb'⟩ := h
  obtain ⟨Ta, Tb, hab, hface⟩ : ∃ Ta Tb : HexVertex, honeycomb.Adj Ta Tb ∧
      ∀ f : Bond, (f = (c, i) ∨ f = (c, j) ∨ f = (c + TiltedIsing.unitVec j, i) ∨
        f = (c + TiltedIsing.unitVec i, j)) →
        Ta ∈ projectedPlaquetteTriangles f ∨ Tb ∈ projectedPlaquetteTriangles f := by
    rcases c with ⟨x, y, z⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨blackVertex (x - z, y - z), whiteVertex (x - z, y - z), ?_, ?_⟩
      · rw [honeycomb_adj_black_iff]; exact ⟨2, rfl⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
    · refine ⟨whiteVertex (x - z, y - z - 1), blackVertex (x - z - 1, y - z - 1), ?_, ?_⟩
      · rw [honeycomb_adj_white_iff]
        exact ⟨1, by simp [honeycombWhiteNeighborCoord, blackVertex]⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
    · refine ⟨blackVertex (x - z, y - z), whiteVertex (x - z, y - z), ?_, ?_⟩
      · rw [honeycomb_adj_black_iff]; exact ⟨2, rfl⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
    · refine ⟨blackVertex (x - z - 1, y - z), whiteVertex (x - z - 1, y - z - 1), ?_, ?_⟩
      · rw [honeycomb_adj_black_iff]
        exact ⟨0, by simp [honeycombNeighborCoord, whiteVertex]⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
    · refine ⟨whiteVertex (x - z, y - z - 1), blackVertex (x - z - 1, y - z - 1), ?_, ?_⟩
      · rw [honeycomb_adj_white_iff]
        exact ⟨1, by simp [honeycombWhiteNeighborCoord, blackVertex]⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
    · refine ⟨blackVertex (x - z - 1, y - z), whiteVertex (x - z - 1, y - z - 1), ?_, ?_⟩
      · rw [honeycomb_adj_black_iff]
        exact ⟨0, by simp [honeycombNeighborCoord, whiteVertex]⟩
      · rintro f (rfl | rfl | rfl | rfl) <;>
          simp [mem_projectedPlaquetteTriangles_iff, plaquetteEdge, diagProj,
            TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega
  rcases hface b hb with ha | ha <;> rcases hface b' hb' with ha' | ha'
  · exact ⟨Ta, ha, Ta, ha', Or.inl rfl⟩
  · exact ⟨Ta, ha, Tb, ha', Or.inr hab⟩
  · exact ⟨Tb, ha, Ta, ha', Or.inr hab.symm⟩
  · exact ⟨Tb, ha, Tb, ha', Or.inl rfl⟩

/-! ### The hexagon of a unit cube -/

/-- The six triangles of the projected hexagon of the unit cube `c`, in cyclic order. -/
def hexTri (c : Cube) : Fin 6 → HexVertex :=
  ![blackVertex (diagProj c), whiteVertex (diagProj c), blackVertex (diagProj c - (1, 0)),
    whiteVertex (diagProj c - (1, 1)), blackVertex (diagProj c - (1, 1)),
    whiteVertex (diagProj c - (0, 1))]

/-- The order in which the diagonal line through the `k`-th hexagon triangle leaves a cube. -/
def hexLineDir : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0], ![2, 0, 1], ![0, 2, 1]]

theorem hexTri_adj (c : Cube) (k : Fin 6) : honeycomb.Adj (hexTri c k) (hexTri c (k + 1)) := by
  rcases c with ⟨x, y, z⟩
  fin_cases k
  · show honeycomb.Adj (blackVertex _) _
    rw [honeycomb_adj_black_iff]
    exact ⟨2, by simp [hexTri, honeycombNeighborCoord, diagProj]⟩
  · show honeycomb.Adj (whiteVertex _) _
    rw [honeycomb_adj_white_iff]
    exact ⟨1, by simp [hexTri, honeycombWhiteNeighborCoord, diagProj]⟩
  · show honeycomb.Adj (blackVertex _) _
    rw [honeycomb_adj_black_iff]
    exact ⟨0, by simp [hexTri, honeycombNeighborCoord, diagProj]⟩
  · show honeycomb.Adj (whiteVertex _) _
    rw [honeycomb_adj_white_iff]
    exact ⟨2, by simp [hexTri, honeycombWhiteNeighborCoord, diagProj]⟩
  · show honeycomb.Adj (blackVertex _) _
    rw [honeycomb_adj_black_iff]
    exact ⟨1, by simp [hexTri, honeycombNeighborCoord, diagProj]⟩
  · show honeycomb.Adj (whiteVertex _) _
    rw [honeycomb_adj_white_iff]
    exact ⟨0, by simp [hexTri, honeycombWhiteNeighborCoord, diagProj]⟩

theorem hexTri_translate (c t : Cube) (k : Fin 6) :
    hexTri (c + t) k = translateHex (diagProj t) (hexTri c k) := by
  rcases c with ⟨x, y, z⟩
  rcases t with ⟨a, b, d⟩
  fin_cases k <;>
    simp [hexTri, diagProj, translateHex, blackVertex, whiteVertex] <;> constructor <;> ring

theorem hexTri_vertical (c t : Cube) (ht : diagProj t = 0) (k : Fin 6) :
    hexTri (c + t) k = hexTri c k := by
  rw [hexTri_translate, ht, translateHex_zero']

/-- The faces crossed by the diagonal line through the `k`-th hexagon triangle of `c`. -/
theorem hexTri_line (c : Cube) (k : Fin 6) :
    hexTri c k ∈ projectedPlaquetteTriangles (c, hexLineDir k 0) ∧
    hexTri c k ∈ projectedPlaquetteTriangles
      (c + TiltedIsing.unitVec (hexLineDir k 0), hexLineDir k 1) ∧
    hexTri c k ∈ projectedPlaquetteTriangles
      (c + TiltedIsing.unitVec (hexLineDir k 0) + TiltedIsing.unitVec (hexLineDir k 1),
        hexLineDir k 2) := by
  rcases c with ⟨x, y, z⟩
  fin_cases k <;>
    simp [mem_projectedPlaquetteTriangles_iff, hexTri, hexLineDir, plaquetteEdge, diagProj,
      TiltedIsing.unitVec, blackVertex, whiteVertex] <;> omega

theorem hexLineDir_sum (k : Fin 6) :
    TiltedIsing.unitVec (hexLineDir k 0) + TiltedIsing.unitVec (hexLineDir k 1) +
      TiltedIsing.unitVec (hexLineDir k 2) = (1, 1, 1) := by
  fin_cases k <;> simp [hexLineDir, TiltedIsing.unitVec]

/-- A face projects into the hexagon of its lower cube. -/
theorem face_mem_hexTri (c : Cube) (i : Fin 3) (v : HexVertex)
    (hv : v ∈ projectedPlaquetteTriangles (c, i)) : ∃ k, v = hexTri c k := by
  rw [mem_projectedPlaquetteTriangles_iff] at hv
  rcases c with ⟨x, y, z⟩
  fin_cases i <;> rcases hv with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩

/-- A face projects into the hexagon of its upper cube. -/
theorem face_mem_hexTri_succ (c : Cube) (i : Fin 3) (v : HexVertex)
    (hv : v ∈ projectedPlaquetteTriangles (c, i)) :
    ∃ k, v = hexTri (c + TiltedIsing.unitVec i) k := by
  rw [mem_projectedPlaquetteTriangles_iff] at hv
  rcases c with ⟨x, y, z⟩
  fin_cases i <;> rcases hv with rfl | rfl
  · exact ⟨2, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, blackVertex] <;> omega⟩
  · exact ⟨3, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, whiteVertex]; omega⟩
  · exact ⟨4, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, blackVertex]; omega⟩
  · exact ⟨5, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, whiteVertex] <;> omega⟩
  · exact ⟨0, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, blackVertex]; omega⟩
  · exact ⟨1, by
      simp [hexTri, plaquetteEdge, diagProj, TiltedIsing.unitVec, whiteVertex]; omega⟩

/-- A set closed under passing to adjacent triangles of a larger set contains the whole hexagon
as soon as it contains one triangle and the larger set contains all of them. -/
theorem hexTri_all_mem_of_one {W Lift : Set HexVertex}
    (hcomp : ∀ v w, v ∈ W → w ∈ Lift → honeycomb.Adj v w → w ∈ W)
    (c : Cube) (hLift : ∀ k, hexTri c k ∈ Lift) {k₀ : Fin 6} (hk₀ : hexTri c k₀ ∈ W) :
    ∀ k, hexTri c k ∈ W := by
  have hstep : ∀ m : ℕ, hexTri c ((fun x : Fin 6 => x + 1)^[m] k₀) ∈ W := by
    intro m
    induction m with
    | zero => simpa using hk₀
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hcomp _ _ ih (hLift _) (hexTri_adj c _)
  have hreach : ∀ k₀ k : Fin 6, ∃ m : Fin 6, (fun x : Fin 6 => x + 1)^[m.val] k₀ = k := by
    decide
  intro k
  obtain ⟨m, hm⟩ := hreach k₀ k
  rw [← hm]
  exact hstep _

/-! ### Diagonal lines -/

/-- The cube path along the diagonal line through the `k`-th hexagon triangle of `c`. -/
def hexLinePath (c : Cube) (k : Fin 6) : ℕ → Cube
  | 0 => c
  | m + 1 => hexLinePath c k m +
      TiltedIsing.unitVec (hexLineDir k ⟨m % 3, Nat.mod_lt _ (by norm_num)⟩)

/-- The partial step inside one period of the diagonal line. -/
def hexLinePartial (k : Fin 6) (r : ℕ) : Cube :=
  if r = 0 then 0
  else if r = 1 then TiltedIsing.unitVec (hexLineDir k 0)
  else TiltedIsing.unitVec (hexLineDir k 0) + TiltedIsing.unitVec (hexLineDir k 1)

theorem hexLinePath_eq (c : Cube) (k : Fin 6) (m : ℕ) :
    hexLinePath c k m = c + ((m / 3 : ℕ) : ℤ) • ((1, 1, 1) : Cube) + hexLinePartial k (m % 3) := by
  induction m with
  | zero => simp [hexLinePath, hexLinePartial]
  | succ m ih =>
      rw [hexLinePath, ih]
      have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hdiv := Nat.div_add_mod m 3
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
      · have h1 : (m + 1) % 3 = 1 := by omega
        have h2 : (m + 1) / 3 = m / 3 := by omega
        have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext h
        rw [hfin, h1, h2, h]
        simp [hexLinePartial]
      · have h1 : (m + 1) % 3 = 2 := by omega
        have h2 : (m + 1) / 3 = m / 3 := by omega
        have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := Fin.ext h
        rw [hfin, h1, h2, h]
        simp [hexLinePartial, add_assoc]
      · have h1 : (m + 1) % 3 = 0 := by omega
        have h2 : (m + 1) / 3 = m / 3 + 1 := by omega
        have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := Fin.ext h
        rw [hfin, h1, h2, h]
        have hsum := hexLineDir_sum k
        simp only [hexLinePartial, if_true, show (2 : ℕ) ≠ 0 by norm_num,
          show (2 : ℕ) ≠ 1 by norm_num, if_false]
        rw [add_assoc, add_assoc, hsum]
        push_cast
        rw [add_smul, one_smul]
        abel

/-- Every face crossed by the diagonal line contains the chosen hexagon triangle. -/
theorem hexLinePath_face (c : Cube) (k : Fin 6) (m : ℕ) :
    hexTri c k ∈ projectedPlaquetteTriangles
      (hexLinePath c k m, hexLineDir k ⟨m % 3, Nat.mod_lt _ (by norm_num)⟩) := by
  rw [hexLinePath_eq]
  have hvert : diagProj (((m / 3 : ℕ) : ℤ) • ((1, 1, 1) : Cube)) = 0 := diagProj_diagonal _
  have hface : ∀ (b : Bond), hexTri c k ∈ projectedPlaquetteTriangles b →
      hexTri c k ∈ projectedPlaquetteTriangles
        (interfaceTranslateBond (((m / 3 : ℕ) : ℤ) • ((1, 1, 1) : Cube)) b) := by
    intro b hb
    rwa [projectedPlaquetteTriangles_vertical _ hvert]
  have hline := hexTri_line c k
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext h
    rw [hfin, h]
    have := hface _ hline.1
    simpa [interfaceTranslateBond, hexLinePartial, add_comm] using this
  · have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := Fin.ext h
    rw [hfin, h]
    have := hface _ hline.2.1
    simpa [interfaceTranslateBond, hexLinePartial, add_comm, add_left_comm, add_assoc] using this
  · have hfin : (⟨m % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := Fin.ext h
    rw [hfin, h]
    have := hface _ hline.2.2
    simpa [interfaceTranslateBond, hexLinePartial, add_comm, add_left_comm, add_assoc] using this

theorem hexLinePath_three_mul (c : Cube) (k : Fin 6) (K : ℕ) :
    hexLinePath c k (3 * K) = c + (K : ℤ) • ((1, 1, 1) : Cube) := by
  rw [hexLinePath_eq]
  have h1 : 3 * K / 3 = K := by omega
  have h2 : 3 * K % 3 = 0 := by omega
  rw [h1, h2]
  simp [hexLinePartial]

/-- Bounds for a linear height with nonnegative unit increments along the diagonal line. -/
theorem hexLinePath_height_bounds (ℓ : Cube →+ ℝ)
    (hpos : ∀ j, 0 ≤ ℓ (TiltedIsing.unitVec j)) (hdiag : ℓ ((1, 1, 1) : Cube) = 1)
    (c : Cube) (k : Fin 6) (m : ℕ) :
    ℓ c + ((m / 3 : ℕ) : ℝ) ≤ ℓ (hexLinePath c k m) ∧
      ℓ (hexLinePath c k m) ≤ ℓ c + ((m / 3 : ℕ) : ℝ) + 1 := by
  rw [hexLinePath_eq, map_add, map_add, map_zsmul, hdiag]
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]
  have hpart : 0 ≤ ℓ (hexLinePartial k (m % 3)) ∧ ℓ (hexLinePartial k (m % 3)) ≤ 1 := by
    have hsum := congrArg ℓ (hexLineDir_sum k)
    rw [map_add, map_add, hdiag] at hsum
    have h0 := hpos (hexLineDir k 0)
    have h1 := hpos (hexLineDir k 1)
    have h2 := hpos (hexLineDir k 2)
    unfold hexLinePartial
    split_ifs
    · simp
    · constructor <;> linarith
    · rw [map_add]
      constructor <;> linarith
  constructor <;> linarith [hpart.1, hpart.2]

/-- Discrete intermediate value property for Boolean sequences. -/
theorem bool_seq_exists_change (f : ℕ → Bool) (N : ℕ) (h : f 0 ≠ f N) :
    ∃ m < N, f m ≠ f (m + 1) := by
  induction N with
  | zero => exact (h rfl).elim
  | succ N ih =>
      by_cases hN : f N = f (N + 1)
      · obtain ⟨m, hm, hfm⟩ := ih (by rwa [hN])
        exact ⟨m, by omega, hfm⟩
      · exact ⟨N, by omega, hN⟩

/-- **Upward diagonal line.** If `f` is true at `c` and false `K` diagonal steps above, the
diagonal line through the `k`-th hexagon triangle of `c` crosses a disagreement face of `f`
whose projection contains that triangle, at height at least that of `c`. -/
theorem hexLine_up_disagreement (f : Cube → Bool) (c : Cube) (k : Fin 6) (K : ℕ)
    (hc : f c = true) (hK : f (c + (K : ℤ) • ((1, 1, 1) : Cube)) = false) :
    ∃ m : ℕ, ∃ j : Fin 3,
      f (hexLinePath c k m) ≠ f (hexLinePath c k m + TiltedIsing.unitVec j) ∧
      hexTri c k ∈ projectedPlaquetteTriangles (hexLinePath c k m, j) := by
  have hchange := bool_seq_exists_change (fun m => f (hexLinePath c k m)) (3 * K) (by
    show f (hexLinePath c k 0) ≠ f (hexLinePath c k (3 * K))
    rw [hexLinePath_three_mul, hK]
    simp [hexLinePath, hc])
  obtain ⟨m, -, hm⟩ := hchange
  exact ⟨m, _, hm, hexLinePath_face c k m⟩

/-- Height bound in the upward line lemma. -/
theorem hexLinePath_height_ge (ℓ : Cube →+ ℝ)
    (hpos : ∀ j, 0 ≤ ℓ (TiltedIsing.unitVec j)) (hdiag : ℓ ((1, 1, 1) : Cube) = 1)
    (c : Cube) (k : Fin 6) (m : ℕ) : ℓ c ≤ ℓ (hexLinePath c k m) := by
  have := (hexLinePath_height_bounds ℓ hpos hdiag c k m).1
  have hnn : (0 : ℝ) ≤ ((m / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Downward diagonal line.** If `f` is false `K` diagonal steps below `c` and true at `c`,
the line through the `k`-th triangle crosses a disagreement face of `f` containing it, at height
at most that of `c`. -/
theorem hexLine_down_disagreement (f : Cube → Bool) (ℓ : Cube →+ ℝ)
    (hpos : ∀ j, 0 ≤ ℓ (TiltedIsing.unitVec j)) (hdiag : ℓ ((1, 1, 1) : Cube) = 1)
    (c : Cube) (k : Fin 6) (K : ℕ)
    (hc : f c = true) (hK : f (c - (K : ℤ) • ((1, 1, 1) : Cube)) = false) :
    ∃ b : Bond, f b.1 ≠ f (b.1 + TiltedIsing.unitVec b.2) ∧
      hexTri c k ∈ projectedPlaquetteTriangles b ∧ ℓ b.1 ≤ ℓ c := by
  let s := c - (K : ℤ) • ((1, 1, 1) : Cube)
  have hs : s + (K : ℤ) • ((1, 1, 1) : Cube) = c := by simp [s]
  have hsk : hexTri s k = hexTri c k := by
    have := hexTri_vertical s ((K : ℤ) • ((1, 1, 1) : Cube)) (diagProj_diagonal _) k
    rw [hs] at this
    exact this.symm
  have hchange := bool_seq_exists_change (fun m => f (hexLinePath s k m)) (3 * K) (by
    show f (hexLinePath s k 0) ≠ f (hexLinePath s k (3 * K))
    rw [hexLinePath_three_mul, hs, hc]
    change f (c - (K : ℤ) • ((1, 1, 1) : Cube)) ≠ true
    rw [hK]
    decide)
  obtain ⟨m, hmK, hm⟩ := hchange
  refine ⟨(hexLinePath s k m, hexLineDir k ⟨m % 3, Nat.mod_lt _ (by norm_num)⟩), ?_, ?_, ?_⟩
  · simpa [hexLinePath] using hm
  · rw [← hsk]
    exact hexLinePath_face s k m
  · have hb := (hexLinePath_height_bounds ℓ hpos hdiag s k m).2
    have hq : m / 3 + 1 ≤ K := by omega
    have hq' : ((m / 3 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hq
    have hsℓ : ℓ s = ℓ c - (K : ℝ) := by
      show ℓ (c - (K : ℤ) • ((1, 1, 1) : Cube)) = _
      rw [map_sub, map_zsmul, hdiag, zsmul_eq_mul, mul_one, Int.cast_natCast]
    change ℓ (hexLinePath s k m) ≤ ℓ c
    linarith

end
end TiltedIsing.Impl.Ising

end
