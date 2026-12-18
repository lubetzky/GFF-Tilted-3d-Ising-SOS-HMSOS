-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryClasses

/-!
# The support grid

§3.1.2 [`sec:fattening`] encodes elementary triangles in parallelogram cells along the two
lattice directions. A triangle is assigned to the cell containing its integer
anchor, so triangles on cell boundaries have a unique owner. The cells themselves
contain exactly `2 n²` elementary triangles, with both colors of the honeycomb.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The cell owning a triangle, for a grid of positive integral side length, §3.1.2 [`sec:fattening`]. Its half-open boundary convention partitions the elementary triangles. -/
def supportCell (n : ℕ+) (v : HexVertex) : HexCoord :=
  (v.1.1 / (n : ℤ), v.1.2 / (n : ℤ))

/-- All elementary triangles of one grid cell, §3.1.2 [`sec:fattening`]. -/
def cellTriangles (n : ℕ+) (p : HexCoord) : Finset HexVertex :=
  ((Finset.Ico (p.1 * (n : ℤ)) ((p.1 + 1) * (n : ℤ))) ×ˢ
    (Finset.Ico (p.2 * (n : ℤ)) ((p.2 + 1) * (n : ℤ)))) ×ˢ Finset.univ

/-- The integer grid has exactly `2 n²` triangles per cell, §3.1.2 [`sec:fattening`]. -/
@[simp] theorem card_cellTriangles (n : ℕ+) (p : HexCoord) :
    (cellTriangles n p).card = 2 * (n : ℕ) ^ 2 := by
  have h₁ : (p.1 + 1) * (n : ℤ) - p.1 * (n : ℤ) = (n : ℤ) := by ring
  have h₂ : (p.2 + 1) * (n : ℤ) - p.2 * (n : ℤ) = (n : ℤ) := by ring
  simp only [cellTriangles, Finset.card_product, Int.card_Ico, h₁, h₂,
    Int.toNat_natCast, Finset.card_univ, Fintype.card_bool]
  ring

/-- Integer division implements precisely the half-open cell convention. -/
@[simp] theorem mem_cellTriangles (n : ℕ+) (p : HexCoord) (v : HexVertex) :
    v ∈ cellTriangles n p ↔ supportCell n v = p := by
  have hn : (0 : ℤ) < n := by exact_mod_cast n.pos
  rcases p with ⟨px, py⟩
  simp only [cellTriangles, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
    and_true, supportCell, Prod.mk.injEq, Int.ediv_eq_iff_of_pos hn, add_mul, one_mul]

/-- The support consists of the actual elementary triangles of the lozenges, §3.1.2 [`sec:fattening`]. This uses the two endpoints of the existing honeycomb edge carrier. -/
def triangleSupport (T : Finset (HexVertex × HexVertex)) : Finset HexVertex :=
  T.biUnion fun e => {e.1, e.2}

/-- At most two elementary triangles are contributed by each lozenge. -/
theorem card_triangleSupport_le (T : Finset (HexVertex × HexVertex)) :
    (triangleSupport T).card ≤ 2 * T.card := by
  calc
    _ ≤ ∑ e ∈ T, ({e.1, e.2} : Finset HexVertex).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ T, 2 := Finset.sum_le_sum fun e _ => Finset.card_le_two
    _ = _ := by simp [mul_comm]

/-- The cells used by a finite triangle support, §3.1.2 [`sec:fattening`]. -/
def supportCells (n : ℕ+) (V : Finset HexVertex) : Finset HexCoord :=
  V.image (supportCell n)

/-- All triangles in cells meeting a given support, §3.1.2 [`sec:fattening`]. -/
def gridCover (n : ℕ+) (V : Finset HexVertex) : Finset HexVertex :=
  (supportCells n V).biUnion (cellTriangles n)

/-- Every supported triangle belongs to its unique recorded cell. -/
theorem subset_gridCover (n : ℕ+) (V : Finset HexVertex) : V ⊆ gridCover n V := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨supportCell n v,
    Finset.mem_image.mpr ⟨v, hv, rfl⟩, (mem_cellTriangles n _ v).mpr rfl⟩

/-- Recording the cells meeting a remainder uses no more cells than its triangles. -/
theorem card_supportCells_le (n : ℕ+) (V : Finset HexVertex) :
    (supportCells n V).card ≤ V.card := Finset.card_image_le

/-- A grid cover of `q` occupied cells contains at most `2 n² q` triangles. -/
theorem card_gridCover_le (n : ℕ+) (V : Finset HexVertex) :
    (gridCover n V).card ≤ 2 * (n : ℕ) ^ 2 * (supportCells n V).card := by
  calc
    _ ≤ ∑ p ∈ supportCells n V, (cellTriangles n p).card := Finset.card_biUnion_le
    _ = _ := by simp [mul_comm]

/-- The cells meeting a remainder of lozenges contain at most `4 n²` times its
number of tiles in elementary triangles, §3.1.2 [`sec:fattening`]. No overlap condition is needed. -/
theorem remainder_gridCover_le (n : ℕ+) (T₀ : Finset (HexVertex × HexVertex)) :
    (gridCover n (triangleSupport T₀)).card ≤ 4 * (n : ℕ) ^ 2 * T₀.card := by
  calc
    _ ≤ 2 * (n : ℕ) ^ 2 * (supportCells n (triangleSupport T₀)).card :=
      card_gridCover_le n _
    _ ≤ 2 * (n : ℕ) ^ 2 * (2 * T₀.card) :=
      Nat.mul_le_mul_left _ ((card_supportCells_le n _).trans (card_triangleSupport_le T₀))
    _ = _ := by ring

/-- The remainder contribution to the fine-support budget of §3.1.2 [`sec:fattening`].
The positive integral grid side is `n = floor(l)` in that argument. -/
theorem remainder_gridCover_bound (n : ℕ+) (T₀ : Finset (HexVertex × HexVertex))
    {δ s l : ℝ} (hn : (n : ℝ) ≤ l) (_hδ : 0 ≤ δ) (_hs : 0 ≤ s)
    (hrem : (T₀.card : ℝ) ≤ δ * s) :
    ((gridCover n (triangleSupport T₀)).card : ℝ) ≤ 4 * δ * l ^ 2 * s := by
  have hnat : ((gridCover n (triangleSupport T₀)).card : ℝ) ≤
      4 * (n : ℝ) ^ 2 * (T₀.card : ℝ) := by exact_mod_cast remainder_gridCover_le n T₀
  have hnonneg : 0 ≤ (n : ℝ) := by positivity
  calc
    _ ≤ 4 * (n : ℝ) ^ 2 * (T₀.card : ℝ) := hnat
    _ ≤ 4 * l ^ 2 * (δ * s) := by gcongr
    _ = _ := by ring

/-- Full, empty, and mixed labels for the grid-cell data in §3.1.2 [`sec:fattening`].
The values `1`, `0`, and `2` mean full, empty, and mixed, respectively. -/
def supportCellLabel (n : ℕ+) (V : Finset HexVertex) (p : HexCoord) : Fin 3 :=
  if cellTriangles n p ⊆ V then 1 else
    if Disjoint (cellTriangles n p) V then 0 else 2

/-- Decoding a full cell requires no triangle-level information. -/
theorem supportCellLabel_full (n : ℕ+) (V : Finset HexVertex) (p : HexCoord) :
    supportCellLabel n V p = 1 ↔ cellTriangles n p ⊆ V := by
  simp only [supportCellLabel]
  split_ifs <;> simp_all

/-- A supported triangle in a non-full cell is in a mixed cell. -/
theorem supportCellLabel_mixed (n : ℕ+) (V : Finset HexVertex) {v : HexVertex}
    (hv : v ∈ V) (hfull : supportCellLabel n V (supportCell n v) ≠ 1) :
    supportCellLabel n V (supportCell n v) = 2 := by
  have hnfull := (supportCellLabel_full n V _).not.mp hfull
  have hndis : ¬ Disjoint (cellTriangles n (supportCell n v)) V := by
    intro h
    exact Finset.disjoint_left.mp h ((mem_cellTriangles n _ v).mpr rfl) hv
  simp only [supportCellLabel, ite_eq_right hnfull, ite_eq_right hndis]

/-- Supports on a recorded animal `P`, whose mixed cells are all in the fine
information set `B`, §3.1.2 [`sec:fattening`]. This carrier does not assume a geometric or
counting estimate for `P` or `B`; those are separate proof obligations. -/
def GridSupported (n : ℕ+) (P : Finset HexCoord) (B : Finset HexVertex) :=
  {V : Finset HexVertex // V ⊆ P.biUnion (cellTriangles n) ∧
    ∀ p ∈ P, supportCellLabel n V p = 2 → cellTriangles n p ⊆ B}

/-- The literal support code from §3.1.2 [`sec:fattening`]: a ternary label for every
recorded cell and a membership bit for every triangle requiring fine information. -/
def supportEncoding (n : ℕ+) (P : Finset HexCoord) (B : Finset HexVertex)
    (V : GridSupported n P B) : (↥P → Fin 3) × (↥B → Bool) :=
  (fun p => supportCellLabel n V.val p.val, fun v => decide (v.val ∈ V.val))

/-- The recorded cell labels and fine membership determine the entire support,
§3.1.2 [`sec:fattening`]. This is the injectivity part of the encoding, not its geometric budget. -/
theorem supportEncoding_injective (n : ℕ+) (P : Finset HexCoord) (B : Finset HexVertex) :
    Function.Injective (supportEncoding n P B) := by
  have hdecode : ∀ V W : GridSupported n P B,
      supportEncoding n P B V = supportEncoding n P B W → V.val ⊆ W.val := by
    intro V W hcode v hv
    have hp : supportCell n v ∈ P := by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (V.property.1 hv)
      have hvp' := (mem_cellTriangles n p v).mp hvp
      exact hvp' ▸ hp
    have hlabel : supportCellLabel n V.val (supportCell n v) =
        supportCellLabel n W.val (supportCell n v) :=
      congrFun (congrArg Prod.fst hcode) ⟨_, hp⟩
    by_cases hf : supportCellLabel n V.val (supportCell n v) = 1
    · exact (supportCellLabel_full n W.val _).mp (hlabel.symm.trans hf)
        ((mem_cellTriangles n _ v).mpr rfl)
    · have hmix := supportCellLabel_mixed n V.val hv hf
      have hvB := V.property.2 _ hp hmix ((mem_cellTriangles n _ v).mpr rfl)
      have hbit := congrFun (congrArg Prod.snd hcode) ⟨v, hvB⟩
      have hb : decide (v ∈ V.val) = decide (v ∈ W.val) := hbit
      exact of_decide_eq_true (hb.symm.trans (decide_eq_true hv))
  intro V W hcode
  apply Subtype.ext
  exact Finset.Subset.antisymm (hdecode V W hcode) (hdecode W V hcode.symm)

/-- The number of possible supports for fixed recorded cells and fixed fine
information locations is at most `3^|P| 2^|B|`, §3.1.2 [`sec:fattening`]. -/
theorem supportEncoding_card_le (n : ℕ+) (P : Finset HexCoord) (B : Finset HexVertex) :
    Nat.card (GridSupported n P B) ≤ 3 ^ P.card * 2 ^ B.card := by
  have h := Nat.card_le_card_of_injective (supportEncoding n P B)
    (supportEncoding_injective n P B)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_bool] using h

end TiltedIsing.Impl.Lozenge
