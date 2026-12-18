-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetRoot
public import TiltedIsing.Impl.Lozenge.TorusCardinality

/-!
# Exact support codes on the periodic net

The labels and fine-information bits of §3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`], now on the existing quotient triangles.
Each triangle has one owner among its nearest-center ties. This choice
partitions the discrete triangles without discarding boundary triangles.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric

/-- Real chart projection descends through the actual integer period lattice.
This uses the existing continuous torus, not an auxiliary discrete torus. -/
def realHexQuotientHom (n Θ₁ Θ₂ : ℕ+) :
    DiagonalTorus n Θ₁ Θ₂ →+ FlatDiagonalTorus n Θ₁ Θ₂ :=
  QuotientAddGroup.lift (diagonalLattice n Θ₁ Θ₂)
    ((QuotientAddGroup.mk' _).comp realHexHom) (by
      intro p hp
      change (QuotientAddGroup.mk (realHexHom p) : FlatDiagonalTorus n Θ₁ Θ₂) =
        QuotientAddGroup.mk 0
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa only [sub_zero] using
        (show realHexHom p ∈ (diagonalLattice n Θ₁ Θ₂).map realHexHom from ⟨p, hp, rfl⟩))

/-- Anchor of an elementary quotient triangle in the continuous flat torus.
Both colors use their integer-coordinate anchor (§2 [`sec:tetris`]). -/
def quotientTriangleAnchor (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : FlatDiagonalTorus n Θ₁ Θ₂ :=
  realHexQuotientHom n Θ₁ Θ₂ v.1

@[simp] theorem quotientTriangleAnchor_projection (n Θ₁ Θ₂ : ℕ+) (v : HexVertex) :
    quotientTriangleAnchor n Θ₁ Θ₂ (quotientHex (diagonalLattice n Θ₁ Θ₂) v) =
      flatTorusProjection n Θ₁ Θ₂ (latticePoint v.1) := rfl

/-- A fixed nearest-center owner of each quotient triangle. Ties are broken
once by choice; every triangle remains in the carrier (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.triangleOwner {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : FlatDiagonalTorus n Θ₁ Θ₂ :=
  (N.exists_mem_cell (quotientTriangleAnchor n Θ₁ Θ₂ v)).choose

theorem FlatTorusNet.triangleOwner_mem {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : N.triangleOwner v ∈ N.centers :=
  (N.exists_mem_cell (quotientTriangleAnchor n Θ₁ Θ₂ v)).choose_spec.1

theorem FlatTorusNet.anchor_mem_ownerCell {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    quotientTriangleAnchor n Θ₁ Θ₂ v ∈ N.cell (N.triangleOwner v) :=
  (N.exists_mem_cell (quotientTriangleAnchor n Θ₁ Θ₂ v)).choose_spec.2

/-- The elementary quotient triangles assigned to one net cell. -/
noncomputable def FlatTorusNet.cellTriangles {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  letI := Fintype.ofFinite (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
  exact Finset.univ.filter fun v => N.triangleOwner v = c

@[simp] theorem FlatTorusNet.mem_cellTriangles {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ N.cellTriangles c ↔ N.triangleOwner v = c := by
  classical
  simp [FlatTorusNet.cellTriangles]

/-- Full, empty and mixed labels for the actual discrete net-cell partition.
These have exactly the same meaning as the planar labels of §3.1.2 [`sec:fattening`]. -/
noncomputable def FlatTorusNet.supportLabel {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (c : FlatDiagonalTorus n Θ₁ Θ₂) : Fin 3 := by
  classical
  exact if N.cellTriangles c ⊆ V then 1 else
    if Disjoint (N.cellTriangles c) V then 0 else 2

theorem FlatTorusNet.supportLabel_full {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    N.supportLabel V c = 1 ↔ N.cellTriangles c ⊆ V := by
  classical
  simp only [FlatTorusNet.supportLabel]
  split_ifs <;> simp_all

theorem FlatTorusNet.supportLabel_mixed {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∈ V) (hf : N.supportLabel V (N.triangleOwner v) ≠ 1) :
    N.supportLabel V (N.triangleOwner v) = 2 := by
  classical
  have hfull := (N.supportLabel_full V _).not.mp hf
  have hdis : ¬ Disjoint (N.cellTriangles (N.triangleOwner v)) V := by
    intro h
    exact Finset.disjoint_left.mp h ((N.mem_cellTriangles _ v).mpr rfl) hv
  simp [FlatTorusNet.supportLabel, hfull, hdis]

/-- A triangle support whose mixed cells require membership bits only in `B`.
No size or geometry estimate is included in this exact code carrier. -/
noncomputable def FlatTorusNet.Supported {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (B : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) : Type := by
  classical
  exact {V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) //
    V ⊆ P.biUnion N.cellTriangles ∧
      ∀ c ∈ P, N.supportLabel V c = 2 → N.cellTriangles c ⊆ B}

/-- Ternary cell labels and exact fine-triangle membership bits (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.supportCode {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (B : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V : N.Supported P B) : (P → Fin 3) × (B → Bool) := by
  classical
  exact (fun c => N.supportLabel V.val c.val, fun v => decide (v.val ∈ V.val))

/-- The recorded net-cell labels and fine bits determine the entire support. -/
theorem FlatTorusNet.supportCode_injective {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (B : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Function.Injective (N.supportCode P B) := by
  classical
  have hdecode : ∀ V W : N.Supported P B,
      N.supportCode P B V = N.supportCode P B W → V.val ⊆ W.val := by
    intro V W hcode v hv
    have hp : N.triangleOwner v ∈ P := by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp (V.property.1 hv)
      have hvc' := (N.mem_cellTriangles c v).mp hvc
      exact hvc' ▸ hc
    have hlabel : N.supportLabel V.val (N.triangleOwner v) =
        N.supportLabel W.val (N.triangleOwner v) :=
      congrFun (congrArg Prod.fst hcode) ⟨_, hp⟩
    by_cases hf : N.supportLabel V.val (N.triangleOwner v) = 1
    · exact (N.supportLabel_full W.val _).mp (hlabel.symm.trans hf)
        ((N.mem_cellTriangles _ v).mpr rfl)
    · have hmix := N.supportLabel_mixed V.val hv hf
      have hvB := V.property.2 _ hp hmix ((N.mem_cellTriangles _ v).mpr rfl)
      have hbit := congrFun (congrArg Prod.snd hcode) ⟨v, hvB⟩
      have hb : decide (v ∈ V.val) = decide (v ∈ W.val) := hbit
      exact of_decide_eq_true (hb.symm.trans (decide_eq_true hv))
  intro V W hcode
  apply Subtype.ext
  exact Finset.Subset.antisymm (hdecode V W hcode) (hdecode W V hcode.symm)

/-- The exact fixed-data periodic support count, before charging the
locations of mixed cells or the geometry budgets (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.supportCode_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (B : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Nat.card (N.Supported P B) ≤ 3 ^ P.card * 2 ^ B.card := by
  classical
  have h := Nat.card_le_card_of_injective (N.supportCode P B) (N.supportCode_injective P B)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_bool] using h

noncomputable instance FlatTorusNet.supportedFintype {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (B : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Fintype (N.Supported P B) := by
  classical
  letI := Finite.of_injective (N.supportCode P B) (N.supportCode_injective P B)
  exact Fintype.ofFinite _

/-- The possible sets of fine-information cells on a fixed recorded shape,
with their total triangle budget. Locations are part of the code. -/
noncomputable def FlatTorusNet.fineCellSets {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (K : ℕ) : Type := by
  classical
  exact {Q : P.powerset // (Q.val.biUnion N.cellTriangles).card ≤ K}

noncomputable instance FlatTorusNet.fineCellSetsFintype {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (K : ℕ) :
    Fintype (N.fineCellSets P K) := by
  classical
  unfold FlatTorusNet.fineCellSets
  infer_instance

/-- Joint periodic support code for six classes and the remainder, including
the locations of fine cells (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.sevenSupportCode {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (K : ℕ) : Type := by
  classical
  exact Σ Q : N.fineCellSets P K, Fin 7 → N.Supported P (Q.val.val.biUnion N.cellTriangles)

/-- The joint code costs one bit per recorded cell for fine-cell locations,
seven ternary labels per cell, and seven bits per fine triangle. Geometry
must still supply the actual budgets and source-tuple injection. -/
theorem FlatTorusNet.sevenSupportCode_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (K : ℕ) :
    Nat.card (N.sevenSupportCode P K) ≤
      2 ^ P.card * (3 ^ (7 * P.card) * 2 ^ (7 * K)) := by
  classical
  let M := 3 ^ (7 * P.card) * 2 ^ (7 * K)
  have hQ : Fintype.card (N.fineCellSets P K) ≤ 2 ^ P.card := by
    calc
      _ ≤ Fintype.card P.powerset := Fintype.card_subtype_le _
      _ = 2 ^ P.card := by simp
  have hcode (Q : N.fineCellSets P K) :
      Nat.card (Fin 7 → N.Supported P (Q.val.val.biUnion N.cellTriangles)) ≤ M := by
    rw [Nat.card_fun]
    have hfixed := N.supportCode_card_le P (Q.val.val.biUnion N.cellTriangles)
    have hfixed' : Nat.card (N.Supported P (Q.val.val.biUnion N.cellTriangles)) ^ 7 ≤
        (3 ^ P.card * 2 ^ (Q.val.val.biUnion N.cellTriangles).card) ^ 7 :=
      Nat.pow_le_pow_left hfixed 7
    have hbudget := Q.property
    calc
      _ ≤ (3 ^ P.card * 2 ^ (Q.val.val.biUnion N.cellTriangles).card) ^ 7 := by
        simpa using hfixed'
      _ = 3 ^ (7 * P.card) * 2 ^ (7 * (Q.val.val.biUnion N.cellTriangles).card) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 1 <;> congr 1 <;> omega
      _ ≤ M := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 7 hbudget)
  change Nat.card (N.sevenSupportCode P K) ≤ 2 ^ P.card * M
  rw [FlatTorusNet.sevenSupportCode, Nat.card_sigma]
  calc
    _ ≤ ∑ Q : N.fineCellSets P K, M := Finset.sum_le_sum fun Q _ => hcode Q
    _ = Fintype.card (N.fineCellSets P K) * M := by simp
    _ ≤ 2 ^ P.card * M := Nat.mul_le_mul_right M hQ

end TiltedIsing.Impl.Lozenge
