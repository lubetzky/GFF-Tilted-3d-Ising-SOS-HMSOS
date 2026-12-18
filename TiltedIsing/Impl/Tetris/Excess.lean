-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Charge balance and finite-region excess

This file formalizes §2.2 [`sec:enumeration`]. The plane energies in the excess
identity are taken on finite sets of squares.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- `σ` is an admissible one-step preimage of the SOS height `h`
(§2.2 [`sec:enumeration`]). -/
def IsAdmissiblePreimage (σ : Cube → Bool) (h : Square → ℤ) : Prop :=
  AdmissibleOneStep σ ∧ ∀ x, charge (fiber 2 σ (x.1, x.2, 0)) = h x

/-- An admissible preimage has precisely the SOS graph as its Tetris image. -/
theorem admissiblePreimage_iff_tetris_eq (σ : Cube → Bool) (h : Square → ℤ) :
    IsAdmissiblePreimage σ h ↔ AdmissibleOneStep σ ∧ tetris 2 σ = sosSpin h := by
  constructor
  · rintro ⟨hσ, hcharge⟩
    refine ⟨hσ, ?_⟩
    have hEnds : HasFiberEnds 2 σ := by
      intro c
      change HasEnds (column σ (c.1, c.2.1))
      exact hσ.1 (c.1, c.2.1)
    funext c
    rcases c with ⟨x, y, z⟩
    have hfiber := tetris_fiber_sorted 2 σ hEnds (x, y, 0)
    have hq : charge (fiber 2 σ (x, y, 0)) = h (x, y) := hcharge (x, y)
    change fiber 2 (tetris 2 σ) (x, y, 0) z = (sosSpin h) (x, y, z)
    rw [hfiber]
    simp [sorted, sosSpin, hq]
  · rintro ⟨hσ, hEq⟩
    refine ⟨hσ, ?_⟩
    intro x
    let ω := fiber 2 σ (x.1, x.2, 0)
    have hEnds : HasFiberEnds 2 σ := by
      intro c
      change HasEnds (column σ (c.1, c.2.1))
      exact hσ.1 (c.1, c.2.1)
    have hfiber := tetris_fiber_sorted 2 σ hEnds (x.1, x.2, 0)
    have hcut (z : ℤ) : decide (z < charge ω) = decide (z < h x) := by
      have hpoint := congrFun hEq (x.1, x.2, z)
      have hpoint' : fiber 2 (tetris 2 σ) (x.1, x.2, 0) z =
          (sosSpin h) (x.1, x.2, z) := by
        change tetris 2 σ (setCubeCoord (x.1, x.2, 0) 2 z) = _
        simpa [setCubeCoord] using hpoint
      rw [hfiber] at hpoint'
      simpa [ω, sorted, sosSpin, fiber] using hpoint'
    have h₁ : h x ≤ charge ω := by
      apply le_of_not_gt
      intro hlt
      have hz := hcut (charge ω)
      simp [hlt] at hz
    have h₂ : charge ω ≤ h x := by
      apply le_of_not_gt
      intro hlt
      have hz := hcut (h x)
      simp [hlt] at hz
    exact le_antisymm h₂ h₁

private def positiveTrueSites (ω : ℤ → Bool) : Set ℤ :=
  {z | 0 ≤ z ∧ ω z = true}

private def negativeFalseSites (ω : ℤ → Bool) : Set ℤ :=
  {z | z < 0 ∧ ω z = false}

private theorem bool_le_ne_false_true {a b : Bool} (hle : a ≤ b) (hne : a ≠ b) :
    a = false ∧ b = true := by
  cases a with
  | false => cases b <;> simp_all
  | true => cases b with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hle)
    | true => simp_all

private theorem orderedChargeGap (ω ν : ℤ → Bool) (hω : HasEnds ω)
    (hν : HasEnds ν) (hord : ∀ z, ω z ≤ ν z) :
    charge ν - charge ω = {z | ω z ≠ ν z}.ncard := by
  classical
  let dp : Set ℤ := {z | 0 ≤ z ∧ ω z ≠ ν z}
  let dn : Set ℤ := {z | z < 0 ∧ ω z ≠ ν z}
  have hpSub : positiveTrueSites ω ⊆ positiveTrueSites ν := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm (Bool.le_true _) hv
  have hnSub : negativeFalseSites ν ⊆ negativeFalseSites ω := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm hv (Bool.false_le _)
  have hpFin : (positiveTrueSites ν).Finite := by
    rcases hν with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    apply (Set.finite_Icc 0 R).subset
    intro z hz
    change 0 ≤ z ∧ z ≤ R
    refine ⟨hz.1, ?_⟩
    have hzR : z < R := by
      by_contra hnot
      have hRz : R ≤ z := le_of_not_gt hnot
      have hfalse := hR z hRz
      rw [hz.2] at hfalse
      cases hfalse
    exact le_of_lt hzR
  have hnFin : (negativeFalseSites ω).Finite := by
    rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    apply (Set.finite_Icc L 0).subset
    intro z hz
    change L ≤ z ∧ z ≤ 0
    refine ⟨?_, le_of_lt hz.1⟩
    by_contra hn
    have hzl : z < L := by omega
    have htrue := hL z hzl
    rw [hz.2] at htrue
    cases htrue
  have hpDiff : positiveTrueSites ν \ positiveTrueSites ω = dp := by
    ext z
    simp only [Set.mem_sdiff, positiveTrueSites, dp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, hνz⟩, hωz⟩
      refine ⟨hz, ?_⟩
      intro heq
      exact hωz ⟨hz, heq.trans hνz⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (bool_le_ne_false_true (hord z) hdis).2
      · intro htrue
        exact hdis (htrue.2.trans (bool_le_ne_false_true (hord z) hdis).2.symm)
  have hnDiff : negativeFalseSites ω \ negativeFalseSites ν = dn := by
    ext z
    simp only [Set.mem_sdiff, negativeFalseSites, dn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, hωz⟩, hνz⟩
      refine ⟨hz, ?_⟩
      intro heq
      exact hνz ⟨hz, heq.symm.trans hωz⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (bool_le_ne_false_true (hord z) hdis).1
      · intro hfalse
        exact hdis ((bool_le_ne_false_true (hord z) hdis).1.trans hfalse.2.symm)
  have hdpFin : dp.Finite := by
    rw [← hpDiff]
    exact hpFin.sdiff
  have hdnFin : dn.Finite := by
    rw [← hnDiff]
    exact hnFin.sdiff
  have hdecomp : {z | ω z ≠ ν z} = dp ∪ dn := by
    ext z
    by_cases hz : 0 ≤ z
    · simp [dp, dn, hz]
    · have hz' : z < 0 := by omega
      simp [dp, dn, hz, hz']
  have hdisj : Disjoint dp dn := by
    refine Set.disjoint_left.mpr ?_
    intro z hp hn
    exact (not_lt_of_ge hp.1) hn.1
  have hdp : (dp.ncard : ℤ) + (positiveTrueSites ω).ncard =
      (positiveTrueSites ν).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hpSub hpFin
    rw [hpDiff] at h
    exact_mod_cast h
  have hdn : (dn.ncard : ℤ) + (negativeFalseSites ν).ncard =
      (negativeFalseSites ω).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hnSub hnFin
    rw [hnDiff] at h
    exact_mod_cast h
  have hsum : (dp ∪ dn).ncard = dp.ncard + dn.ncard :=
    Set.ncard_union_eq hdisj hdpFin hdnFin
  rw [hdecomp, hsum]
  unfold charge
  simp only [positiveTrueSites] at hdp
  simp only [negativeFalseSites] at hdn
  omega

/-- The signed arrow count across an adjacent pair of squares is the reference height increment
(§2.2 [`sec:enumeration`]). -/
theorem arrows_sub_arrows (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x y : Square) (_hxy : SqAdj x y) :
    (arrows σ x y : ℤ) - arrows σ y x = h y - h x := by
  classical
  let ωx := column σ x
  let ωy := column σ y
  let lo : ℤ → Bool := fun z => min (ωx z) (ωy z)
  have hxEnds : HasEnds ωx := by
    simpa [ωx, column] using hpre.1.1 x
  have hyEnds : HasEnds ωy := by
    simpa [ωy, column] using hpre.1.1 y
  have hlo : HasEnds lo := by
    rcases hxEnds with ⟨⟨Lx, hLx⟩, ⟨Rx, hRx⟩⟩
    rcases hyEnds with ⟨⟨Ly, hLy⟩, ⟨Ry, hRy⟩⟩
    refine ⟨⟨min Lx Ly, ?_⟩, ⟨max Rx Ry, ?_⟩⟩
    · intro z hz
      have hz₁ : z < Lx := lt_of_lt_of_le hz (min_le_left _ _)
      have hz₂ : z < Ly := lt_of_lt_of_le hz (min_le_right _ _)
      simp [lo, hLx z hz₁, hLy z hz₂]
    · intro z hz
      have hz₁ : Rx ≤ z := le_trans (le_max_left _ _) hz
      have hz₂ : Ry ≤ z := le_trans (le_max_right _ _) hz
      simp [lo, hRx z hz₁, hRy z hz₂]
  have hlox : ∀ z, lo z ≤ ωx z := by
    intro z
    cases hx : ωx z <;> cases hy : ωy z <;> simp [lo, hx, hy]
  have hloy : ∀ z, lo z ≤ ωy z := by
    intro z
    cases hx : ωx z <;> cases hy : ωy z <;> simp [lo, hx, hy]
  have hgapY := orderedChargeGap lo ωy hlo hyEnds hloy
  have hgapX := orderedChargeGap lo ωx hlo hxEnds hlox
  have hsetY : {z | lo z ≠ ωy z} = arrowLevels σ x y := by
    ext z
    change (min (column σ x z) (column σ y z) ≠ column σ y z) ↔
      (column σ x z = false ∧ column σ y z = true)
    cases hx : column σ x z <;> cases hy : column σ y z <;> simp [hx, hy]
  have hsetX : {z | lo z ≠ ωx z} = arrowLevels σ y x := by
    ext z
    change (min (column σ x z) (column σ y z) ≠ column σ x z) ↔
      (column σ y z = false ∧ column σ x z = true)
    cases hx : column σ x z <;> cases hy : column σ y z <;> simp [hx, hy]
  rw [hsetY] at hgapY
  rw [hsetX] at hgapX
  have hcharges : charge ωy - charge ωx =
      (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := by
    calc
      charge ωy - charge ωx = (charge ωy - charge lo) - (charge ωx - charge lo) := by ring
      _ = (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := by omega
  have hchargeX : charge ωx = h x := by
    simpa [ωx, column] using hpre.2 x
  have hchargeY : charge ωy = h y := by
    simpa [ωy, column] using hpre.2 y
  calc
    (arrows σ x y : ℤ) - arrows σ y x =
        (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := rfl
    _ = charge ωy - charge ωx := hcharges.symm
    _ = h y - h x := by rw [hchargeY, hchargeX]

/-- Oppositely directed arrow counts add to the reference gradient magnitude plus twice their
common minimum (§2.2 [`sec:enumeration`]). -/
theorem arrows_add_arrows (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x y : Square) (hxy : SqAdj x y) :
    (arrows σ x y : ℤ) + arrows σ y x = |h y - h x| + 2 * arrMin σ (x, y) := by
  have hd := arrows_sub_arrows σ h hpre x y hxy
  by_cases hab : arrows σ x y ≤ arrows σ y x
  · have hn : h y - h x ≤ 0 := by omega
    rw [abs_of_nonpos hn, arrMin, min_eq_left hab]
    omega
  · have hba : arrows σ y x ≤ arrows σ x y := le_of_lt (Nat.lt_of_not_ge hab)
    have hp : 0 ≤ h y - h x := by omega
    rw [abs_of_nonneg hp, arrMin, min_eq_right hba]
    omega

/-- Charge balance across an edge gives both the signed gradient and the total arrow excess
(§2.2 [`sec:enumeration`]). -/
theorem arrows_charge_balance (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x y : Square) (hxy : SqAdj x y) :
    ((arrows σ x y : ℤ) - arrows σ y x = h y - h x) ∧
      ((arrows σ x y : ℤ) + arrows σ y x = |h y - h x| + 2 * arrMin σ (x, y)) := by
  exact ⟨arrows_sub_arrows σ h hpre x y hxy, arrows_add_arrows σ h hpre x y hxy⟩

/-- Lexicographic orientation used to represent each unoriented edge incident to a finite region
exactly once. -/
def squareLexLT (x y : Square) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- The unoriented edges incident to a finite set of squares, represented in lexicographic
orientation. -/
noncomputable def incidentEdges (S : Set Square) (hS : S.Finite) : Finset (Square × Square) :=
  (by
    classical
    exact (incidentDirectedEdges S hS).filter (fun e => squareLexLT e.1 e.2))

/-- The minimum arrow multiplicity summed over the unoriented edges incident to `S`, each once. -/
noncomputable def incidentEdgeArrMinOn (σ : Cube → Bool) (S : Set Square) (hS : S.Finite) : ℤ :=
  ∑ e ∈ incidentEdges S hS, (arrMin σ e : ℤ)

private theorem squareNeighbors_symm {x y : Square} (hy : y ∈ squareNeighbors x) :
    x ∈ squareNeighbors y := by
  simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
  rcases hy with h | h | h | h
  · have : y = (x.1 + 1, x.2) := by simpa using h
    subst y
    simp
  · have : y = (x.1 - 1, x.2) := by simpa using h
    subst y
    simp
  · have : y = (x.1, x.2 + 1) := by simpa using h
    subst y
    simp
  · have : y = (x.1, x.2 - 1) := by simpa using h
    subst y
    simp

private theorem squareNeighbor_SqAdj {x y : Square} (hy : y ∈ squareNeighbors x) : SqAdj x y := by
  simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h | h | h | h
  · have : y = (x.1 + 1, x.2) := by simpa using h
    subst y
    simp [SqAdj]
  · have : y = (x.1 - 1, x.2) := by simpa using h
    subst y
    simp [SqAdj]
  · have : y = (x.1, x.2 + 1) := by simpa using h
    subst y
    simp [SqAdj]
  · have : y = (x.1, x.2 - 1) := by simpa using h
    subst y
    simp [SqAdj]

private theorem directedEdgesAt_reverse_mem {x : Square} {e : Square × Square}
    (he : e ∈ directedEdgesAt x) : (e.2, e.1) ∈ directedEdgesAt x := by
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at he ⊢
  rcases he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨y, hy, rfl⟩
  · exact Or.inl ⟨y, hy, rfl⟩

private theorem incidentDirectedEdges_reverse_mem {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) :
    (e.2, e.1) ∈ incidentDirectedEdges S hS := by
  classical
  simp only [incidentDirectedEdges, Finset.mem_biUnion] at he ⊢
  rcases he with ⟨x, hx, he⟩
  exact ⟨x, hx, directedEdgesAt_reverse_mem he⟩

private theorem directedEdgesAt_SqAdj {x : Square} {e : Square × Square}
    (he : e ∈ directedEdgesAt x) : SqAdj e.1 e.2 := by
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact squareNeighbor_SqAdj hy
  · have hadj := squareNeighbor_SqAdj hy
    have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
      rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
    have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
      rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
    simpa [SqAdj, h₁, h₂] using hadj

private theorem incidentDirectedEdges_SqAdj {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) : SqAdj e.1 e.2 := by
  classical
  simp only [incidentDirectedEdges, Finset.mem_biUnion] at he
  rcases he with ⟨x, hx, he⟩
  exact directedEdgesAt_SqAdj he

private theorem incidentDirectedEdges_ne {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) : e.1 ≠ e.2 := by
  rcases e with ⟨a, b⟩
  change a ≠ b
  intro h
  subst b
  have hadj := incidentDirectedEdges_SqAdj he
  simp [SqAdj] at hadj

private theorem squareLexLT_total {x y : Square} (hne : x ≠ y) :
    squareLexLT x y ∨ squareLexLT y x := by
  by_cases hxy : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := by
      intro h
      apply hne
      exact Prod.ext hxy h
    rcases lt_or_gt_of_ne h₂ with h | h
    · exact Or.inl (Or.inr ⟨hxy, h⟩)
    · exact Or.inr (Or.inr ⟨hxy.symm, h⟩)
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

private theorem squareLexLT_not_iff_reverse {x y : Square} (hne : x ≠ y) :
    ¬ squareLexLT x y ↔ squareLexLT y x := by
  constructor
  · intro h
    rcases squareLexLT_total hne with hxy | hyx
    · exact False.elim (h hxy)
    · exact hyx
  · intro hyx hxy
    unfold squareLexLT at hxy hyx
    rcases hxy with hxy | ⟨hEq, hxy⟩ <;>
      rcases hyx with hyx | ⟨hEq', hyx⟩ <;> omega

private theorem incidentArrMin_directed_eq_twice (σ : Cube → Bool) (S : Set Square)
    (hS : S.Finite) :
    (∑ e ∈ incidentDirectedEdges S hS, (arrMin σ e : ℤ)) =
      2 * incidentEdgeArrMinOn σ S hS := by
  classical
  let D := incidentDirectedEdges S hS
  let p : Square × Square → Prop := fun e => squareLexLT e.1 e.2
  have hpartition := Finset.sum_filter_add_sum_filter_not D p (fun e => (arrMin σ e : ℤ))
  have hreverse :
      (∑ e ∈ D.filter (fun e => ¬ p e), (arrMin σ e : ℤ)) =
        (∑ e ∈ D.filter p, (arrMin σ e : ℤ)) := by
    apply Finset.sum_bij (fun e _ => (e.2, e.1))
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      refine ⟨incidentDirectedEdges_reverse_mem he.1, ?_⟩
      simpa [p] using (squareLexLT_not_iff_reverse (incidentDirectedEdges_ne he.1)).mp he.2
    · intro e he f hf hEq
      have h₁ := congrArg Prod.snd hEq
      have h₂ := congrArg Prod.fst hEq
      exact Prod.ext h₁ h₂
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      refine ⟨(e.2, e.1), ?_, rfl⟩
      refine ⟨incidentDirectedEdges_reverse_mem he.1, ?_⟩
      simpa [p] using (squareLexLT_not_iff_reverse (incidentDirectedEdges_ne he.1).symm).mpr he.2
    · intro e he
      simp only [arrMin]
      exact_mod_cast (min_comm (arrows σ e.1 e.2) (arrows σ e.2 e.1))
  rw [← hpartition]
  change (∑ e ∈ D.filter p, (arrMin σ e : ℤ)) +
      (∑ e ∈ D.filter (fun e => ¬ p e), (arrMin σ e : ℤ)) =
    2 * (∑ e ∈ D.filter p, (arrMin σ e : ℤ))
  rw [hreverse]
  ring

private theorem arrowExcess_single (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x y : Square) (hxy : SqAdj x y) :
    (arrows σ x y : ℤ) - arrows (sosSpin h) x y = arrMin σ (x, y) := by
  let d := h y - h x
  have hdiff := arrows_sub_arrows σ h hpre x y hxy
  by_cases hd : 0 ≤ d
  · have hd' : 0 ≤ h y - h x := by simpa [d] using hd
    have hba : arrows σ y x ≤ arrows σ x y := by omega
    have hmin : (arrMin σ (x, y) : ℤ) = arrows σ y x := by
      simp [arrMin, min_eq_right hba]
    have href : (arrows (sosSpin h) x y : ℤ) = d := by
      rw [arrows_sosSpin, max_eq_left hd']
      exact_mod_cast Int.toNat_of_nonneg hd'
    rw [href, hmin]
    omega
  · have hneg : d < 0 := by omega
    have hneg' : h y - h x < 0 := by simpa [d] using hneg
    have hab : arrows σ x y ≤ arrows σ y x := by omega
    have hmin : (arrMin σ (x, y) : ℤ) = arrows σ x y := by
      simp [arrMin, min_eq_left hab]
    have href : (arrows (sosSpin h) x y : ℤ) = 0 := by
      rw [arrows_sosSpin, max_eq_right (le_of_lt hneg')]
      simp
    rw [href, hmin]
    omega

private theorem dotsExcess_on (σ : Cube → Bool) (h : Square → ℤ)
    (S : Set Square) (hS : S.Finite) :
    (dotsOn σ S hS : ℤ) - dotsOn (sosSpin h) S hS =
      ∑ x ∈ hS.toFinset, ((dots σ x : ℤ) - 1) := by
  classical
  rw [dotsOn_sosSpin]
  simp only [dotsOn, Nat.cast_sum]
  rw [Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  simp

private theorem arrowsExcess_on (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (S : Set Square) (hS : S.Finite) :
    (arrowsOn σ S hS : ℤ) - arrowsOn (sosSpin h) S hS =
      2 * incidentEdgeArrMinOn σ S hS := by
  classical
  let D := incidentDirectedEdges S hS
  have hsum :
      (∑ e ∈ D, (arrows σ e.1 e.2 : ℤ)) -
        ∑ e ∈ D, (arrows (sosSpin h) e.1 e.2 : ℤ) =
        ∑ e ∈ D, (arrMin σ e : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    exact arrowExcess_single σ h hpre e.1 e.2 (incidentDirectedEdges_SqAdj he)
  calc
    (arrowsOn σ S hS : ℤ) - arrowsOn (sosSpin h) S hS =
        (∑ e ∈ D, (arrows σ e.1 e.2 : ℤ)) -
          ∑ e ∈ D, (arrows (sosSpin h) e.1 e.2 : ℤ) := by
      simp [arrowsOn, D]
    _ = ∑ e ∈ D, (arrMin σ e : ℤ) := hsum
    _ = 2 * incidentEdgeArrMinOn σ S hS := incidentArrMin_directed_eq_twice σ S hS

/-- Exact finite-region excess identity, with each unoriented edge incident to `S` counted once. -/
theorem exactExcess_on (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (S : Set Square) (hS : S.Finite) :
    (interfaceEnergyOn σ S hS hpre.1.1 : ℤ) -
        interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
      (∑ x ∈ hS.toFinset, ((dots σ x : ℤ) - 1)) +
        2 * incidentEdgeArrMinOn σ S hS := by
  have henergyσ := energy_eq_dots_add_arrows σ S hS hpre.1.1
  have henergyh := energy_eq_dots_add_arrows (sosSpin h) S hS (sosSpin_hasVerticalEnds h)
  have hdots := dotsExcess_on σ h S hS
  have harrows := arrowsExcess_on σ h hpre S hS
  calc
    (interfaceEnergyOn σ S hS hpre.1.1 : ℤ) -
        interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
        (dotsOn σ S hS : ℤ) - dotsOn (sosSpin h) S hS +
          ((arrowsOn σ S hS : ℤ) - arrowsOn (sosSpin h) S hS) := by
      rw [henergyσ, henergyh]
      simp only [Int.natCast_add]
      ring
    _ = (∑ x ∈ hS.toFinset, ((dots σ x : ℤ) - 1)) +
          2 * incidentEdgeArrMinOn σ S hS := by rw [hdots, harrows]

/-- A non-defect column has the reference value of one dot. -/
theorem dots_eq_one_of_not_defect (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (x : Square) (hx : x ∉ defectSupport σ) : dots σ x = 1 := by
  have hodd := dots_odd σ hσ x
  have hnot : ¬ 1 < dots σ x := by simpa [defectSupport] using hx
  rcases hodd with ⟨k, hk⟩
  omega

/-- A defect square has at least three dots, hence contributes at least two dot excess units
(§2.2 [`sec:enumeration`]). -/
theorem dots_ge_three_of_defect (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x : Square) (hx : x ∈ defectSupport σ) :
    3 ≤ dots σ x := by
  have hodd := dots_odd σ hpre.1 x
  have hdef : 1 < dots σ x := by simpa [defectSupport] using hx
  rcases hodd with ⟨k, hk⟩
  omega

/-- An edge between two non-defect columns has no oppositely directed arrows in common
(§2.2 [`sec:enumeration`]). -/
theorem arrMin_eq_zero_of_not_defect (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (x y : Square) (_hxy : SqAdj x y)
    (hx : x ∉ defectSupport σ) (hy : y ∉ defectSupport σ) :
    arrMin σ (x, y) = 0 := by
  have hσ := hpre.1
  have hImage := (admissiblePreimage_iff_tetris_eq σ h).mp hpre |>.2
  have hT : T3EqHeight σ h := by
    intro z k
    have hpoint := congrFun hImage (z.1, z.2, k)
    simpa [sosSpin] using hpoint
  have hcolx := (dots_eq_one_iff_sosGraph_of_T3 σ hσ h hT x).mp
    (dots_eq_one_of_not_defect σ hσ x hx)
  have hcoly := (dots_eq_one_iff_sosGraph_of_T3 σ hσ h hT y).mp
    (dots_eq_one_of_not_defect σ hσ y hy)
  have hcolGraphX : column (sosSpin h) x = fun z => decide (z < h x) := by
    funext z
    rfl
  have hcolGraphY : column (sosSpin h) y = fun z => decide (z < h y) := by
    funext z
    rfl
  have hArrXY : arrows σ x y = arrows (sosSpin h) x y := by
    unfold arrows
    congr 1
    ext z
    simp only [arrowLevels]
    rw [hcolx, hcoly, hcolGraphX, hcolGraphY]
  have hArrYX : arrows σ y x = arrows (sosSpin h) y x := by
    unfold arrows
    congr 1
    ext z
    simp only [arrowLevels]
    rw [hcoly, hcolx, hcolGraphY, hcolGraphX]
  unfold arrMin
  rw [hArrXY, hArrYX, arrows_sosSpin, arrows_sosSpin]
  by_cases hd : h y - h x ≤ 0
  · have hrev : 0 ≤ h x - h y := by omega
    simp [max_eq_right hd, max_eq_left hrev]
  · have hpos : 0 ≤ h y - h x := by omega
    have hrev : h x - h y ≤ 0 := by omega
    simp [max_eq_left hpos, max_eq_right hrev]

/-- The nonzero terms in the finite excess identity are supported on defect squares and on edges
incident to the defect support (§2.2 [`sec:enumeration`]). -/
theorem exactExcess_support (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) :
    (∀ x y, SqAdj x y → x ∉ defectSupport σ → y ∉ defectSupport σ →
      arrMin σ (x, y) = 0) ∧
    (∀ x, x ∈ defectSupport σ → 3 ≤ dots σ x) ∧
    (∀ x, x ∉ defectSupport σ → (dots σ x : ℤ) - 1 = 0) ∧
    (∀ x y, SqAdj x y → arrMin σ (x, y) ≠ 0 →
      x ∈ defectSupport σ ∨ y ∈ defectSupport σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy hx hy
    exact arrMin_eq_zero_of_not_defect σ h hpre x y hxy hx hy
  · intro x hx
    exact dots_ge_three_of_defect σ h hpre x hx
  · intro x hx
    rw [dots_eq_one_of_not_defect σ hpre.1 x hx]
    norm_num
  · intro x y hxy hnonzero
    by_contra hnot
    have hnot' : x ∉ defectSupport σ ∧ y ∉ defectSupport σ := not_or.mp hnot
    exact hnonzero (arrMin_eq_zero_of_not_defect σ h hpre x y hxy hnot'.1 hnot'.2)

