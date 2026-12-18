-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallLift
public import TiltedIsing.Impl.Lozenge.TorusStabilizer
public import TiltedIsing.Impl.Lozenge.TorusMatching
public import TiltedIsing.Impl.Lozenge.TorusHeight
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # The embedded pattern of a ball

`lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) is applied to the pattern
`P` of the tiles of the reference tiling that meet the ball (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "the kernel depends only on the tiling in `B(o,r+C)` and agrees with the plane kernel when that ball embeds").  For a periodic plane matching `Mp` of the period lattice `L`, a lattice point
`p0` and a radius `R`, let `ballCore` be the set of triangles whose coordinates lie in the `ℓ¹`-ball of radius
`R` about `p0`, and `ballSigma` the core together with its mates under `Mp`.  `ballPattern` is the
`TorusPartialMatching` of the quotient tiles of `Mp` that have a triangle in the core.  When the period lattice has
shortest `ℓ¹`-vector `N ≥ 2 R + 4`, the lifted component of the root `(p0, black)` is exactly `ballSigma` (so
it embeds), the stabilizer is trivial, the quotient support is connected, and every honeycomb-connected subset of
the lifted support is a period translate of a subset of `ballSigma`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-! ### Reachability inside a vertex set -/

/-- Adjacency inside a vertex set. -/
def BallAdj {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ G.Adj a b

theorem ballAdj_mono {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) {a b : V}
    (hab : BallAdj G S a b) : BallAdj G T a b := ⟨h hab.1, h hab.2.1, hab.2.2⟩

theorem ballRtg_mono {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) {a b : V}
    (hab : Relation.ReflTransGen (BallAdj G S) a b) :
    Relation.ReflTransGen (BallAdj G T) a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (ballAdj_mono G h hbc)

/-- Reachability in the induced graph from a reflexive-transitive chain inside the set. -/
theorem reachable_induce_of_rtg {V : Type*} (G : SimpleGraph V) {S : Set V} {a b : V}
    (h : Relation.ReflTransGen (BallAdj G S) a b) (ha : a ∈ S) (hb : b ∈ S) :
    (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail c d _ hcd ih =>
      exact (ih hcd.1).trans (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨c, hcd.1⟩ ⟨d, hb⟩
        from hcd.2.2))

/-- A reachable pair in the induced graph is a chain inside the set. -/
theorem rtg_of_reachable_induce {V : Type*} (G : SimpleGraph V) {S : Set V} {u v : ↥S}
    (h : (G.induce S).Reachable u v) : Relation.ReflTransGen (BallAdj G S) u.1 v.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons x y z hadj _ ih =>
      exact Relation.ReflTransGen.head ⟨x.2, y.2, hadj⟩ ih

/-! ### Elementary coordinate facts -/

theorem hexL1_adj_le_one {v w : HexVertex} (h : honeycomb.Adj v w) : hexL1 v.1 w.1 ≤ 1 := by
  rcases v with ⟨p, b⟩
  cases b
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff p w).mp h
    fin_cases i <;> simp [hexL1, honeycombWhiteNeighborCoord, blackVertex]
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p w).mp h
    fin_cases i <;> simp [hexL1, honeycombNeighborCoord, whiteVertex]

theorem hexL1_mate_le_one {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (v : HexVertex) : hexL1 (Mp.mate v).1 v.1 ≤ 1 := by
  rw [hexL1_comm]
  exact hexL1_adj_le_one (Mp.adjacent v)

theorem adj_black_white_same (p : HexCoord) : honeycomb.Adj (blackVertex p) (whiteVertex p) :=
  (honeycomb_adj_black_iff p _).mpr ⟨2, rfl⟩

theorem adj_black_white_east (p : HexCoord) :
    honeycomb.Adj (blackVertex p) (whiteVertex (p + (1, 0))) :=
  (honeycomb_adj_black_iff p _).mpr ⟨1, rfl⟩

theorem adj_black_white_south (p : HexCoord) :
    honeycomb.Adj (blackVertex p) (whiteVertex (p - (0, 1))) :=
  (honeycomb_adj_black_iff p _).mpr ⟨0, rfl⟩

/-! ### The core, the sigma set and the pattern -/

/-- Triangles whose coordinates lie in the `ℓ¹`-ball of radius `R` about `p0`. -/
def ballCore (p0 : HexCoord) (R : ℤ) : Set HexVertex := {v | hexL1 v.1 p0 ≤ R}

/-- The core together with the mates of its triangles under the plane matching `Mp`. -/
def ballSigma {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord)
    (R : ℤ) : Set HexVertex := ballCore p0 R ∪ Mp.mate '' ballCore p0 R

theorem ballCore_subset_sigma {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R : ℤ) : ballCore p0 R ⊆ ballSigma Mp p0 R := Set.subset_union_left

theorem ballSigma_hexL1_le {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R : ℤ) {v : HexVertex} (hv : v ∈ ballSigma Mp p0 R) :
    hexL1 v.1 p0 ≤ R + 1 := by
  rcases hv with hv | ⟨u, hu, rfl⟩
  · have : hexL1 v.1 p0 ≤ R := hv
    omega
  · have h1 := hexL1_mate_le_one Mp u
    have h2 : hexL1 u.1 p0 ≤ R := hu
    have := hexL1_triangle (Mp.mate u).1 u.1 p0
    omega

theorem mate_mem_ballSigma {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R : ℤ) {v : HexVertex} (hv : v ∈ ballSigma Mp p0 R) :
    Mp.mate v ∈ ballSigma Mp p0 R := by
  rcases hv with hv | ⟨u, hu, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · rw [Mp.involutive u]
    exact Or.inl hu

theorem ballSigma_closed_adj {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R : ℤ) {v : HexVertex} (hv : v ∈ ballSigma Mp p0 R) :
    BallAdj honeycomb (ballSigma Mp p0 R) v (Mp.mate v) :=
  ⟨hv, mate_mem_ballSigma Mp p0 R hv, Mp.adjacent v⟩

/-- The pattern of the quotient tiles of `Mp` with a triangle in `ballSigma`. -/
def ballPattern {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) : TorusPartialMatching L where
  labels := (Set.toFinite {x : QuotientHexVertex L × Fin 3 |
    ∃ v ∈ ballSigma Mp p0 R, quotientHex L v = x.1 ∧ Mp.val v = x.2}).toFinset
  unique_label := by
    intro x i j hi hj
    obtain ⟨v, -, hv, rfl⟩ := (Set.Finite.mem_toFinset _).mp hi
    obtain ⟨w, -, hw, rfl⟩ := (Set.Finite.mem_toFinset _).mp hj
    exact Mp.property.1 v w (hv.trans hw.symm)
  paired := by
    intro x i hx
    obtain ⟨v, hvS, hv, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    refine (Set.Finite.mem_toFinset _).mpr ⟨Mp.mate v, mate_mem_ballSigma Mp p0 R hvS, ?_, ?_⟩
    · show quotientHex L (Mp.mate v) = quotientNeighbor L x (Mp.val v)
      rw [show x = quotientHex L v from hv.symm, quotientNeighbor_mk]; rfl
    · exact Mp.property.2 v

theorem mem_ballPattern_labels {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) (x : QuotientHexVertex L)
    (i : Fin 3) :
    (x, i) ∈ (ballPattern Mp p0 R).labels ↔
      ∃ v ∈ ballSigma Mp p0 R, quotientHex L v = x ∧ Mp.val v = i :=
  Set.Finite.mem_toFinset _

theorem ballPattern_containedIn {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) :
    (ballPattern Mp p0 R).ContainedIn Mp := by
  intro v i h
  obtain ⟨w, -, hw, rfl⟩ := (mem_ballPattern_labels Mp p0 R _ _).mp h
  exact (Mp.property.1 v w hw.symm)

theorem mem_ballPattern_support {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) (x : QuotientHexVertex L) :
    x ∈ (ballPattern Mp p0 R).support ↔ ∃ v ∈ ballSigma Mp p0 R, quotientHex L v = x := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨v, hv, hx, -⟩ := (mem_ballPattern_labels Mp p0 R _ _).mp hi
    exact ⟨v, hv, hx⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Mp.val v, (mem_ballPattern_labels Mp p0 R _ _).mpr ⟨v, hv, rfl, rfl⟩⟩

theorem mem_ballPattern_liftSupport {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) (u : HexVertex) :
    u ∈ (ballPattern Mp p0 R).liftSupport ↔
      ∃ s ∈ ballSigma Mp p0 R, ∃ t ∈ L, u = translateHex t s := by
  constructor
  · intro h
    obtain ⟨s, hs, hsu⟩ := (mem_ballPattern_support Mp p0 R _).mp h
    obtain ⟨ht, hc⟩ := (quotientHex_eq_iff L s u).mp hsu
    refine ⟨s, hs, u.1 - s.1, ?_, ?_⟩
    · have := L.neg_mem ht
      simpa using this
    · apply Prod.ext
      · show u.1 = s.1 + (u.1 - s.1); abel
      · exact hc.symm
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine (mem_ballPattern_support Mp p0 R _).mpr ⟨s, hs, ?_⟩
    exact (quotientHex_translate_period ht s).symm

/-! ### Separation of the period translates -/

/-- Two triangles of `ballSigma`, translated by lattice vectors, are adjacent only when the lattice vectors
agree (the translates of the sigma set are `2 R + 4`-separated). -/
theorem ballSigma_translate_adj {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R N : ℤ) (hN : 2 * R + 4 ≤ N)
    (hL : ∀ t ∈ L, t ≠ 0 → N ≤ hexL1 t 0)
    {v v' : HexVertex} (hv : v ∈ ballSigma Mp p0 R) (hv' : v' ∈ ballSigma Mp p0 R)
    {t t' : HexCoord} (ht : t ∈ L) (ht' : t' ∈ L)
    (hadj : honeycomb.Adj (translateHex t v) (translateHex t' v')) : t = t' := by
  by_contra hne
  have h1 := hexL1_adj_le_one hadj
  have hv1 := ballSigma_hexL1_le Mp p0 R hv
  have hv2 := ballSigma_hexL1_le Mp p0 R hv'
  have hab : hexL1 v.1 v'.1 ≤ 2 * R + 2 := by
    have := hexL1_triangle v.1 p0 v'.1
    have h3 := hexL1_comm p0 v'.1
    omega
  -- `t - t' = (v' - v) + ((v + t) - (v' + t'))`
  have hd : hexL1 (t - t') 0 ≤ hexL1 v'.1 v.1 + 1 := by
    have e1 : hexL1 t t' = hexL1 (t + v.1) (t' + v.1) := (hexL1_translate v.1 t t').symm
    have e2 := hexL1_triangle (t + v.1) (t' + v'.1) (t' + v.1)
    have e3 : hexL1 (t' + v'.1) (t' + v.1) = hexL1 v'.1 v.1 := by
      simp [hexL1]
    have e4 : hexL1 (t + v.1) (t' + v'.1) = hexL1 (v.1 + t) (v'.1 + t') := by
      rw [add_comm t v.1, add_comm t' v'.1]
    have e5 : hexL1 (t - t') 0 = hexL1 t t' := by simp [hexL1]
    have h1' : hexL1 (v.1 + t) (v'.1 + t') ≤ 1 := h1
    omega
  have hmem : t - t' ∈ L := L.sub_mem ht ht'
  have hne' : t - t' ≠ 0 := sub_ne_zero.mpr hne
  have := hL _ hmem hne'
  have h5 := hexL1_comm v'.1 v.1
  omega

/-! ### The core is connected -/

theorem ballCore_black_step (p0 : HexCoord) (R : ℤ) (p q : HexCoord) (hp : hexL1 p p0 ≤ R)
    (hq : hexL1 q p0 ≤ R) (h : hexL1 p q = 1) :
    Relation.ReflTransGen (BallAdj honeycomb (ballCore p0 R)) (blackVertex p) (blackVertex q) := by
  have hcases : q = p + (1, 0) ∨ q = p - (1, 0) ∨ q = p + (0, 1) ∨ q = p - (0, 1) := by
    unfold hexL1 at h
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    simp only at h
    have : (c = a + 1 ∧ d = b) ∨ (c = a - 1 ∧ d = b) ∨ (c = a ∧ d = b + 1) ∨ (c = a ∧ d = b - 1) := by
      rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (b - d) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; subst h1; subst h2; ext <;> simp
    · right; left; subst h1; subst h2; ext <;> simp
    · right; right; left; subst h1; subst h2; ext <;> simp
    · right; right; right; subst h1; subst h2; ext <;> simp
  have mem : ∀ w : HexCoord, ∀ b : Bool, hexL1 w p0 ≤ R → ((w, b) : HexVertex) ∈ ballCore p0 R :=
    fun w b hw => hw
  have bw : ∀ w : HexCoord, hexL1 w p0 ≤ R →
      BallAdj honeycomb (ballCore p0 R) (blackVertex w) (whiteVertex w) :=
    fun w hw => ⟨mem w true hw, mem w false hw, adj_black_white_same w⟩
  rcases hcases with rfl | rfl | rfl | rfl
  · -- east
    have e1 : BallAdj honeycomb (ballCore p0 R) (blackVertex p) (whiteVertex (p + (1, 0))) :=
      ⟨mem p true hp, mem _ false hq, adj_black_white_east p⟩
    have e2 := bw (p + (1, 0)) hq
    exact (Relation.ReflTransGen.single e1).tail (⟨e2.2.1, e2.1, e2.2.2.symm⟩)
  · -- west
    have e1 := bw p hp
    have e2 : BallAdj honeycomb (ballCore p0 R) (whiteVertex p) (blackVertex (p - (1, 0))) := by
      refine ⟨mem p false hp, mem _ true hq, ?_⟩
      have := adj_black_white_east (p - (1, 0))
      simpa using this.symm
    exact (Relation.ReflTransGen.single e1).tail e2
  · -- north
    have e1 := bw p hp
    have e2 : BallAdj honeycomb (ballCore p0 R) (whiteVertex p) (blackVertex (p + (0, 1))) := by
      refine ⟨mem p false hp, mem _ true hq, ?_⟩
      have := adj_black_white_south (p + (0, 1))
      simpa using this.symm
    exact (Relation.ReflTransGen.single e1).tail e2
  · -- south
    have e1 : BallAdj honeycomb (ballCore p0 R) (blackVertex p) (whiteVertex (p - (0, 1))) :=
      ⟨mem p true hp, mem _ false hq, adj_black_white_south p⟩
    have e2 := bw (p - (0, 1)) hq
    exact (Relation.ReflTransGen.single e1).tail (⟨e2.2.1, e2.1, e2.2.2.symm⟩)

theorem ballCore_black_rtg (p0 : HexCoord) (R : ℤ) :
    ∀ k : ℕ, ∀ p : HexCoord, hexL1 p p0 = k → (k : ℤ) ≤ R →
      Relation.ReflTransGen (BallAdj honeycomb (ballCore p0 R)) (blackVertex p0) (blackVertex p) := by
  intro k
  induction k with
  | zero =>
      intro p hp _
      have : p = p0 := by
        unfold hexL1 at hp
        rcases p with ⟨a, b⟩; rcases p0 with ⟨c, d⟩
        simp only at hp
        have h1 : |a - c| = 0 := by
          have := abs_nonneg (a - c); have := abs_nonneg (b - d); simp at hp; omega
        have h2 : |b - d| = 0 := by
          have := abs_nonneg (a - c); have := abs_nonneg (b - d); simp at hp; omega
        rw [abs_eq_zero] at h1 h2
        ext <;> simp <;> omega
      subst this
      exact Relation.ReflTransGen.refl
  | succ k ih =>
      intro p hp hk
      -- step towards `p0`
      obtain ⟨p', hp'1, hp'2⟩ : ∃ p' : HexCoord, hexL1 p' p0 = k ∧ hexL1 p p' = 1 := by
        unfold hexL1 at hp ⊢
        rcases p with ⟨a, b⟩; rcases p0 with ⟨c, d⟩
        simp only at hp ⊢
        by_cases h1 : a = c
        · by_cases h2 : b = d
          · subst h1; subst h2; exfalso; simp at hp; omega
          · by_cases h3 : b > d
            · refine ⟨(a, b - 1), ?_, ?_⟩ <;> simp <;>
                (rcases abs_cases (a - c) with ⟨x, _⟩ | ⟨x, _⟩ <;>
                 rcases abs_cases (b - d) with ⟨y, _⟩ | ⟨y, _⟩ <;>
                 rcases abs_cases (b - 1 - d) with ⟨z, _⟩ | ⟨z, _⟩ <;>
                 omega)
            · refine ⟨(a, b + 1), ?_, ?_⟩ <;> simp <;>
                (rcases abs_cases (a - c) with ⟨x, _⟩ | ⟨x, _⟩ <;>
                 rcases abs_cases (b - d) with ⟨y, _⟩ | ⟨y, _⟩ <;>
                 rcases abs_cases (b + 1 - d) with ⟨z, _⟩ | ⟨z, _⟩ <;>
                 omega)
        · by_cases h3 : a > c
          · refine ⟨(a - 1, b), ?_, ?_⟩ <;> simp <;>
              (rcases abs_cases (a - c) with ⟨x, _⟩ | ⟨x, _⟩ <;>
               rcases abs_cases (b - d) with ⟨y, _⟩ | ⟨y, _⟩ <;>
               rcases abs_cases (a - 1 - c) with ⟨z, _⟩ | ⟨z, _⟩ <;>
               omega)
          · refine ⟨(a + 1, b), ?_, ?_⟩ <;> simp <;>
              (rcases abs_cases (a - c) with ⟨x, _⟩ | ⟨x, _⟩ <;>
               rcases abs_cases (b - d) with ⟨y, _⟩ | ⟨y, _⟩ <;>
               rcases abs_cases (a + 1 - c) with ⟨z, _⟩ | ⟨z, _⟩ <;>
               omega)
      have hk' : (k : ℤ) ≤ R := by omega
      refine (ih p' hp'1 hk').trans ?_
      refine ballCore_black_step p0 R p' p ?_ ?_ ?_
      · omega
      · have : hexL1 p p0 = ((k + 1 : ℕ) : ℤ) := hp
        omega
      · rw [hexL1_comm]; exact hp'2

/-- Every triangle of `ballSigma` is reachable from the root `(p0, black)` inside `ballSigma`. -/
theorem ballSigma_rtg {L : AddSubgroup HexCoord} (Mp : PeriodicHoneycombMatching L)
    (p0 : HexCoord) (R : ℤ) {v : HexVertex} (hv : v ∈ ballSigma Mp p0 R) :
    Relation.ReflTransGen (BallAdj honeycomb (ballSigma Mp p0 R)) (blackVertex p0) v := by
  have core : ∀ u ∈ ballCore p0 R,
      Relation.ReflTransGen (BallAdj honeycomb (ballSigma Mp p0 R)) (blackVertex p0) u := by
    intro u hu
    have hu' : hexL1 u.1 p0 ≤ R := hu
    have hb : Relation.ReflTransGen (BallAdj honeycomb (ballCore p0 R)) (blackVertex p0)
        (blackVertex u.1) := by
      refine ballCore_black_rtg p0 R (hexL1 u.1 p0).toNat u.1 ?_ ?_
      · exact (Int.toNat_of_nonneg (hexL1_nonneg _ _)).symm
      · have := Int.toNat_of_nonneg (hexL1_nonneg u.1 p0); omega
    have hb' := ballRtg_mono honeycomb (ballCore_subset_sigma Mp p0 R) hb
    rcases u with ⟨w, c⟩
    cases c
    · refine hb'.tail ⟨ballCore_subset_sigma Mp p0 R hu', ?_, adj_black_white_same w⟩
      exact ballCore_subset_sigma Mp p0 R (show hexL1 w p0 ≤ R from hu')
    · exact hb'
  rcases hv with hv | ⟨u, hu, rfl⟩
  · exact core v hv
  · exact (core u hu).tail (ballSigma_closed_adj Mp p0 R (ballCore_subset_sigma Mp p0 R hu))

end
end TiltedIsing.Impl.Interface
