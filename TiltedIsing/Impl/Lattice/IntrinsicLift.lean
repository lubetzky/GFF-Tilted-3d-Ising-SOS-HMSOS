-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLocality
public import TiltedIsing.Impl.Lozenge.TorusSectors

/-!
# Intrinsic lifts of connected torus patterns

The source step in the proof of Lemma 4.10 [`lem:periodic-locality`], is proved on the quotient honeycomb and its canonical stepped-surface lifts. A pattern is the
same finite set of quotient lozenges in both matchings.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lattice

open Lozenge
open Lozenge.TorusPatterns

/-- The triangle support of a finite quotient-lozenge pattern, expressed as a set so its
membership does not depend on a choice of decidable equality, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def torusLozengeSupport {L : AddSubgroup HexCoord}
    (P : Finset (Sym2 (QuotientHexVertex L))) : Set (QuotientHexVertex L) :=
  {v | ∃ e ∈ P, v ∈ e}

/-- A triangle in the support of a finite quotient-lozenge pattern.
See the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
abbrev TorusPatternVertex (L : AddSubgroup HexCoord)
    (P : Finset (Sym2 (QuotientHexVertex L))) :=
  {v : QuotientHexVertex L // v ∈ torusLozengeSupport P}

/-- Nonempty connected finite patterns of torus lozenges, with connectivity in
the induced quotient-honeycomb graph, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def IsConnectedTorusLozengePattern (L : AddSubgroup HexCoord)
    (P : Finset (Sym2 (QuotientHexVertex L))) : Prop :=
  (torusLozengeSupport P).Nonempty ∧
    ((quotientHoneycomb L).induce (torusLozengeSupport P)).Connected

/-- The physical sector `M_Γ` for a periodic matching: the canonical surface
period displacement on each diagonal period is the prescribed physical period
`Γ`, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def GammaCompatibleMatching (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) : Prop :=
  ∀ p : HexCoord,
    matchingPeriodHom M ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ =
      physicalPeriods n Θ₁ Θ₂ p

/-- The actual unit-face lift assigned to a quotient triangle by a periodic
matching. A white triangle uses the black endpoint of its matched lozenge.
See the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
noncomputable def torusPatternFaceLift {n Θ₁ Θ₂ : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : ℤ × ℤ × ℤ :=
  let a := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v
  matchingFaceCube M (if a.2 then a.1 else (M.mate a).1)

private def matchingHeightDifference {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (p : HexCoord) : ℤ :=
  matchingHeight N p - matchingHeight M p

private theorem matchingPeriodHom_eq_of_gammaCompatible (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : GammaCompatibleMatching n Θ₁ Θ₂ M)
    (hN : GammaCompatibleMatching n Θ₁ Θ₂ N)
    (t : diagonalLattice n Θ₁ Θ₂) :
    matchingPeriodHom M t = matchingPeriodHom N t := by
  obtain ⟨p, hp⟩ := t.property
  have ht : (⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ :
      diagonalLattice n Θ₁ Θ₂) = t := by
    apply Subtype.ext
    exact hp
  rw [← ht, hM p, hN p]

private theorem matchingHeightDifference_periodic (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : GammaCompatibleMatching n Θ₁ Θ₂ M)
    (hN : GammaCompatibleMatching n Θ₁ Θ₂ N)
    (t : diagonalLattice n Θ₁ Θ₂) (p : HexCoord) :
    matchingHeightDifference M N (p + t.val) = matchingHeightDifference M N p := by
  have hperiod := matchingPeriodHom_eq_of_gammaCompatible n Θ₁ Θ₂ M N hM hN t
  have hheight : matchingHeight M t.val = matchingHeight N t.val := by
    have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) hperiod
    exact h
  change matchingHeight N (p + t.val) - matchingHeight M (p + t.val) =
    matchingHeight N p - matchingHeight M p
  rw [matchingHeight_translate M t.val t.property p,
    matchingHeight_translate N t.val t.property p]
  rw [hheight]
  ring

private theorem matchingHeightDifference_eq_of_quotient (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : GammaCompatibleMatching n Θ₁ Θ₂ M)
    (hN : GammaCompatibleMatching n Θ₁ Θ₂ N)
    {a b : HexVertex} (hab : quotientHex (diagonalLattice n Θ₁ Θ₂) a =
      quotientHex (diagonalLattice n Θ₁ Θ₂) b) :
    matchingHeightDifference M N a.1 = matchingHeightDifference M N b.1 := by
  have hcoord := (quotientHex_eq_iff (diagonalLattice n Θ₁ Θ₂) a b).mp hab
  let t : diagonalLattice n Θ₁ Θ₂ := ⟨a.1 - b.1, hcoord.1⟩
  have hab' : a.1 = b.1 + t.val := by
    dsimp [t]
    abel
  rw [hab']
  exact matchingHeightDifference_periodic n Θ₁ Θ₂ M N hM hN t b.1

private theorem matchingHeightDifference_eq_of_black_adj {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (p : HexCoord) {b : HexVertex}
    (hab : honeycomb.Adj (blackVertex p) b)
    (ha : M.val (blackVertex p) = N.val (blackVertex p))
    (hb : M.val b = N.val b) :
    matchingHeightDifference M N p = matchingHeightDifference M N b.1 := by
  obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p b).mp hab
  fin_cases i
  · let q := p - (0, 1)
    have hq : q + (0, 1) = p := by dsimp [q]; ext <;> simp
    have hM := matchingHeight_north M q
    have hN := matchingHeight_north N q
    rw [hq] at hM hN
    have hchoice : M.val (whiteVertex q) = N.val (whiteVertex q) := by
      simpa [q, honeycombNeighborCoord] using hb
    change matchingHeight N p - matchingHeight M p =
      matchingHeight N q - matchingHeight M q
    rw [hM, hN]
    simp only [matchingNorthStep, ← hchoice]
    ring
  · have hM := matchingHeight_east M p
    have hN := matchingHeight_east N p
    have hchoice : M.val (blackVertex p) = N.val (blackVertex p) := ha
    change matchingHeight N p - matchingHeight M p =
      matchingHeight N (p + (1, 0)) - matchingHeight M (p + (1, 0))
    rw [hM, hN]
    simp only [matchingEastStep, ← ha]
    ring
  · rfl

private theorem matchingHeightDifference_eq_of_adj {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) {a b : HexVertex}
    (hab : honeycomb.Adj a b) (ha : M.val a = N.val a) (hb : M.val b = N.val b) :
    matchingHeightDifference M N a.1 = matchingHeightDifference M N b.1 := by
  cases a with
  | mk p color =>
    cases color with
    | true =>
      change matchingHeightDifference M N p = matchingHeightDifference M N b.1
      exact matchingHeightDifference_eq_of_black_adj M N p hab ha hb
    | false =>
      obtain ⟨i, hi⟩ := (honeycomb_adj_white_iff p b).mp hab
      subst b
      have hrev : honeycomb.Adj (blackVertex (honeycombWhiteNeighborCoord p i))
          (whiteVertex p) :=
        ((honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩).symm
      have h := matchingHeightDifference_eq_of_black_adj M N
        (honeycombWhiteNeighborCoord p i) hrev hb ha
      exact h.symm

private theorem torusPatternMate_eq (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (PM : TorusSurfacePattern M) (PN : TorusSurfacePattern N)
    (hPatterns : PM.val = PN.val)
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∈ torusLozengeSupport PM.val) :
    M.descend.mate v = N.descend.mate v := by
  classical
  change ∃ e ∈ PM.val, v ∈ e at hv
  rcases hv with ⟨e, he, hve⟩
  rcases Sym2.mem_iff_exists.mp hve with ⟨w, heq⟩
  have heN : e ∈ PN.val := by rw [← hPatterns]; exact he
  have hmemM : s(v, w) ∈ M.descend.subgraph.edgeSet := by
    simpa [heq] using PM.property e he
  have hmemN : s(v, w) ∈ N.descend.subgraph.edgeSet := by
    simpa [heq] using PN.property e heN
  have hAdjM : M.descend.subgraph.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp hmemM
  have hAdjN : N.descend.subgraph.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp hmemN
  change M.descend.mate v = w at hAdjM
  change N.descend.mate v = w at hAdjN
  exact hAdjM.trans hAdjN.symm

private theorem torusPattern_support_mate (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (PM : TorusSurfacePattern M)
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∈ torusLozengeSupport PM.val) :
    M.descend.mate v ∈ torusLozengeSupport PM.val := by
  classical
  change ∃ e ∈ PM.val, v ∈ e at hv
  rcases hv with ⟨e, he, hve⟩
  rcases Sym2.mem_iff_exists.mp hve with ⟨w, heq⟩
  have hmem : s(v, w) ∈ M.descend.subgraph.edgeSet := by
    simpa [heq] using PM.property e he
  have hAdj : M.descend.subgraph.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp hmem
  change M.descend.mate v = w at hAdj
  rw [hAdj]
  exact ⟨s(v, w), by simpa [heq] using he,
    Sym2.mem_iff_exists.mpr ⟨v, Sym2.eq_swap⟩⟩

private theorem torusMatchingChoice_eq_of_common_pattern (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (PM : TorusSurfacePattern M) (PN : TorusSurfacePattern N)
    (hPatterns : PM.val = PN.val)
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hv : v ∈ torusLozengeSupport PM.val) :
    M.descend.orientation v = N.descend.orientation v := by
  apply quotientNeighbor_injective_positive n Θ₁ Θ₂ v
  calc
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v (M.descend.orientation v) =
        M.descend.mate v := (M.descend.orientation_spec v).symm
    _ = N.descend.mate v := torusPatternMate_eq n Θ₁ Θ₂ M N PM PN hPatterns hv
    _ = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v (N.descend.orientation v) :=
      N.descend.orientation_spec v

private theorem torusMatchingChoice_eq_of_quotient (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hchoice : M.descend.orientation v = N.descend.orientation v)
    (a : HexVertex) (ha : quotientHex (diagonalLattice n Θ₁ Θ₂) a = v) :
    M.val a = N.val a := by
  let r := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v
  have hr : quotientHex (diagonalLattice n Θ₁ Θ₂) r = v :=
    quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) v
  have hrepM := M.descend_orientation_of_injective
    (quotientNeighbor_injective_positive n Θ₁ Θ₂) v
  have hrepN := N.descend_orientation_of_injective
    (quotientNeighbor_injective_positive n Θ₁ Θ₂) v
  have hrep : M.val r = N.val r := by
    dsimp [r]
    rw [← hrepM, hchoice, hrepN]
  have hquot := (quotientHex_eq_iff (diagonalLattice n Θ₁ Θ₂) a r).mp (ha.trans hr.symm)
  have hmove : translateHex (a.1-r.1) r = a := by
    rcases a with ⟨pa, ba⟩
    rcases r with ⟨pr, br⟩
    apply Prod.ext
    · dsimp [translateHex]
      abel
    · simpa [translateHex] using hquot.2.symm
  have hMmove := M.choice_translate (a.1-r.1) hquot.1 r
  have hNmove := N.choice_translate (a.1-r.1) hquot.1 r
  rw [hmove] at hMmove hNmove
  exact hMmove.trans (hrep.trans hNmove.symm)

private theorem matchingFaceCube_translate_of_heightDifference {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (p : HexCoord) (k : ℤ)
    (hchoice : M.val (blackVertex p) = N.val (blackVertex p))
    (hheight : matchingHeightDifference M N p = k) :
    matchingFaceCube N p = matchingFaceCube M p + (k, k, k) := by
  have hheight' : matchingHeight N p = matchingHeight M p + k := by
    dsimp [matchingHeightDifference] at hheight
    omega
  unfold matchingFaceCube matchingCube
  rw [← hchoice, hheight']
  ext <;> dsimp <;> ring

/-- For a connected pattern shared by two `Γ`-compatible tilings, the canonical
surface lifts agree up to one common diagonal translation. The same statement
records uniqueness of physical closed-path displacements and invariance of every
translation-invariant defect count, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem intrinsicLift (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : GammaCompatibleMatching n Θ₁ Θ₂ M)
    (hN : GammaCompatibleMatching n Θ₁ Θ₂ N)
    (PM : TorusSurfacePattern M) (PN : TorusSurfacePattern N)
    (hPatterns : PM.val = PN.val)
    (hConnected : IsConnectedTorusLozengePattern (diagonalLattice n Θ₁ Θ₂) PM.val) :
    (∃ k : ℤ, ∀ v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂) PM.val,
      torusPatternFaceLift N v = torusPatternFaceLift M v + (k, k, k)) ∧
    (∀ u w : ℤ × ℤ × ℤ, u ∈ physicalLattice n Θ₁ Θ₂ →
      w ∈ physicalLattice n Θ₁ Θ₂ → diagonalProjection u = diagonalProjection w → u = w) ∧
    (∀ (F : (TorusPatternVertex (diagonalLattice n Θ₁ Θ₂) PM.val →
        ℤ × ℤ × ℤ) → ℕ),
      (∀ k f, F (fun v => f v + (k, k, k)) = F f) →
      F (fun v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂) PM.val =>
        torusPatternFaceLift N (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
        F (fun v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂) PM.val =>
          torusPatternFaceLift M (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) := by
  classical
  let P := PM.val
  let S := torusLozengeSupport P
  let L := diagonalLattice n Θ₁ Θ₂
  have hchoice : ∀ v : QuotientHexVertex L, v ∈ S →
      M.descend.orientation v = N.descend.orientation v := by
    intro v hv
    exact torusMatchingChoice_eq_of_common_pattern n Θ₁ Θ₂ M N PM PN hPatterns hv
  have hplaneChoice : ∀ (v : QuotientHexVertex L) (hv : v ∈ S) (a : HexVertex),
      quotientHex L a = v → M.val a = N.val a := by
    intro v hv a ha
    exact torusMatchingChoice_eq_of_quotient n Θ₁ Θ₂ M N v (hchoice v hv) a ha
  obtain ⟨x, hx⟩ := hConnected.1
  let v₀ : TorusPatternVertex L P := ⟨x, hx⟩
  have hstep : ∀ {u v : TorusPatternVertex L P},
      ((quotientHoneycomb L).induce (S : Set (QuotientHexVertex L))).Adj u v →
        matchingHeightDifference M N
          (quotientHexRepresentative L u).1 =
        matchingHeightDifference M N
          (quotientHexRepresentative L v).1 := by
    intro u v huv
    have huv' : (quotientHoneycomb L).Adj (u : QuotientHexVertex L)
        (v : QuotientHexVertex L) := huv
    obtain ⟨a, b, ha, hb, hab⟩ :=
      (quotientHoneycomb_adj_iff L (u : QuotientHexVertex L)
        (v : QuotientHexVertex L)).mp huv'
    have hca := hplaneChoice u u.property a ha
    have hcb := hplaneChoice v v.property b hb
    calc
      matchingHeightDifference M N (quotientHexRepresentative L u).1 =
          matchingHeightDifference M N a.1 :=
      matchingHeightDifference_eq_of_quotient n Θ₁ Θ₂ M N hM hN
          ((quotientHexRepresentative_spec L u).trans ha.symm)
      _ = matchingHeightDifference M N b.1 :=
        matchingHeightDifference_eq_of_adj M N hab hca hcb
      _ = matchingHeightDifference M N (quotientHexRepresentative L v).1 :=
        (matchingHeightDifference_eq_of_quotient n Θ₁ Θ₂ M N hM hN
          ((quotientHexRepresentative_spec L v).trans hb.symm)).symm
  have hwalk : ∀ {u v : TorusPatternVertex L P}
      (p : ((quotientHoneycomb L).induce (S : Set (QuotientHexVertex L))).Walk u v),
        matchingHeightDifference M N (quotientHexRepresentative L u).1 =
          matchingHeightDifference M N (quotientHexRepresentative L v).1 := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u v w huv p ih => exact (hstep huv).trans ih
  have hbase : ∀ v : TorusPatternVertex L P,
      matchingHeightDifference M N (quotientHexRepresentative L v).1 =
        matchingHeightDifference M N (quotientHexRepresentative L v₀).1 := by
    intro v
    obtain ⟨p⟩ := hConnected.2 v v₀
    exact hwalk p
  let k := matchingHeightDifference M N (quotientHexRepresentative L v₀).1
  have hface : ∀ v : TorusPatternVertex L P,
      torusPatternFaceLift N v = torusPatternFaceLift M v + (k, k, k) := by
    intro v
    let a := quotientHexRepresentative L v
    have ha : quotientHex L a = v := quotientHexRepresentative_spec L v
    have hchoiceA := hplaneChoice v v.property a ha
    have hmateA : M.mate a = N.mate a := by
      exact congrArg (fun i => lozengeNeighbor a i) hchoiceA
    change matchingFaceCube N (if a.2 then a.1 else (N.mate a).1) =
      matchingFaceCube M (if a.2 then a.1 else (M.mate a).1) + (k, k, k)
    by_cases hblack : a.2
    · have hAnchorHeight : matchingHeightDifference M N a.1 = k := by
        simpa [a, v₀, k] using hbase v
      have hChoiceAnchor : M.val (blackVertex a.1) = N.val (blackVertex a.1) := by
        have hA : a = blackVertex a.1 := by
          apply Prod.ext
          · rfl
          · exact hblack
        rw [← hA]
        exact hchoiceA
      have hface' := matchingFaceCube_translate_of_heightDifference M N a.1 k
        hChoiceAnchor hAnchorHeight
      simpa only [if_pos hblack] using hface'
    · have hmateSupport : M.descend.mate v ∈ S :=
        torusPattern_support_mate n Θ₁ Θ₂ M PM v.property
      let w : TorusPatternVertex L P := ⟨M.descend.mate v, hmateSupport⟩
      have hrep := M.descend_orientation_of_injective
        (quotientNeighbor_injective_positive n Θ₁ Θ₂) v
      have hdesc : M.descend.mate v =
          quotientNeighbor L v (M.val a) := by
        have hrep' : M.descend.orientation v = M.val a := by
          simpa [a] using hrep
        calc
          M.descend.mate v = quotientNeighbor L v (M.descend.orientation v) :=
            M.descend.orientation_spec v
          _ = quotientNeighbor L v (M.val a) := by
            exact congrArg (quotientNeighbor L v) hrep'
      have hqm : quotientHex L (M.mate a) = M.descend.mate v := by
        have hstep := quotientNeighbor_mk L a (M.val a)
        rw [ha] at hstep
        exact hstep.symm.trans hdesc.symm
      have hqrep : quotientHex L (quotientHexRepresentative L (M.descend.mate v)) =
          M.descend.mate v := quotientHexRepresentative_spec L _
      have hq : quotientHex L (M.mate a) =
          quotientHex L (quotientHexRepresentative L (M.descend.mate v)) :=
        hqm.trans hqrep.symm
      have hAnchorHeight : matchingHeightDifference M N (M.mate a).1 = k := by
        have hb := hbase w
        have hheight := matchingHeightDifference_eq_of_quotient n Θ₁ Θ₂ M N hM hN hq
        simpa [v₀, k, w] using hheight.trans hb
      have hChoiceAnchor : M.val (blackVertex (M.mate a).1) =
          N.val (blackVertex (M.mate a).1) := by
        have h := hplaneChoice (M.descend.mate v) hmateSupport (M.mate a) hqm
        have hfalse : a.2 = false := by
          cases hc : a.2 <;> simp_all
        have hcolor : (M.mate a).2 = true := by
          simp [PeriodicHoneycombMatching.mate, lozengeNeighbor, hfalse, blackVertex]
        have hA : M.mate a = blackVertex (M.mate a).1 := by
          apply Prod.ext
          · rfl
          · exact hcolor
        rw [hA] at h
        exact h
      have hface' := matchingFaceCube_translate_of_heightDifference M N
        (M.mate a).1 k hChoiceAnchor hAnchorHeight
      simpa only [if_neg hblack, hmateA] using hface'
  refine ⟨⟨k, hface⟩, ?_, ?_⟩
  · intro u w hu hw hproj
    exact (diagonalProjection_injOn n Θ₁ Θ₂) hu hw hproj
  · intro F hF
    have hfun : (fun v : TorusPatternVertex L P =>
        torusPatternFaceLift N (v : QuotientHexVertex L)) =
        fun v : TorusPatternVertex L P =>
          torusPatternFaceLift M (v : QuotientHexVertex L) + (k, k, k) :=
      funext hface
    rw [hfun]
    exact hF k (fun v : TorusPatternVertex L P =>
      torusPatternFaceLift M (v : QuotientHexVertex L))

end TiltedIsing.Impl.Lattice

end
