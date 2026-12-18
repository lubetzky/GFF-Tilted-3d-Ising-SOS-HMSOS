-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijection

/-! # Quotient bijection for diagonal rooting, the proof of Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

private theorem diagonalSurfaceHeight_east_bounds (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    diagonalSurfaceHeight σ p - 1 ≤ diagonalSurfaceHeight σ (p + (1, 0)) ∧
      diagonalSurfaceHeight σ (p + (1, 0)) ≤ diagonalSurfaceHeight σ p := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  change q p - 1 ≤ q (p + (1, 0)) ∧ q (p + (1, 0)) ≤ q p
  constructor
  · by_contra hlt
    have hbelow : q (p + (1, 0)) < q p - 1 := by omega
    have htrue' : q p - 1 < q p := by omega
    have htrue : diagonalSurfaceFiber σ p (q p - 1) = true :=
      (hcut p (q p - 1)).2 (by simpa [q] using htrue')
    have hstep := hmono (matchingCube p (q p - 1)) 1 htrue
    have hstep' := hmono (matchingCube p (q p - 1) - TiltedIsing.unitVec 1) 2 hstep
    have heq : matchingCube p (q p - 1) - TiltedIsing.unitVec 1 -
        TiltedIsing.unitVec 2 = matchingCube (p + (1, 0)) (q p - 2) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep'
    have hfalse' : ¬ (q p - 2 < q (p + (1, 0))) := by omega
    have hfalse := (hcut (p + (1, 0)) (q p - 2)).not.mpr
      (by simpa [q] using hfalse')
    change ¬ σ (matchingCube (p + (1, 0)) (q p - 2)) = true at hfalse
    exact hfalse hstep'
  · by_contra hlt
    have habove : q p < q (p + (1, 0)) := by omega
    have htrue : diagonalSurfaceFiber σ (p + (1, 0)) (q p) = true :=
      (hcut (p + (1, 0)) (q p)).2 (by simpa [q] using habove)
    have hstep := hmono (matchingCube (p + (1, 0)) (q p)) 0 htrue
    have heq : matchingCube (p + (1, 0)) (q p) - TiltedIsing.unitVec 0 =
        matchingCube p (q p) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep
    have hnot : ¬ (q p < q p) := by omega
    have hfalse := (hcut p (q p)).not.mpr (by simpa [q] using hnot)
    change ¬ σ (matchingCube p (q p)) = true at hfalse
    exact hfalse hstep
private theorem diagonalSurfaceHeight_north_bounds (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    diagonalSurfaceHeight σ p - 1 ≤ diagonalSurfaceHeight σ (p + (0, 1)) ∧
      diagonalSurfaceHeight σ (p + (0, 1)) ≤ diagonalSurfaceHeight σ p := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  change q p - 1 ≤ q (p + (0, 1)) ∧ q (p + (0, 1)) ≤ q p
  constructor
  · by_contra hlt
    have hbelow : q (p + (0, 1)) < q p - 1 := by omega
    have htrue' : q p - 1 < q p := by omega
    have htrue : diagonalSurfaceFiber σ p (q p - 1) = true :=
      (hcut p (q p - 1)).2 (by simpa [q] using htrue')
    have hstep := hmono (matchingCube p (q p - 1)) 0 htrue
    have hstep' := hmono (matchingCube p (q p - 1) - TiltedIsing.unitVec 0) 2 hstep
    have heq : matchingCube p (q p - 1) - TiltedIsing.unitVec 0 -
        TiltedIsing.unitVec 2 = matchingCube (p + (0, 1)) (q p - 2) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep'
    have hfalse' : ¬ (q p - 2 < q (p + (0, 1))) := by omega
    have hfalse := (hcut (p + (0, 1)) (q p - 2)).not.mpr
      (by simpa [q] using hfalse')
    change ¬ σ (matchingCube (p + (0, 1)) (q p - 2)) = true at hfalse
    exact hfalse hstep'
  · by_contra hlt
    have habove : q p < q (p + (0, 1)) := by omega
    have htrue : diagonalSurfaceFiber σ (p + (0, 1)) (q p) = true :=
      (hcut (p + (0, 1)) (q p)).2 (by simpa [q] using habove)
    have hstep := hmono (matchingCube (p + (0, 1)) (q p)) 1 htrue
    have heq : matchingCube (p + (0, 1)) (q p) - TiltedIsing.unitVec 1 =
        matchingCube p (q p) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep
    have hnot : ¬ (q p < q p) := by omega
    have hfalse := (hcut p (q p)).not.mpr (by simpa [q] using hnot)
    change ¬ σ (matchingCube p (q p)) = true at hfalse
    exact hfalse hstep
private theorem diagonalSurfaceEdge0_mem_iff (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    (blackVertex p, whiteVertex (p - (0, 1))) ∈ surfacePlaquetteImage σ ↔
      diagonalSurfaceHeight σ (p + (1, 0)) = diagonalSurfaceHeight σ p - 1 := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  have hb := diagonalSurfaceHeight_east_bounds σ hmono hends p
  constructor
  · intro he
    obtain ⟨⟨⟨c, i⟩, hc⟩, hEdge⟩ := Set.mem_range.mp he
    have hi : i = 0 := by
      have h := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) hEdge
      calc
        i = edgeOrientation (plaquetteEdge c i).1 (plaquetteEdge c i).2 :=
          (plaquetteEdge_orientation c i).symm
        _ = edgeOrientation (blackVertex p) (whiteVertex (p - (0, 1))) := by
          simpa [surfacePlaquetteEdge] using h
        _ = 0 := by
          simpa [honeycombNeighborCoord] using edgeOrientation_blackNeighbor p 0
    subst i
    have hdiag : diagProj c = p := by
      have h := congrArg (fun e : HexVertex × HexVertex => e.1) hEdge
      change blackVertex (diagProj c) = blackVertex p at h
      exact congrArg Prod.fst h
    have hcEq : c = matchingCube p c.2.2 := by
      rcases c with ⟨x, y, z⟩
      change (x - z, y - z) = p at hdiag
      rcases p with ⟨a, b⟩
      simp only [Prod.mk.injEq] at hdiag
      ext <;> simp [matchingCube] <;> omega
    rw [hcEq] at hc
    have htrue' : c.2.2 < q p := by
      have ht := (hcut p c.2.2).1 hc.1
      simpa [q] using ht
    have hfalse' : ¬ c.2.2 < q (p + (1, 0)) := by
      intro hlt
      have ht := (hcut (p + (1, 0)) c.2.2).2 hlt
      change σ (matchingCube (p + (1, 0)) c.2.2) = true at ht
      have heq' : matchingCube (p + (1, 0)) c.2.2 =
          matchingCube p c.2.2 + TiltedIsing.unitVec 0 := by
        ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
      rw [heq', hc.2] at ht
      cases ht
    have hq : q (p + (1, 0)) = q p - 1 := by
      dsimp [q] at htrue' hfalse' hb ⊢
      omega
    exact hq
  · intro hdrop
    let k := q p - 1
    have hface : IsSurfacePlaquette σ (matchingCube p k) 0 := by
      constructor
      · have hlt : k < q p := by dsimp [k]; omega
        have ht := (hcut p k).2 (by simpa [q] using hlt)
        simpa [diagonalSurfaceFiber, k, matchingCube] using ht
      · have hdrop' : q (p + (1, 0)) = q p - 1 := by simpa [q] using hdrop
        have hlt : ¬ k < q (p + (1, 0)) := by rw [hdrop']; dsimp [k]; omega
        have ht := (hcut (p + (1, 0)) k).not.mpr (by simpa [q] using hlt)
        have heq : matchingCube p k + TiltedIsing.unitVec 0 =
            matchingCube (p + (1, 0)) k := by
          ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
        simpa [diagonalSurfaceFiber, heq] using ht
    refine ⟨⟨⟨matchingCube p k, 0⟩, hface⟩, ?_⟩
    simp [surfacePlaquetteEdge, plaquetteEdge, matchingCube, diagProj, k,
      blackVertex, whiteVertex]
private theorem diagonalSurfaceEdge1_mem_iff (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    (blackVertex (p - (1, 0)), whiteVertex p) ∈ surfacePlaquetteImage σ ↔
      diagonalSurfaceHeight σ (p + (0, 1)) = diagonalSurfaceHeight σ p - 1 := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  have hb := diagonalSurfaceHeight_north_bounds σ hmono hends p
  constructor
  · intro he
    obtain ⟨⟨⟨c, i⟩, hc⟩, hEdge⟩ := Set.mem_range.mp he
    have hi : i = 1 := by
      have h := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) hEdge
      calc
        i = edgeOrientation (plaquetteEdge c i).1 (plaquetteEdge c i).2 :=
          (plaquetteEdge_orientation c i).symm
        _ = edgeOrientation (blackVertex (p - (1, 0))) (whiteVertex p) := by
          simpa [surfacePlaquetteEdge] using h
        _ = 1 := by
          have hp : p - (1, 0) + (1, 0) = p := by ext <;> simp <;> omega
          have hbase := edgeOrientation_blackNeighbor (p - (1, 0)) 1
          change edgeOrientation (blackVertex (p - (1, 0)))
            (whiteVertex (p - (1, 0) + (1, 0))) = 1 at hbase
          rw [hp] at hbase
          exact hbase
    subst i
    have hdiag : diagProj c = p := by
      have h := congrArg (fun e : HexVertex × HexVertex => e.2) hEdge
      change whiteVertex (diagProj c) = whiteVertex p at h
      have h' := congrArg Prod.fst h
      exact h'
    have hcEq : c = matchingCube p c.2.2 := by
      rcases c with ⟨x, y, z⟩
      change (x - z, y - z) = p at hdiag
      rcases p with ⟨a, b⟩
      simp only [Prod.mk.injEq] at hdiag
      ext <;> simp [matchingCube] <;> omega
    rw [hcEq] at hc
    have htrue' : c.2.2 < q p := by
      have ht := (hcut p c.2.2).1 hc.1
      simpa [q] using ht
    have hfalse' : ¬ c.2.2 < q (p + (0, 1)) := by
      intro hlt
      have ht := (hcut (p + (0, 1)) c.2.2).2 hlt
      change σ (matchingCube (p + (0, 1)) c.2.2) = true at ht
      have heq' : matchingCube (p + (0, 1)) c.2.2 =
          matchingCube p c.2.2 + TiltedIsing.unitVec 1 := by
        ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
      rw [heq', hc.2] at ht
      cases ht
    have hq : q (p + (0, 1)) = q p - 1 := by
      dsimp [q] at htrue' hfalse' hb ⊢
      omega
    exact hq
  · intro hdrop
    let k := q p - 1
    have hface : IsSurfacePlaquette σ (matchingCube p k) 1 := by
      constructor
      · have hlt : k < q p := by dsimp [k]; omega
        have ht := (hcut p k).2 (by simpa [q] using hlt)
        simpa [diagonalSurfaceFiber, k, matchingCube] using ht
      · have hdrop' : q (p + (0, 1)) = q p - 1 := by simpa [q] using hdrop
        have hlt : ¬ k < q (p + (0, 1)) := by rw [hdrop']; dsimp [k]; omega
        have ht := (hcut (p + (0, 1)) k).not.mpr (by simpa [q] using hlt)
        have heq : matchingCube p k + TiltedIsing.unitVec 1 =
            matchingCube (p + (0, 1)) k := by
          ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
        simpa [diagonalSurfaceFiber, heq] using ht
    refine ⟨⟨⟨matchingCube p k, 1⟩, hface⟩, ?_⟩
    simp [surfacePlaquetteEdge, plaquetteEdge, matchingCube, diagProj, k,
      blackVertex, whiteVertex]
private theorem rootingT1_edge0_iff_choice (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (p : HexCoord) :
    (blackVertex p, whiteVertex (p - (0, 1))) ∈
      surfacePlaquetteImage (rootingT1Config H) ↔
        (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH).val (blackVertex p) = 0 := by
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  let S := surfacePlaquetteImage (rootingT1Config H)
  have hImage : S = Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) := by
    calc
      S = surfacePlaquetteImage (matchingSurface P) :=
        (rootingT1PeriodicMatching_surfaceImage n Θ₁ Θ₂ H hH).symm
      _ = Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) :=
        matchingSurface_image P
  constructor
  · intro he
    have he' : (blackVertex p, whiteVertex (p - (0, 1))) ∈
        Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) := by
      rw [← hImage]
      exact he
    obtain ⟨q, hq⟩ := Set.mem_range.mp he'
    have hqp : q = p := by
      have h := congrArg Prod.fst (congrArg Prod.fst hq)
      simpa [blackVertex] using h
    subst q
    have hm := congrArg Prod.snd hq
    apply lozengeNeighbor_injective (blackVertex p)
    change lozengeNeighbor (blackVertex p) (P.val (blackVertex p)) =
      lozengeNeighbor (blackVertex p) 0
    simpa [PeriodicHoneycombMatching.mate, lozengeNeighbor,
      honeycombNeighborCoord, blackVertex, whiteVertex] using hm
  · intro hzero
    have hm : P.mate (blackVertex p) = whiteVertex (p - (0, 1)) := by
      change lozengeNeighbor (blackVertex p) (P.val (blackVertex p)) = _
      rw [hzero]
      rfl
    have hrange : (blackVertex p, whiteVertex (p - (0, 1))) ∈
        Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) :=
      ⟨p, Prod.ext rfl hm⟩
    rw [← hImage] at hrange
    exact hrange
private theorem rootingT1_edge1_iff_choice (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (p : HexCoord) :
    (blackVertex (p - (1, 0)), whiteVertex p) ∈
      surfacePlaquetteImage (rootingT1Config H) ↔
        (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH).val
          (blackVertex (p - (1, 0))) = 1 := by
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  let S := surfacePlaquetteImage (rootingT1Config H)
  have hImage : S = Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) := by
    calc
      S = surfacePlaquetteImage (matchingSurface P) :=
        (rootingT1PeriodicMatching_surfaceImage n Θ₁ Θ₂ H hH).symm
      _ = Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) :=
        matchingSurface_image P
  constructor
  · intro he
    have he' : (blackVertex (p - (1, 0)), whiteVertex p) ∈
        Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) := by
      rw [← hImage]
      exact he
    obtain ⟨q, hq⟩ := Set.mem_range.mp he'
    have hqp : q = p - (1, 0) := by
      have h := congrArg Prod.fst (congrArg Prod.fst hq)
      simpa [blackVertex] using h
    subst q
    have hm := congrArg Prod.snd hq
    apply lozengeNeighbor_injective (blackVertex (p - (1, 0)))
    change lozengeNeighbor (blackVertex (p - (1, 0)))
        (P.val (blackVertex (p - (1, 0)))) =
      lozengeNeighbor (blackVertex (p - (1, 0))) 1
    simpa [PeriodicHoneycombMatching.mate, lozengeNeighbor,
      honeycombNeighborCoord, blackVertex, whiteVertex] using hm
  · intro hone
    have hm : P.mate (blackVertex (p - (1, 0))) = whiteVertex p := by
      change lozengeNeighbor (blackVertex (p - (1, 0)))
          (P.val (blackVertex (p - (1, 0)))) = _
      have hp : p - (1, 0) + (1, 0) = p := by ext <;> simp <;> omega
      rw [hone]
      simp [lozengeNeighbor, honeycombNeighborCoord, hp, blackVertex, whiteVertex]
    have hrange : (blackVertex (p - (1, 0)), whiteVertex p) ∈
        Set.range (fun q : HexCoord => (blackVertex q, P.mate (blackVertex q))) :=
      ⟨p - (1, 0), Prod.ext rfl hm⟩
    rw [← hImage] at hrange
    exact hrange
private theorem rootingT1_matchingHeight_east (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (p : HexCoord) :
    matchingHeight (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH) (p + (1, 0)) =
      matchingHeight (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH) p +
        diagonalSurfaceHeight (rootingT1Config H) (p + (1, 0)) -
          diagonalSurfaceHeight (rootingT1Config H) p := by
  let σ := rootingT1Config H
  let q := diagonalSurfaceHeight σ
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  have hmono := (rootingT1_surface_conditions n Θ₁ Θ₂ H hH).1
  obtain ⟨M, hcfg⟩ := rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  have hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p) := by
    intro p
    exact diagonalSurfaceFiber_hasEnds n Θ₁ Θ₂ M σ hcfg hmono p
  have hdrop := diagonalSurfaceEdge0_mem_iff σ hmono hends p
  have hchoice := rootingT1_edge0_iff_choice n Θ₁ Θ₂ H hH p
  have hstep : matchingEastStep P p = q (p + (1, 0)) - q p := by
    unfold matchingEastStep
    by_cases hd : q (p + (1, 0)) = q p - 1
    · have hzero : P.val (blackVertex p) = 0 := by
        apply hchoice.mp
        apply hdrop.mpr
        simpa [q] using hd
      simp [hzero, hd]
    · have hzero : P.val (blackVertex p) ≠ 0 := by
        intro hz
        apply hd
        apply hdrop.mp
        apply hchoice.mpr hz
      have hsame : q (p + (1, 0)) - q p = 0 := by
        have hb := diagonalSurfaceHeight_east_bounds σ hmono hends p
        dsimp [q] at hb hd ⊢
        omega
      simp [hzero, hsame]
  rw [matchingHeight_east, hstep]
  dsimp [q]
  ring
private theorem rootingT1_matchingHeight_north (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (p : HexCoord) :
    matchingHeight (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH) (p + (0, 1)) =
      matchingHeight (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH) p +
        diagonalSurfaceHeight (rootingT1Config H) (p + (0, 1)) -
          diagonalSurfaceHeight (rootingT1Config H) p := by
  let σ := rootingT1Config H
  let q := diagonalSurfaceHeight σ
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  have hmono := (rootingT1_surface_conditions n Θ₁ Θ₂ H hH).1
  obtain ⟨M, hcfg⟩ := rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  have hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p) := by
    intro p
    exact diagonalSurfaceFiber_hasEnds n Θ₁ Θ₂ M σ hcfg hmono p
  have hdrop := diagonalSurfaceEdge1_mem_iff σ hmono hends p
  have hchoice := rootingT1_edge1_iff_choice n Θ₁ Θ₂ H hH p
  have hwhite : P.val (whiteVertex p) = 1 ↔
      P.val (blackVertex (p - (1, 0))) = 1 := by
    have hp : p - (1, 0) + (1, 0) = p := by ext <;> simp <;> omega
    have h := P.choice_neighbor_iff (blackVertex (p - (1, 0))) 1
    change P.val (whiteVertex (p - (1, 0) + (1, 0))) = 1 ↔
      P.val (blackVertex (p - (1, 0))) = 1 at h
    rw [hp] at h
    exact h
  have hstep : matchingNorthStep P p = q (p + (0, 1)) - q p := by
    unfold matchingNorthStep
    by_cases hd : q (p + (0, 1)) = q p - 1
    · have hone : P.val (whiteVertex p) = 1 := by
        apply hwhite.mpr
        apply hchoice.mp
        apply hdrop.mpr
        simpa [q] using hd
      simp [hone, hd]
    · have hone : P.val (whiteVertex p) ≠ 1 := by
        intro hz
        apply hd
        apply hdrop.mp
        apply hchoice.mpr (hwhite.mp hz)
      have hsame : q (p + (0, 1)) - q p = 0 := by
        have hb := diagonalSurfaceHeight_north_bounds σ hmono hends p
        dsimp [q] at hb hd ⊢
        omega
      simp [hone, hsame]
  rw [matchingHeight_north, hstep]
  dsimp [q]
  ring
private theorem rootingT1_matchingHeight_eq_diagonalSection (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (p : HexCoord) :
    matchingHeight (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH) p =
      diagonalSurfaceHeight (rootingT1Config H) p -
        diagonalSurfaceHeight (rootingT1Config H) 0 := by
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  let q := diagonalSurfaceHeight (rootingT1Config H)
  have he : ∀ p, q (p + (1, 0)) = q p + matchingEastStep P p := by
    intro p
    have hm : matchingHeight P (p + (1, 0)) =
        matchingHeight P p + q (p + (1, 0)) - q p := by
      simpa [P, q] using rootingT1_matchingHeight_east n Θ₁ Θ₂ H hH p
    have hs := matchingHeight_east P p
    have heq := hm.symm.trans hs
    omega
  have hn : ∀ p, q (p + (0, 1)) = q p + matchingNorthStep P p := by
    intro p
    have hm : matchingHeight P (p + (0, 1)) =
        matchingHeight P p + q (p + (0, 1)) - q p := by
      simpa [P, q] using rootingT1_matchingHeight_north n Θ₁ Θ₂ H hH p
    have hs := matchingHeight_north P p
    have heq := hm.symm.trans hs
    omega
  have h := matchingHeight_unique P q
    he hn p
  dsimp [P, q] at h ⊢
  omega
/-- The reverse `T₁ H` matching has the physical period homomorphism (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1TorusTiling_mem_gammaCompatible (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    rootingT1TorusTiling n Θ₁ Θ₂ H hH ∈ gammaCompatible n Θ₁ Θ₂ := by
  let σ := rootingT1Config H
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  have hmono := (rootingT1_surface_conditions n Θ₁ Θ₂ H hH).1
  obtain ⟨M, hcfg⟩ := rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  have hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p) := by
    intro p
    exact diagonalSurfaceFiber_hasEnds n Θ₁ Θ₂ M σ hcfg hmono p
  change ∀ p, matchingPeriodHom
      (physicalMatchingEquiv n Θ₁ Θ₂ (rootingT1TorusTiling n Θ₁ Θ₂ H hH))
      ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ = physicalPeriods n Θ₁ Θ₂ p
  rw [physicalMatchingEquiv_rootingT1TorusTiling]
  intro p
  let t : diagonalLattice n Θ₁ Θ₂ :=
    ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  let v := physicalPeriods n Θ₁ Θ₂ p
  have hperiod : Function.Periodic σ v :=
    tiltedConfig_period_of_mem n Θ₁ Θ₂ M σ hcfg p
  have hfiber : diagonalSurfaceFiber σ (diagonalPeriods n Θ₁ Θ₂ p) =
      fun k => diagonalSurfaceFiber σ 0 (k - v.2.2) := by
    funext k
    have hc : matchingCube (diagonalPeriods n Θ₁ Θ₂ p) k =
        matchingCube 0 (k - v.2.2) + v := by
      ext <;> simp [matchingCube, diagonalPeriods_apply, physicalPeriods, v]
      <;> ring_nf
    change σ (matchingCube (diagonalPeriods n Θ₁ Θ₂ p) k) =
      σ (matchingCube 0 (k - v.2.2))
    rw [hc, hperiod]
  have hqshift : diagonalSurfaceHeight σ (diagonalPeriods n Θ₁ Θ₂ p) =
      diagonalSurfaceHeight σ 0 + v.2.2 := by
    change charge (diagonalSurfaceFiber σ (diagonalPeriods n Θ₁ Θ₂ p)) = _
    rw [hfiber]
    exact charge_shift (diagonalSurfaceFiber σ 0) (hends 0) v.2.2
  have hmh : matchingHeight P (diagonalPeriods n Θ₁ Θ₂ p) = v.2.2 := by
    rw [rootingT1_matchingHeight_eq_diagonalSection n Θ₁ Θ₂ H hH,
      hqshift]
    dsimp [σ, v, physicalPeriods]
    ring
  change (t.val.1 + matchingHeight P t.val, t.val.2 + matchingHeight P t.val,
    matchingHeight P t.val) = v
  rw [hmh]
  ext <;> simp [t, v, diagonalPeriods_apply, physicalPeriods] <;> ring_nf
/-- The T₁ surface of a physical height is the canonical matching surface translated by the diagonal amount given by its section charge (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1Config_eq_diagonalTranslate_matchingSurface (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    rootingT1Config H = physicalHmsosCubeTranslate
      (diagonalSurfaceHeight (rootingT1Config H) 0 - 1,
        diagonalSurfaceHeight (rootingT1Config H) 0 - 1,
        diagonalSurfaceHeight (rootingT1Config H) 0 - 1)
      (matchingSurface (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH)) := by
  let σ := rootingT1Config H
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  let s := diagonalSurfaceHeight σ 0 - 1
  have hmono := (rootingT1_surface_conditions n Θ₁ Θ₂ H hH).1
  obtain ⟨M, hcfg⟩ := rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  have hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p) := by
    intro p
    exact diagonalSurfaceFiber_hasEnds n Θ₁ Θ₂ M σ hcfg hmono p
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  have hheight (p : HexCoord) : diagonalSurfaceHeight σ p =
      matchingHeight P p + diagonalSurfaceHeight σ 0 := by
    have h := rootingT1_matchingHeight_eq_diagonalSection n Θ₁ Θ₂ H hH p
    dsimp [σ, P] at h ⊢
    omega
  funext c
  have hcoord : c = matchingCube (diagProj c) c.2.2 := by
    rcases c with ⟨x, y, z⟩
    ext <;> simp [matchingCube, diagProj] <;> omega
  rw [hcoord]
  let p := diagProj c
  let k := c.2.2
  have hshift : matchingCube p k - (s, s, s) = matchingCube p (k - s) := by
    ext <;> simp [matchingCube, p, k] <;> ring
  have hiff : σ (matchingCube p k) = true ↔
      physicalHmsosCubeTranslate (s, s, s) (matchingSurface P) (matchingCube p k) = true := by
    change diagonalSurfaceFiber σ p k = true ↔
      matchingSurface P (matchingCube p k - (s, s, s)) = true
    rw [hshift, hcut p k, matchingSurface_diagonal_ends, hheight p]
    simp only [decide_eq_true_eq]
    dsimp [s]
    omega
  have heq : σ (matchingCube p k) =
      physicalHmsosCubeTranslate (s, s, s) (matchingSurface P) (matchingCube p k) := by
    cases hσ : σ (matchingCube p k) with
    | false =>
      cases hτ : physicalHmsosCubeTranslate (s, s, s) (matchingSurface P)
          (matchingCube p k) with
      | false => rfl
      | true =>
        have h := hiff.mpr (by simp [hτ])
        rw [hσ] at h
        cases h
    | true =>
      cases hτ : physicalHmsosCubeTranslate (s, s, s) (matchingSurface P)
          (matchingCube p k) with
      | false =>
        have h := hiff.mp (by simp [hσ])
        rw [hτ] at h
        cases h
      | true => rfl
  exact heq
private theorem physicalHmsosTranslate_comp (v w : ℤ × ℤ × ℤ)
    (H : ℤ × ℤ → ℤ) :
    physicalHmsosTranslate v (physicalHmsosTranslate w H) =
      physicalHmsosTranslate (v + w) H := by
  funext x
  simp only [physicalHmsosTranslate]
  have hx : (x.1 - v.1 - w.1, x.2 - v.2.1 - w.2.1) =
      (x.1 - (v + w).1, x.2 - (v + w).2.1) := by
    ext <;> simp <;> ring
  rw [hx]
  simp only [Prod.snd_add]
  ring
private theorem physicalHmsosCubeTranslate_comp (v w : ℤ × ℤ × ℤ)
    (σ : Cube → Bool) :
    physicalHmsosCubeTranslate v (physicalHmsosCubeTranslate w σ) =
      physicalHmsosCubeTranslate (v + w) σ := by
  funext c
  simp only [physicalHmsosCubeTranslate]
  have hc : c - v - w = c - (v + w) := by
    ext <;> simp <;> ring
  rw [hc]
private theorem rootingPlaquetteEdge_translateCube (c v : Cube) (i : Fin 3) :
    plaquetteEdge (c + v) i =
      translateSurfaceEdge (diagProj v) (plaquetteEdge c i) := by
  have hp : diagProj (c + v) = diagProj c + diagProj v := by
    rcases c with ⟨x, y, z⟩
    rcases v with ⟨a, b, d⟩
    change (x + a - (z + d), y + b - (z + d)) =
      (x - z, y - z) + (a - d, b - d)
    ext <;> dsimp <;> omega
  have hb (p t : HexCoord) :
      translateHex t (blackVertex p) = blackVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  have hw (p t : HexCoord) :
      translateHex t (whiteVertex p) = whiteVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  fin_cases i <;>
    simp only [plaquetteEdge, translateSurfaceEdge, hp, hb, hw] <;>
    congr 1 <;> ext <;> simp [Prod.add_def] <;> abel
private theorem rootingTranslateSurfaceEdge_zero (e : HexVertex × HexVertex) :
    translateSurfaceEdge (0, 0) e = e := by
  rcases e with ⟨u, w⟩
  rcases u with ⟨p, bp⟩
  rcases w with ⟨q, bq⟩
  simp [translateSurfaceEdge, translateHex]
/-- Diagonal cube translation leaves the projected interface matching unchanged because its diagonal projection is zero (§6.2.3 [`sec:hmsos-rooting`]). -/
private theorem surfacePlaquetteImage_diagonalTranslate (σ : Cube → Bool) (k : ℤ) :
    surfacePlaquetteImage (physicalHmsosCubeTranslate (k, k, k) σ) =
      surfacePlaquetteImage σ := by
  have hproj : diagProj (k, k, k) = (0, 0) := by
    ext <;> simp [diagProj]
  apply Set.ext
  intro e
  constructor
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    let c₀ := c - (k, k, k)
    dsimp [IsSurfacePlaquette] at hc
    have hbase : σ c₀ = true := by
      simpa [physicalHmsosCubeTranslate, c₀] using hc.1
    have htop : σ (c₀ + TiltedIsing.unitVec i) = false := by
      have h := hc.2
      have hcoord : c + TiltedIsing.unitVec i - (k, k, k) =
          c₀ + TiltedIsing.unitVec i := by
        dsimp [c₀]
        abel
      rw [physicalHmsosCubeTranslate, hcoord] at h
      exact h
    have hshift : c₀ + (k, k, k) = c := by
      dsimp [c₀]
      abel
    have hedge : plaquetteEdge c i = plaquetteEdge c₀ i := by
      calc
        plaquetteEdge c i =
            translateSurfaceEdge (0, 0) (plaquetteEdge c₀ i) := by
          rw [← hshift, rootingPlaquetteEdge_translateCube, hproj]
        _ = plaquetteEdge c₀ i := rootingTranslateSurfaceEdge_zero _
    refine ⟨⟨⟨c₀, i⟩, ⟨hbase, htop⟩⟩, ?_⟩
    calc
      surfacePlaquetteEdge σ ⟨⟨c₀, i⟩, ⟨hbase, htop⟩⟩ = plaquetteEdge c₀ i := rfl
      _ = plaquetteEdge c i := hedge.symm
      _ = e := by simpa [surfacePlaquetteEdge] using he
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    let c₁ := c + (k, k, k)
    dsimp [IsSurfacePlaquette] at hc
    have hbase : physicalHmsosCubeTranslate (k, k, k) σ c₁ = true := by
      change σ (c₁ - (k, k, k)) = true
      have hcoord : c₁ - (k, k, k) = c := by
        dsimp [c₁]
        abel
      rw [hcoord]
      exact hc.1
    have htop : physicalHmsosCubeTranslate (k, k, k) σ
        (c₁ + TiltedIsing.unitVec i) = false := by
      change σ (c₁ + TiltedIsing.unitVec i - (k, k, k)) = false
      have hcoord : c₁ + TiltedIsing.unitVec i - (k, k, k) =
          c + TiltedIsing.unitVec i := by
        dsimp [c₁]
        abel
      rw [hcoord]
      exact hc.2
    have hedge : plaquetteEdge c₁ i = plaquetteEdge c i := by
      calc
        plaquetteEdge c₁ i =
            translateSurfaceEdge (0, 0) (plaquetteEdge c i) := by
          dsimp [c₁]
          rw [rootingPlaquetteEdge_translateCube, hproj]
        _ = plaquetteEdge c i := rootingTranslateSurfaceEdge_zero _
    refine ⟨⟨⟨c₁, i⟩, ⟨hbase, htop⟩⟩, ?_⟩
    calc
      surfacePlaquetteEdge (physicalHmsosCubeTranslate (k, k, k) σ)
          ⟨⟨c₁, i⟩, ⟨hbase, htop⟩⟩ = plaquetteEdge c₁ i := rfl
      _ = plaquetteEdge c i := hedge
      _ = e := by simpa [surfacePlaquetteEdge] using he
private theorem surfaceMate_eq_of_same_surface {S T : Set (HexVertex × HexVertex)}
    (hST : S = T) (hS : IsPerfectHoneycombMatching S)
    (hT : IsPerfectHoneycombMatching T) (v : HexVertex) :
    surfaceMate S hS v = surfaceMate T hT v := by
  subst T
  have hproof : hS = hT := Subsingleton.elim _ _
  subst hT
  rfl
/-- The torus tiling selected by `T₁` is invariant under the diagonal source action (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1TorusTiling_diagonalTranslate (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (k : ℤ) :
    rootingT1TorusTiling n Θ₁ Θ₂ (physicalHmsosTranslate (k, k, k) H)
        (by
          have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
            rw [physicalHmsosRootingClass_eq_periods]
            exact hH
          have htranslated := physicalHmsosTranslate_mem n Θ₁ Θ₂ H hclass (k, k, k)
          rwa [physicalHmsosRootingClass_eq_periods] at htranslated) =
      rootingT1TorusTiling n Θ₁ Θ₂ H hH := by
  apply (physicalMatchingEquiv n Θ₁ Θ₂).injective
  rw [physicalMatchingEquiv_rootingT1TorusTiling,
    physicalMatchingEquiv_rootingT1TorusTiling]
  apply Subtype.ext
  funext v
  have hclass := (physicalHmsos_class_identification n Θ₁ Θ₂ H).2
    (k, k, k) hH
  have himage := surfacePlaquetteImage_diagonalTranslate (rootingT1Config H) k
  have hT1 : rootingT1Config (physicalHmsosTranslate (k, k, k) H) =
      physicalHmsosCubeTranslate (k, k, k) (rootingT1Config H) := hclass.2
  have hset : surfacePlaquetteImage
      (rootingT1Config (physicalHmsosTranslate (k, k, k) H)) =
      surfacePlaquetteImage (rootingT1Config H) := by
    rw [hT1, himage]
  simp only [rootingT1PeriodicMatching, periodicMatchingOfMonotoneSurface,
    periodicMatchingOfSurface]
  apply congrArg (edgeOrientation v)
  exact surfaceMate_eq_of_same_surface hset _ _ v
/-- Every diagonal translation class has a representative whose T₁ output is the selected volume-window lift of its torus tiling (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1_orbit_has_canonical_preimage (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    ∃ k : ℤ,
      physicalHmsosTranslate (k, k, k) H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ ∧
      rootingT1Config (physicalHmsosTranslate (k, k, k) H) =
        rootingT1Config
          (diagonalTilingVolumeLift n Θ₁ Θ₂
            (rootingT1TorusTiling n Θ₁ Θ₂ H hH)
            (rootingT1TorusTiling_mem_gammaCompatible n Θ₁ Θ₂ H hH)) := by
  let M := rootingT1TorusTiling n Θ₁ Θ₂ H hH
  let hM := rootingT1TorusTiling_mem_gammaCompatible n Θ₁ Θ₂ H hH
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  let s := diagonalSurfaceHeight (rootingT1Config H) 0 - 1
  let k := diagonalTilingRootShift n Θ₁ Θ₂ M hM - s
  have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
    rw [physicalHmsosRootingClass_eq_periods]
    exact hH
  have hMlift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM
  have hP : physicalMatchingEquiv n Θ₁ Θ₂ M = P := by
    simpa [M, P] using physicalMatchingEquiv_rootingT1TorusTiling n Θ₁ Θ₂ H hH
  have htrans := (physicalHmsos_class_identification n Θ₁ Θ₂ H).2
    (k, k, k) hH
  refine ⟨k, ?_, ?_⟩
  · exact physicalHmsosTranslate_mem n Θ₁ Θ₂ H hclass (k, k, k)
  · calc
      rootingT1Config (physicalHmsosTranslate (k, k, k) H) =
          physicalHmsosCubeTranslate (k, k, k) (rootingT1Config H) := htrans.2
      _ = physicalHmsosCubeTranslate (k, k, k)
          (physicalHmsosCubeTranslate (s, s, s) (matchingSurface P)) := by
        rw [rootingT1Config_eq_diagonalTranslate_matchingSurface n Θ₁ Θ₂ H hH]
      _ = physicalHmsosCubeTranslate ((k, k, k) + (s, s, s))
          (matchingSurface P) := physicalHmsosCubeTranslate_comp _ _ _
      _ = physicalHmsosCubeTranslate
          (diagonalTilingRootShift n Θ₁ Θ₂ M hM,
            diagonalTilingRootShift n Θ₁ Θ₂ M hM,
            diagonalTilingRootShift n Θ₁ Θ₂ M hM)
          (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
        rw [hP]
        congr 1
        dsimp [k, s]
        ext <;> simp <;> ring
      _ = rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) := hMlift.2.symm
private theorem occupiedCubeConfiguration_diagonalTranslate (H : ℤ × ℤ → ℤ) (k : ℤ) :
    occupiedCubeConfiguration (physicalHmsosTranslate (k, k, k) H) =
      physicalHmsosCubeTranslate (k, k, k) (occupiedCubeConfiguration H) := by
  funext c
  rcases c with ⟨x, y, z⟩
  change decide (z < H (x - k, y - k) + k) =
    decide (z - k < H (x - k, y - k))
  exact Bool.decide_congr (by omega)
private theorem rootingGraph_of_monotoneSurface (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : HasFiberEnds 2 σ) :
    IsGraphConfiguration σ := by
  have hantiσ : AntitoneIn 2 σ := by
    intro c
    by_cases hc : σ (stepCube c 2) = true
    · have h := hmono (stepCube c 2) 2 hc
      have hstep : stepCube c 2 - TiltedIsing.unitVec 2 = c := by
        rcases c with ⟨x, y, z⟩
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
      rw [hstep] at h
      rw [hc, h]
    · have hfalse : σ (stepCube c 2) = false := Bool.eq_false_of_not_eq_true hc
      simp [AntitoneIn, hfalse]
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hantiω : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hantiσ (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hantiω rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval
/-- The canonical T₁ image is the occupied-cube realization of the selected monotone height (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem diagonalTilingVolumeLift_rootingT1Config_occupied (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  have hD : diagonalTilingHeight n Θ₁ Θ₂ M ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    diagonalTilingHeight_mem n Θ₁ Θ₂ M hM
  have hsurface := rootingT1_surface_conditions n Θ₁ Θ₂
    (diagonalTilingHeight n Θ₁ Θ₂ M) hD
  have hgraph : IsGraphConfiguration (matchingSurface P) := by
    rw [← diagonalTilingHeight_rootingT1 n Θ₁ Θ₂ M hM]
    exact rootingGraph_of_monotoneSurface _ hsurface.1 (hsurface.2.1 2)
  have hocc : occupiedCubeConfiguration (diagonalTilingHeight n Θ₁ Θ₂ M) =
      matchingSurface P := by
    funext c
    rcases c with ⟨x, y, z⟩
    change decide (z < diagonalTilingHeight n Θ₁ Θ₂ M (x, y)) =
      matchingSurface P (x, y, z)
    rw [diagonalTilingHeight]
    exact (hgraph (x, y) z).symm
  let k := diagonalTilingRootShift n Θ₁ Θ₂ M hM
  have hLift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM
  calc
    rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
        physicalHmsosCubeTranslate (k, k, k) (matchingSurface P) := by
      simpa [k, P] using hLift.2
    _ = physicalHmsosCubeTranslate (k, k, k)
        (occupiedCubeConfiguration (diagonalTilingHeight n Θ₁ Θ₂ M)) := by
      rw [hocc]
    _ = occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) := by
      rw [diagonalTilingVolumeLift]
      exact (occupiedCubeConfiguration_diagonalTranslate
        (diagonalTilingHeight n Θ₁ Θ₂ M) k).symm
/-- The unrooted physical height carrier used in the source quotient by `τ_d` (§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev PhysicalHmsosHeightClass (n Θ₁ Θ₂ : ℕ+) :=
  {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootingClass n Θ₁ Θ₂}
/-- Diagonal source translations on the physical height carrier (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosDiagonalSetoid (n Θ₁ Θ₂ : ℕ+) :
    Setoid (PhysicalHmsosHeightClass n Θ₁ Θ₂) where
  r H K := ∃ k : ℤ, K.1 = physicalHmsosTranslate (k, k, k) H.1
  iseqv := ⟨by
    intro H
    exact ⟨0, by funext x; simp [physicalHmsosTranslate]⟩,
    by
      intro H K h
      rcases h with ⟨k, hK⟩
      refine ⟨-k, ?_⟩
      calc
        H.1 = physicalHmsosTranslate (0, 0, 0) H.1 := by
          funext x
          simp [physicalHmsosTranslate]
        _ = physicalHmsosTranslate ((-k, -k, -k) + (k, k, k)) H.1 := by
          congr 1
          ext <;> simp
        _ = physicalHmsosTranslate (-k, -k, -k)
            (physicalHmsosTranslate (k, k, k) H.1) :=
          (physicalHmsosTranslate_comp _ _ _).symm
        _ = physicalHmsosTranslate (-k, -k, -k) K.1 := by rw [hK],
    by
      intro H K J hHK hKJ
      rcases hHK with ⟨k, hK⟩
      rcases hKJ with ⟨l, hJ⟩
      refine ⟨l + k, ?_⟩
      calc
        J.1 = physicalHmsosTranslate (l, l, l) K.1 := hJ
        _ = physicalHmsosTranslate (l, l, l)
            (physicalHmsosTranslate (k, k, k) H.1) := by rw [hK]
        _ = physicalHmsosTranslate ((l, l, l) + (k, k, k)) H.1 :=
          physicalHmsosTranslate_comp _ _ _
        _ = physicalHmsosTranslate (l + k, l + k, l + k) H.1 := by
          rfl⟩
/-- Physical height configurations modulo the diagonal translation action (§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev PhysicalHmsosDiagonalOrbit (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
/-- Γ-compatible torus tilings, the indexing carrier of the source disjoint union. -/
abbrev RootingVolumeTorusTiling (n Θ₁ Θ₂ : ℕ+) :=
  {M : TorusTiling n Θ₁ Θ₂ // M ∈ gammaCompatible n Θ₁ Θ₂}
/-- Exact preimages of the T₁ image of the volume-window lift of a fixed torus tiling (§6.2.3 [`sec:hmsos-rooting`]). -/
def rootingT1Preimages (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    Set (PhysicalHmsosHeightClass n Θ₁ Θ₂) :=
  {H | rootingT1Config H.1 =
    rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2)}
/-- The half-open volume-window property for a physical height (§6.2.3 [`sec:hmsos-rooting`]). -/
def rootingVolumeWindow (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : Prop :=
  0 ≤ physicalHmsosVolume n H.1 ∧ physicalHmsosVolume n H.1 <
    (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)
/-- A window representative determines its unique `T₁` tiling and exact preimage (§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev RootingVolumePreimageBundle (n Θ₁ Θ₂ : ℕ+) :=
  {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // rootingVolumeWindow n Θ₁ Θ₂ H}
private theorem rootingVolume_eq_physicalHmsosVolume (n : ℕ+)
    (H : ℤ × ℤ → ℤ) : rootingVolume n H = physicalHmsosVolume n H := by
  unfold rootingVolume physicalHmsosVolume
  calc
    (∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
        H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range (n : ℕ), ∑ y : Fin (n : ℕ),
        H (((i : ℕ) : ℤ), ((y.val : ℕ) : ℤ)) := by
          exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
            ∑ y : Fin (n : ℕ), H (((i : ℕ) : ℤ), ((y.val : ℕ) : ℤ))) (n : ℕ)
    _ = ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        H (i, j) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Fin.sum_univ_eq_sum_range (fun j : ℕ => H (i, j)) (n : ℕ)
private theorem rootingGraph_of_antitone_vertical (σ : ℤ × ℤ × ℤ → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) :
    IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval
private theorem rootingMatchingSurface_isGraph (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    IsGraphConfiguration (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  have hP : P = M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂) := rfl
  have hPeriod (p : HexCoord) :
      matchingHeight P (diagonalPeriods n Θ₁ Θ₂ p) =
        -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by
    have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (hM p)
    change matchingHeight P (diagonalPeriods n Θ₁ Θ₂ p) =
      -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) at h
    calc
      matchingHeight P (diagonalPeriods n Θ₁ Θ₂ p) =
          -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) := h
      _ = -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by ring
  have hEast : matchingEastFlux n Θ₁ Θ₂ P =
      -((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    change (((n : ℕ) + (Θ₂ : ℕ) : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) -
      ((Θ₁ : ℕ) : ℤ) * matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) = _
    rw [hPeriod (1, 0), hPeriod (0, 1)]
    push_cast
    ring
  have hNorth : matchingNorthFlux n Θ₁ Θ₂ P =
      -((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
    change (((n : ℕ) + (Θ₁ : ℕ) : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) -
      ((Θ₂ : ℕ) : ℤ) * matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) = _
    rw [hPeriod (0, 1), hPeriod (1, 0)]
    push_cast
    ring
  have hcountInt : (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) = ((n : ℕ) : ℤ) ^ 2 := by
    calc
      (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) =
          (torusArea n Θ₁ Θ₂ : ℤ) + matchingEastFlux n Θ₁ Θ₂
            (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) +
          matchingNorthFlux n Θ₁ Θ₂
            (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
        lozengeCount_two_eq_flux n Θ₁ Θ₂ M
      _ = ((n : ℕ) : ℤ) ^ 2 := by
        rw [← hP, hEast, hNorth]
        simp only [torusArea]
        push_cast
        ring
  have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  have hcount : 0 < lozengeCount n Θ₁ Θ₂ M 2 := by
    have hpos : (0 : ℤ) < (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) := by
      rw [hcountInt]
      exact sq_pos_of_pos hn
    exact_mod_cast hpos
  have hends := matchingSurface_hasFiberEnds_of_count_pos n Θ₁ Θ₂ M 2 hcount
  have hmono : AntitoneIn 2 (matchingSurface P) := by
    intro c
    have hstep : stepCube c 2 - TiltedIsing.unitVec 2 = c := by
      simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
    by_cases htop : matchingSurface P (stepCube c 2) = true
    · have hdown := matchingSurface_monotone P (stepCube c 2) 2 htop
      rw [hstep] at hdown
      have hbase : matchingSurface P c = true := hdown
      simp [AntitoneIn, htop, hbase]
    · have hfalse : matchingSurface P (stepCube c 2) = false :=
        Bool.eq_false_of_not_eq_true htop
      simp [AntitoneIn, hfalse]
  exact rootingGraph_of_antitone_vertical (matchingSurface P) hends hmono
theorem diagonalTilingVolumeLift_t1_fixed (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  let k := diagonalTilingRootShift n Θ₁ Θ₂ M hM
  have hgraph : IsGraphConfiguration (matchingSurface P) :=
    rootingMatchingSurface_isGraph n Θ₁ Θ₂ M hM
  have hocc : occupiedCubeConfiguration (diagonalTilingHeight n Θ₁ Θ₂ M) =
      matchingSurface P := by
    funext c
    rcases c with ⟨x, y, z⟩
    change decide (z < diagonalTilingHeight n Θ₁ Θ₂ M (x, y)) =
      matchingSurface P (x, y, z)
    rw [diagonalTilingHeight]
    exact (hgraph (x, y) z).symm
  have hoccLift : occupiedCubeConfiguration
      (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
      physicalHmsosCubeTranslate (k, k, k) (matchingSurface P) := by
    rw [diagonalTilingVolumeLift]
    rw [occupiedCubeConfiguration_diagonalTranslate, hocc]
  exact (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).2.trans hoccLift.symm
theorem rootingT1Preimage_has_volume_window (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hpre : H ∈ rootingT1Preimages n Θ₁ Θ₂ M) :
    rootingVolumeWindow n Θ₁ Θ₂ H := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  have hLift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2
  have hT1 : rootingT1Config H.1 =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) := by
    change rootingT1Config H.1 =
      rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) at hpre
    exact hpre.trans (diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂ M.1 M.2)
  have hLiftPeriods : ∀ x : ℤ × ℤ,
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
          (x.1 + ((n : ℕ) : ℤ), x.2) =
        diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 x - ((Θ₁ : ℕ) : ℤ) ∧
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
          (x.1, x.2 + ((n : ℕ) : ℤ)) =
        diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 x - ((Θ₂ : ℕ) : ℤ) := by
    intro x
    exact ⟨(hLift.1 x).1, (hLift.1 x).2.1⟩
  have hvolume := rooting_volume_preserved n Θ₁ Θ₂ H.1 hphys
    (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) hLiftPeriods hT1
  have hphysicalVolume : physicalHmsosVolume n H.1 =
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) := by
    rw [← rootingVolume_eq_physicalHmsosVolume n H.1,
      ← rootingVolume_eq_physicalHmsosVolume n
        (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2)]
    exact hvolume
  change 0 ≤ physicalHmsosVolume n H.1 ∧ physicalHmsosVolume n H.1 < _
  rw [hphysicalVolume]
  exact diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ M.1 M.2
/-- The torus tiling selected by a physical height's T₁ image. -/
noncomputable def physicalHmsosSelectedTiling (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : RootingVolumeTorusTiling n Θ₁ Θ₂ := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  exact ⟨rootingT1TorusTiling n Θ₁ Θ₂ H.1 hphys,
    rootingT1TorusTiling_mem_gammaCompatible n Θ₁ Θ₂ H.1 hphys⟩
/-- The unique volume-window lift of the tiling selected by `T₁`. -/
noncomputable def physicalHmsosSelectedLift (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : ℤ × ℤ → ℤ :=
  diagonalTilingVolumeLift n Θ₁ Θ₂
    (physicalHmsosSelectedTiling n Θ₁ Θ₂ H).1
    (physicalHmsosSelectedTiling n Θ₁ Θ₂ H).2
/-- The unique diagonal translate whose source volume lies in `[0,N₀)` (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosWindowShift (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : ℤ := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  exact Classical.choose
    (diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys).exists
theorem physicalHmsosWindowShift_spec (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    0 ≤ physicalHmsosVolume n
        (physicalHmsosTranslate (physicalHmsosWindowShift n Θ₁ Θ₂ H,
          physicalHmsosWindowShift n Θ₁ Θ₂ H,
          physicalHmsosWindowShift n Θ₁ Θ₂ H) H.1) ∧
      physicalHmsosVolume n
        (physicalHmsosTranslate (physicalHmsosWindowShift n Θ₁ Θ₂ H,
          physicalHmsosWindowShift n Θ₁ Θ₂ H,
          physicalHmsosWindowShift n Θ₁ Θ₂ H) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  exact Classical.choose_spec
    (diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys).exists
/-- The normalized representative in the source volume interval. -/
noncomputable def physicalHmsosWindowNormalize (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
  ⟨physicalHmsosTranslate (physicalHmsosWindowShift n Θ₁ Θ₂ H,
      physicalHmsosWindowShift n Θ₁ Θ₂ H,
      physicalHmsosWindowShift n Θ₁ Θ₂ H) H.1,
    physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2
      (physicalHmsosWindowShift n Θ₁ Θ₂ H,
        physicalHmsosWindowShift n Θ₁ Θ₂ H,
        physicalHmsosWindowShift n Θ₁ Θ₂ H)⟩
theorem physicalHmsosWindowNormalize_eq_self_of_window (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hwindow : rootingVolumeWindow n Θ₁ Θ₂ H) :
    physicalHmsosWindowNormalize n Θ₁ Θ₂ H = H := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  obtain ⟨k₀, hk₀, huniq⟩ :=
    diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys
  have hshift := physicalHmsosWindowShift_spec n Θ₁ Θ₂ H
  have hzero : 0 ≤ physicalHmsosVolume n
      (physicalHmsosTranslate (0, 0, 0) H.1) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (0, 0, 0) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
    have hz : physicalHmsosTranslate (0, 0, 0) H.1 = H.1 := by
      funext x
      simp [physicalHmsosTranslate]
    rw [hz]
    exact hwindow
  have hk : physicalHmsosWindowShift n Θ₁ Θ₂ H = 0 :=
    (huniq (physicalHmsosWindowShift n Θ₁ Θ₂ H) hshift).trans
      (huniq 0 hzero).symm
  apply Subtype.ext
  change physicalHmsosTranslate
      (physicalHmsosWindowShift n Θ₁ Θ₂ H,
        physicalHmsosWindowShift n Θ₁ Θ₂ H,
        physicalHmsosWindowShift n Θ₁ Θ₂ H) H.1 = H.1
  rw [hk]
  funext x
  simp [physicalHmsosTranslate]
/-- Every diagonal orbit has a unique representative in the fiber of the selected volume-window T₁ image (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosWindowNormalize_t1 (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    rootingT1Config (physicalHmsosWindowNormalize n Θ₁ Θ₂ H).1 =
      rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ H) := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  let T := physicalHmsosSelectedTiling n Θ₁ Θ₂ H
  let M := T.1
  let hM := T.2
  obtain ⟨k, hkclass, hkconfig⟩ :=
    rootingT1_orbit_has_canonical_preimage n Θ₁ Θ₂ H.1 hphys
  have hkphys : physicalHmsosTranslate (k, k, k) H.1 ∈
      physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using hkclass
  have hLift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM
  have hLiftPeriods : ∀ x : ℤ × ℤ,
      diagonalTilingVolumeLift n Θ₁ Θ₂ M hM
          (x.1 + ((n : ℕ) : ℤ), x.2) =
        diagonalTilingVolumeLift n Θ₁ Θ₂ M hM x - ((Θ₁ : ℕ) : ℤ) ∧
      diagonalTilingVolumeLift n Θ₁ Θ₂ M hM
          (x.1, x.2 + ((n : ℕ) : ℤ)) =
        diagonalTilingVolumeLift n Θ₁ Θ₂ M hM x - ((Θ₂ : ℕ) : ℤ) := by
    intro x
    exact ⟨(hLift.1 x).1, (hLift.1 x).2.1⟩
  have hvol := rooting_volume_preserved n Θ₁ Θ₂
    (physicalHmsosTranslate (k, k, k) H.1) hkphys
    (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) hLiftPeriods
    (hkconfig.trans (diagonalTilingVolumeLift_rootingT1Config_occupied n Θ₁ Θ₂ M hM))
  have hvol' : physicalHmsosVolume n
      (physicalHmsosTranslate (k, k, k) H.1) =
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) := by
    rw [← rootingVolume_eq_physicalHmsosVolume n
      (physicalHmsosTranslate (k, k, k) H.1),
      ← rootingVolume_eq_physicalHmsosVolume n
        (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)]
    exact hvol
  have hkwindow :
      0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
    rw [hvol']
    exact diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ M hM
  let hOrbit := diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys
  obtain ⟨k₀, hk₀, huniq⟩ := hOrbit
  have hkEq : k = physicalHmsosWindowShift n Θ₁ Θ₂ H :=
    (huniq k hkwindow).trans
      (huniq (physicalHmsosWindowShift n Θ₁ Θ₂ H)
        (physicalHmsosWindowShift_spec n Θ₁ Θ₂ H)).symm
  rw [hkEq] at hkconfig
  simpa [physicalHmsosWindowNormalize, physicalHmsosSelectedLift,
    physicalHmsosSelectedTiling, T, M, hM, hphys] using hkconfig
private theorem surfaceMate_eq_periodicMate {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S)
    (himage : S = Set.range (fun p : HexCoord =>
      (blackVertex p, P.mate (blackVertex p)))) (v : HexVertex) :
    surfaceMate S hS v = P.mate v := by
  rcases v with ⟨p, b⟩
  cases b with
  | true =>
      let v := blackVertex p
      let e := (blackVertex p, P.mate (blackVertex p))
      have he : e ∈ S := by
        rw [himage]
        exact ⟨p, rfl⟩
      have hv : v = e.1 := rfl
      have hselected : surfaceEdgeAt S hS v = e :=
        ((Classical.choose_spec (hS.2 v)).2 e ⟨he, Or.inl hv⟩).symm
      change surfaceOtherEndpoint v (surfaceEdgeAt S hS v) = P.mate v
      rw [hselected]
      simp [surfaceOtherEndpoint, v, e]
  | false =>
      let v := whiteVertex p
      let u := P.mate v
      have hblack : u.2 = true := by
        simp [u, v, PeriodicHoneycombMatching.mate, lozengeNeighbor,
          whiteVertex, blackVertex]
      have hu : blackVertex u.1 = u := by
        rcases u with ⟨q, bq⟩
        simp only [Prod.mk.injEq] at hblack
        subst bq
        rfl
      let e := (blackVertex u.1, P.mate (blackVertex u.1))
      have hmate : P.mate (blackVertex u.1) = v := by
        rw [← hu]
        exact P.involutive v
      have he : e ∈ S := by
        rw [himage]
        exact ⟨u.1, rfl⟩
      have hv : v = e.2 := by
        dsimp [e]
        exact hmate.symm
      have hselected : surfaceEdgeAt S hS v = e :=
        ((Classical.choose_spec (hS.2 v)).2 e ⟨he, Or.inr hv⟩).symm
      change surfaceOtherEndpoint v (surfaceEdgeAt S hS v) = P.mate v
      rw [hselected]
      have hneq : v ≠ e.1 := by
        intro h
        have hcol := congrArg Prod.snd h
        simp [v, e, u, blackVertex, whiteVertex] at hcol
      calc
        surfaceOtherEndpoint v e = e.1 := by simp [surfaceOtherEndpoint, hneq]
        _ = u := by exact hu.symm
        _ = P.mate v := rfl
private theorem rootingT1TorusTiling_diagonalHeight (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingHeight n Θ₁ Θ₂ M)
      (diagonalTilingHeight_mem n Θ₁ Θ₂ M hM) = M := by
  apply (physicalMatchingEquiv n Θ₁ Θ₂).injective
  rw [physicalMatchingEquiv_rootingT1TorusTiling]
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  let σ := matchingSurface P
  have hcfg : rootingT1Config (diagonalTilingHeight n Θ₁ Θ₂ M) = σ := by
    simpa [P, σ] using diagonalTilingHeight_rootingT1 n Θ₁ Θ₂ M hM
  have hsurface := rootingT1_surface_conditions n Θ₁ Θ₂
    (diagonalTilingHeight n Θ₁ Θ₂ M)
    (diagonalTilingHeight_mem n Θ₁ Θ₂ M hM)
  have hmonoσ : Monotone3 σ := by
    rw [← hcfg]
    exact hsurface.1
  have hendsσ : ∀ i : Fin 3, HasFiberEnds i σ := by
    intro i
    rw [← hcfg]
    exact hsurface.2.1 i
  have hS : IsPerfectHoneycombMatching (surfacePlaquetteImage σ) := by
    exact (monotoneSurface_isPerfectMatching σ hmonoσ hendsσ).2
  have himage : surfacePlaquetteImage σ = Set.range (fun p : HexCoord =>
      (blackVertex p, P.mate (blackVertex p))) := by
    exact matchingSurface_image P
  simp only [rootingT1PeriodicMatching, periodicMatchingOfMonotoneSurface,
    periodicMatchingOfSurface, hcfg]
  apply Subtype.ext
  funext v
  change edgeOrientation v
      (surfaceMate (surfacePlaquetteImage σ)
        (monotoneSurface_isPerfectMatching σ hmonoσ hendsσ).2 v) = P.val v
  rw [surfaceMate_eq_periodicMate P _ hS himage v]
  rcases v with ⟨p, b⟩
  cases b
  · exact edgeOrientation_whiteNeighbor p (P.val (whiteVertex p))
  · exact edgeOrientation_blackNeighbor p (P.val (blackVertex p))
/-- The canonical volume-window representative is constant on diagonal translation classes (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosWindowNormalize_diagonalTranslate (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (k : ℤ) :
    let Hk : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
      ⟨physicalHmsosTranslate (k, k, k) H.1,
        physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (k, k, k)⟩
    physicalHmsosWindowNormalize n Θ₁ Θ₂ Hk =
      physicalHmsosWindowNormalize n Θ₁ Θ₂ H := by
  let Hk : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalHmsosTranslate (k, k, k) H.1,
      physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (k, k, k)⟩
  let a := physicalHmsosWindowShift n Θ₁ Θ₂ H
  let b := physicalHmsosWindowShift n Θ₁ Θ₂ Hk
  have hvalue : physicalHmsosTranslate (b, b, b) Hk.1 =
      physicalHmsosTranslate (b + k, b + k, b + k) H.1 := by
    dsimp [Hk]
    rw [physicalHmsosTranslate_comp]
    rfl
  have hwindowB := physicalHmsosWindowShift_spec n Θ₁ Θ₂ Hk
  have hwindowB' := hwindowB
  rw [hvalue] at hwindowB'
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  let hOrbit := diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys
  obtain ⟨k₀, hk₀, huniq⟩ := hOrbit
  have hab : a = b + k := by
    dsimp [a, b]
    exact (huniq (physicalHmsosWindowShift n Θ₁ Θ₂ H)
      (physicalHmsosWindowShift_spec n Θ₁ Θ₂ H)).trans
      (huniq (physicalHmsosWindowShift n Θ₁ Θ₂ Hk + k) hwindowB').symm
  apply Subtype.ext
  change physicalHmsosTranslate (b, b, b)
      (physicalHmsosTranslate (k, k, k) H.1) =
    physicalHmsosTranslate (a, a, a) H.1
  rw [physicalHmsosTranslate_comp]
  simpa [a, b] using congrArg (fun t : ℤ =>
    physicalHmsosTranslate (t, t, t) H.1) hab.symm
/-- Equal T₁ surfaces select the same torus tiling (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1TorusTiling_eq_of_config_eq (n Θ₁ Θ₂ : ℕ+)
    (H K : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hK : K ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hcfg : rootingT1Config H = rootingT1Config K) :
    rootingT1TorusTiling n Θ₁ Θ₂ H hH = rootingT1TorusTiling n Θ₁ Θ₂ K hK := by
  apply (physicalMatchingEquiv n Θ₁ Θ₂).injective
  rw [physicalMatchingEquiv_rootingT1TorusTiling,
    physicalMatchingEquiv_rootingT1TorusTiling]
  have hset : surfacePlaquetteImage (rootingT1Config H) =
      surfacePlaquetteImage (rootingT1Config K) := congrArg surfacePlaquetteImage hcfg
  simp only [rootingT1PeriodicMatching, periodicMatchingOfMonotoneSurface,
    periodicMatchingOfSurface]
  apply Subtype.ext
  funext v
  apply congrArg (edgeOrientation v)
  exact surfaceMate_eq_of_same_surface hset _ _ v
private theorem rootingT1TorusTiling_volumeLift_eq (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
      (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M := by
  let H := diagonalTilingHeight n Θ₁ Θ₂ M
  have hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa [H] using diagonalTilingHeight_mem n Θ₁ Θ₂ M hM
  have hshift := rootingT1TorusTiling_diagonalTranslate n Θ₁ Θ₂ H hH
    (diagonalTilingRootShift n Θ₁ Θ₂ M hM)
  have hbase := rootingT1TorusTiling_diagonalHeight n Θ₁ Θ₂ M hM
  simpa [diagonalTilingVolumeLift, H] using hshift.trans hbase
/-- The canonical half-open-window representative of an unrooted physical height. -/
noncomputable def rootingVolumeOrbitRepresentative (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : RootingVolumePreimageBundle n Θ₁ Θ₂ :=
  ⟨physicalHmsosWindowNormalize n Θ₁ Θ₂ H,
    physicalHmsosWindowShift_spec n Θ₁ Θ₂ H⟩
theorem rootingVolumeOrbitRepresentative_eq_of_rel (n Θ₁ Θ₂ : ℕ+)
    (H K : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hHK : (physicalHmsosDiagonalSetoid n Θ₁ Θ₂).r H K) :
    rootingVolumeOrbitRepresentative n Θ₁ Θ₂ K =
      rootingVolumeOrbitRepresentative n Θ₁ Θ₂ H := by
  rcases hHK with ⟨k, hK⟩
  let Hk : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalHmsosTranslate (k, k, k) H.1,
      physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (k, k, k)⟩
  have hKsub : K = Hk := by
    apply Subtype.ext
    exact hK
  subst K
  apply Subtype.ext
  change physicalHmsosWindowNormalize n Θ₁ Θ₂ Hk =
    physicalHmsosWindowNormalize n Θ₁ Θ₂ H
  exact physicalHmsosWindowNormalize_diagonalTranslate n Θ₁ Θ₂ H k
/-- Send a diagonal-translation class to its unique normalized representative and selected tiling (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingVolumeOrbitToPreimage (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → RootingVolumePreimageBundle n Θ₁ Θ₂ :=
  @Quotient.lift (PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (RootingVolumePreimageBundle n Θ₁ Θ₂)
    (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
    (rootingVolumeOrbitRepresentative n Θ₁ Θ₂)
    (fun H K hHK =>
      (rootingVolumeOrbitRepresentative_eq_of_rel n Θ₁ Θ₂ H K hHK).symm)
/-- Forget the distinguished tiling and take the orbit of a preimage height. -/
def rootingVolumePreimageToOrbit (n Θ₁ Θ₂ : ℕ+) :
    RootingVolumePreimageBundle n Θ₁ Θ₂ → PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ :=
  fun p => Quotient.mk _ p.1
noncomputable def rootingVolumeUniqueLiftEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumePreimageBundle n Θ₁ Θ₂ where
  toFun := rootingVolumeOrbitToPreimage n Θ₁ Θ₂
  invFun := rootingVolumePreimageToOrbit n Θ₁ Θ₂
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro H
    change Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
      (physicalHmsosWindowNormalize n Θ₁ Θ₂ H) = Quotient.mk _ H
    apply Quotient.sound
    refine ⟨-(physicalHmsosWindowShift n Θ₁ Θ₂ H), ?_⟩
    calc
      H.1 = physicalHmsosTranslate (0, 0, 0) H.1 := by
        funext x
        simp [physicalHmsosTranslate]
      _ = physicalHmsosTranslate
          ((-(physicalHmsosWindowShift n Θ₁ Θ₂ H),
            -(physicalHmsosWindowShift n Θ₁ Θ₂ H),
            -(physicalHmsosWindowShift n Θ₁ Θ₂ H)) +
            (physicalHmsosWindowShift n Θ₁ Θ₂ H,
              physicalHmsosWindowShift n Θ₁ Θ₂ H,
              physicalHmsosWindowShift n Θ₁ Θ₂ H)) H.1 := by
            congr 1
            ext <;> simp
      _ = physicalHmsosTranslate
          (-(physicalHmsosWindowShift n Θ₁ Θ₂ H),
            -(physicalHmsosWindowShift n Θ₁ Θ₂ H),
            -(physicalHmsosWindowShift n Θ₁ Θ₂ H))
          (physicalHmsosTranslate
            (physicalHmsosWindowShift n Θ₁ Θ₂ H,
              physicalHmsosWindowShift n Θ₁ Θ₂ H,
              physicalHmsosWindowShift n Θ₁ Θ₂ H) H.1) :=
              (physicalHmsosTranslate_comp _ _ _).symm
  right_inv := by
    intro p
    apply Subtype.ext
    exact physicalHmsosWindowNormalize_eq_self_of_window n Θ₁ Θ₂ p.1 p.2
/-- A window representative is exactly a preimage of the selected volume-window T₁ lift (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingVolumePreimageBundle_t1 (n Θ₁ Θ₂ : ℕ+)
    (p : RootingVolumePreimageBundle n Θ₁ Θ₂) :
    rootingT1Config p.1.1 =
      rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ p.1) := by
  have hnorm := physicalHmsosWindowNormalize_eq_self_of_window
    n Θ₁ Θ₂ p.1 p.2
  have hT1 := physicalHmsosWindowNormalize_t1 n Θ₁ Θ₂ p.1
  rw [hnorm] at hT1
  exact hT1
/-- The source disjoint union of exact T₁ preimages indexed by Γ-compatible torus tilings. -/
abbrev RootingVolumeExactPreimageSum (n Θ₁ Θ₂ : ℕ+) :=
  Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
      H ∈ rootingT1Preimages n Θ₁ Θ₂ M}
/-- The half-open volume-window carrier is the graph of the source disjoint union of exact T₁-preimages (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingVolumeBundleExactPreimageEquiv (n Θ₁ Θ₂ : ℕ+) :
    RootingVolumePreimageBundle n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂ where
  toFun p :=
    let M := physicalHmsosSelectedTiling n Θ₁ Θ₂ p.1
    ⟨M, ⟨p.1, by
      change rootingT1Config p.1.1 =
        rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2)
      exact rootingVolumePreimageBundle_t1 n Θ₁ Θ₂ p⟩⟩
  invFun p :=
    ⟨p.2.1, rootingT1Preimage_has_volume_window n Θ₁ Θ₂ p.1 p.2.1 p.2.2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    rfl
  right_inv := by
    intro p
    rcases p with ⟨M, H, hpre⟩
    have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
      simpa only [physicalHmsosRootingClass_eq_periods] using H.2
    have hLift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2
    have hselectedRaw := rootingT1TorusTiling_eq_of_config_eq n Θ₁ Θ₂
      H.1 (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) hphys hLift.1 hpre
    have hbase := rootingT1TorusTiling_volumeLift_eq n Θ₁ Θ₂ M.1 M.2
    have hselected : physicalHmsosSelectedTiling n Θ₁ Θ₂ H = M := by
      apply Subtype.ext
      exact hselectedRaw.trans hbase
    cases hselected
    rfl
/-- The quotient by `τ_d` is in bijection with the source disjoint union of preimages (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingVolumeOrbitExactPreimageEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂ :=
  (rootingVolumeUniqueLiftEquiv n Θ₁ Θ₂).trans
    (rootingVolumeBundleExactPreimageEquiv n Θ₁ Θ₂)
/-- The unique volume-window lift and energy-preserving quotient/preimage bijection the proof of Proposition 6.10 [`prop:history-rooting`] (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rooting_volume_unique_lift_bijection (n Θ₁ Θ₂ : ℕ+) :
    (∀ M : TorusTiling n Θ₁ Θ₂, ∀ hM : M ∈ gammaCompatible n Θ₁ Θ₂,
      0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) ∧ rootingT1TorusTiling n Θ₁ Θ₂
        (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃! k : ℤ,
      0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃ k : ℤ,
      physicalHmsosTranslate (k, k, k) H.1 ∈ physicalHmsosRootingClass n Θ₁ Θ₂ ∧
      rootingT1Config (physicalHmsosTranslate (k, k, k) H.1) =
        rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ H)) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, ∀ t : diagonalLattice n Θ₁ Θ₂,
      ∀ v : ℤ × ℤ × ℤ, diagonalProjection v = t.val →
        (∀ c, matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) (c + v) =
          matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) c) →
        v = matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M.1) t) ∧
    (∃ e : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      (∀ c, Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c) ∧
      (∀ c, rootingVolumeWindow n Θ₁ Θ₂ (e c).2.1 ∧ ∀ K : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) K = c →
        rootingVolumeWindow n Θ₁ Θ₂ K → K = (e c).2.1) ∧
      (∀ c, rootingT1Config ((e c).2.1.1) = rootingT1Config
        (diagonalTilingVolumeLift n Θ₁ Θ₂ (e c).1.1 (e c).1.2)) ∧
      (∀ c, ∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H = c →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ β : ℝ, ∀ v : ℤ × ℤ × ℤ,
      Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalHmsosTranslate v H.1) : ℝ)) =
        Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ k : ℤ, k ≠ 0 →
      physicalHmsosTranslate (k, k, k) H.1 ≠ H.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hM
    exact ⟨(diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ M hM).1,
      (diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ M hM).2,
      rootingT1TorusTiling_volumeLift_eq n Θ₁ Θ₂ M hM⟩
  · intro H
    have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
      simpa only [physicalHmsosRootingClass_eq_periods] using H.2
    exact diagonalOrbit_unique_volume_representative n Θ₁ Θ₂ H.1 hphys
  · intro H
    have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
      simpa only [physicalHmsosRootingClass_eq_periods] using H.2
    obtain ⟨k, hkclass, hkconfig⟩ := rootingT1_orbit_has_canonical_preimage n Θ₁ Θ₂ H.1 hphys
    exact ⟨k, hkclass, by simpa [physicalHmsosSelectedLift, physicalHmsosSelectedTiling] using hkconfig⟩
  · intro M t v hv hperiod
    exact matchingPeriodHom_unique (physicalMatchingEquiv n Θ₁ Θ₂ M.1) t v hv hperiod
  · let e := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro c
      change e.symm (e c) = c
      exact e.left_inv c
    · intro c
      constructor
      · exact rootingT1Preimage_has_volume_window n Θ₁ Θ₂ (e c).1 (e c).2.1 (e c).2.2
      · refine Quotient.inductionOn c ?_
        intro H K hK hwindow
        have hrel := Quotient.exact hK
        have hrep := rootingVolumeOrbitRepresentative_eq_of_rel n Θ₁ Θ₂ K H hrel
        have hKn := physicalHmsosWindowNormalize_eq_self_of_window n Θ₁ Θ₂ K hwindow
        have heval : (e (Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H)).2.1 = physicalHmsosWindowNormalize n Θ₁ Θ₂ H := by
          rfl
        rw [heval]
        calc
          K = physicalHmsosWindowNormalize n Θ₁ Θ₂ K := hKn.symm
          _ = physicalHmsosWindowNormalize n Θ₁ Θ₂ H := by
            simpa [rootingVolumeOrbitRepresentative] using (congrArg Subtype.val hrep).symm
    · intro c
      exact (e c).2.2
    · intro c H hHc
      have hmem : Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c := by
        change e.symm (e c) = c
        exact e.left_inv c
      have hrel := Quotient.exact (hmem.trans hHc.symm)
      rcases hrel with ⟨k, hk⟩
      calc
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 = physicalHmsosExcessEnergy n Θ₁ Θ₂
            (physicalHmsosTranslate (k, k, k) ((e c).2.1).1) :=
          (physicalHmsosExcessEnergy_translate n Θ₁ Θ₂
            ((e c).2.1).1 ((e c).2.1).2 (k, k, k)).symm
        _ = physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 := by rw [hk]
  · intro H β v
    rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2 v]
  · intro H k hk
    have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
      simpa only [physicalHmsosRootingClass_eq_periods] using H.2
    exact physicalHmsosDiagonal_no_nontrivial_stabilizer n Θ₁ Θ₂ H.1 hphys k hk
end TiltedIsing.Impl.Transfer

end

