-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallPattern

/-! # The lifted component of the ball pattern

Under `2 R + 4 ≤ N`, `N` the shortest `ℓ¹`-vector of the period lattice `L` (so the ball embeds,
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), the lifted component of the root `(p0, black)` of `ballPattern` is exactly
`ballSigma` (`ballPattern_liftComponent_eq`); the quotient support is connected
(`ballPattern_support_connected`), the component stabilizer is trivial (`ballPattern_componentStabilizer_eq_bot`,
the embedded case `H_P = {0}` of Definition 3.27 [`def:interface-perturbation`]), and every honeycomb-connected subset of the lifted support is a period
translate of a subset of `ballSigma` (`ballPattern_connected_subset`; the `P`-component to which the carrier of a
retained label is anchored, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

theorem black_mem_ballCore (p0 : HexCoord) (R : ℤ) (hR : 0 ≤ R) :
    blackVertex p0 ∈ ballCore p0 R := by
  show hexL1 p0 p0 ≤ R
  simpa [hexL1] using hR

theorem ballSigma_subset_liftSupport {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) :
    ballSigma Mp p0 R ⊆ (ballPattern Mp p0 R).liftSupport := by
  intro v hv
  refine (mem_ballPattern_liftSupport Mp p0 R v).mpr ⟨v, hv, 0, L.zero_mem, ?_⟩
  simp [translateHex]

/-- The root of the pattern: the black triangle at `p0`. -/
def ballRoot {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) (hR : 0 ≤ R) :
    (ballPattern Mp p0 R).liftSupport :=
  ⟨blackVertex p0, ballSigma_subset_liftSupport Mp p0 R
    (ballCore_subset_sigma Mp p0 R (black_mem_ballCore p0 R hR))⟩

/-- **The lifted component is the sigma set** (the ball embeds). -/
theorem ballPattern_liftComponent_eq {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R N : ℤ) (hR : 0 ≤ R)
    (hN : 2 * R + 4 ≤ N) (hL : ∀ t ∈ L, t ≠ 0 → N ≤ hexL1 t 0) :
    (ballPattern Mp p0 R).liftComponent (ballRoot Mp p0 R hR) = ballSigma Mp p0 R := by
  ext v
  constructor
  · rintro ⟨hv, hreach⟩
    have hrtg := rtg_of_reachable_induce honeycomb hreach
    have key : ∀ y, Relation.ReflTransGen (BallAdj honeycomb (ballPattern Mp p0 R).liftSupport)
        (ballRoot Mp p0 R hR).1 y → y ∈ ballSigma Mp p0 R := by
      intro y hy
      induction hy with
      | refl => exact ballCore_subset_sigma Mp p0 R (black_mem_ballCore p0 R hR)
      | @tail y z _ hyz ih =>
          obtain ⟨s, hs, t, ht, hzt⟩ := (mem_ballPattern_liftSupport Mp p0 R z).mp hyz.2.1
          have hadj : honeycomb.Adj (translateHex 0 y) (translateHex t s) := by
            have : translateHex 0 y = y := by simp [translateHex]
            rw [this, ← hzt]; exact hyz.2.2
          have h0 := ballSigma_translate_adj Mp p0 R N hN hL ih hs L.zero_mem ht hadj
          rw [hzt, ← h0]
          simpa [translateHex] using hs
    exact key _ hrtg
  · intro hv
    have hvLS := ballSigma_subset_liftSupport Mp p0 R hv
    refine ⟨hvLS, ?_⟩
    exact reachable_induce_of_rtg honeycomb
      (ballRtg_mono honeycomb (ballSigma_subset_liftSupport Mp p0 R) (ballSigma_rtg Mp p0 R hv))
      (ballRoot Mp p0 R hR).2 hvLS

/-- The quotient support of the ball pattern is connected (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: `P` is a connected partial matching). -/
theorem ballPattern_support_connected {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R : ℤ) (hR : 0 ≤ R) :
    ((quotientHoneycomb L).induce (ballPattern Mp p0 R).support).Connected := by
  have hroot : quotientHex L (blackVertex p0) ∈ (ballPattern Mp p0 R).support :=
    (mem_ballPattern_support Mp p0 R _).mpr ⟨blackVertex p0,
      ballCore_subset_sigma Mp p0 R (black_mem_ballCore p0 R hR), rfl⟩
  have hreach : ∀ u ∈ ballSigma Mp p0 R, Relation.ReflTransGen
      (BallAdj (quotientHoneycomb L) (ballPattern Mp p0 R).support)
      (quotientHex L (blackVertex p0)) (quotientHex L u) := by
    intro u hu
    have h := ballSigma_rtg Mp p0 R hu
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
        refine ih hyz.1 |>.tail ⟨?_, ?_, ?_⟩
        · exact (mem_ballPattern_support Mp p0 R _).mpr ⟨y, hyz.1, rfl⟩
        · exact (mem_ballPattern_support Mp p0 R _).mpr ⟨z, hyz.2.1, rfl⟩
        · exact (quotientHoneycomb_adj_iff L _ _).mpr ⟨y, z, rfl, rfl, hyz.2.2⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨_, hroot⟩⟩⟩
  have toRoot : ∀ a : ↥(ballPattern Mp p0 R).support,
      ((quotientHoneycomb L).induce (ballPattern Mp p0 R).support).Reachable a ⟨_, hroot⟩ := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := (mem_ballPattern_support Mp p0 R _).mp hx
    exact (reachable_induce_of_rtg (quotientHoneycomb L) (hreach u hu) hroot hx).symm
  intro a b
  exact (toRoot a).trans (toRoot b).symm

/-- **The component stabilizer is trivial** (Definition 3.27 [`def:interface-perturbation`], the embedded case `H_P = {0}`). -/
theorem ballPattern_componentStabilizer_eq_bot {L : AddSubgroup HexCoord}
    [Finite (QuotientHexVertex L)] (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R N : ℤ)
    (hR : 0 ≤ R) (hN : 2 * R + 4 ≤ N) (hL : ∀ t ∈ L, t ≠ 0 → N ≤ hexL1 t 0) :
    (ballPattern Mp p0 R).componentStabilizer (ballRoot Mp p0 R hR) = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro t ht
  have hcomp := ballPattern_liftComponent_eq Mp p0 R N hR hN hL
  have hroot : (ballRoot Mp p0 R hR).1 ∈
      (ballPattern Mp p0 R).liftComponent (ballRoot Mp p0 R hR) := by
    rw [hcomp]; exact ballCore_subset_sigma Mp p0 R (black_mem_ballCore p0 R hR)
  have h1 := (ht (ballRoot Mp p0 R hR).1).mpr hroot
  rw [hcomp] at h1
  have h2 := ballSigma_hexL1_le Mp p0 R h1
  have h3 : hexL1 (p0 + t.1) p0 ≤ R + 1 := h2
  have h4 : hexL1 t.1 0 = hexL1 (p0 + t.1) (p0 + 0) := by
    simp [hexL1]
  by_contra hne
  have htne : t.1 ≠ 0 := fun h => hne (Subtype.ext h)
  have := hL t.1 t.2 htne
  have h5 : hexL1 (p0 + t.1) p0 = hexL1 t.1 0 := by
    simp [hexL1]
  omega

/-- **Connected subsets of the lifted support are period translates of subsets of the sigma set**
(the anchoring of a connected carrier projection in one component of the lift of `P`, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem ballPattern_connected_subset {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    (Mp : PeriodicHoneycombMatching L) (p0 : HexCoord) (R N : ℤ) (hN : 2 * R + 4 ≤ N)
    (hL : ∀ t ∈ L, t ≠ 0 → N ≤ hexL1 t 0) (Q : Set HexVertex)
    (hQ : Q ⊆ (ballPattern Mp p0 R).liftSupport)
    (hconn : ∀ a ∈ Q, ∀ b ∈ Q, Relation.ReflTransGen (BallAdj honeycomb Q) a b)
    (hne : Q.Nonempty) :
    ∃ d ∈ L, ∀ v ∈ Q, translateHex d v ∈ ballSigma Mp p0 R := by
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨s0, hs0, t, ht, hat⟩ := (mem_ballPattern_liftSupport Mp p0 R a0).mp (hQ ha0)
  have key : ∀ v ∈ Q, ∃ s ∈ ballSigma Mp p0 R, v = translateHex t s := by
    intro v hv
    have h := hconn a0 ha0 v hv
    induction h with
    | refl => exact ⟨s0, hs0, hat⟩
    | @tail y z _ hyz ih =>
        obtain ⟨s, hs, hys⟩ := ih hyz.1
        obtain ⟨s', hs', t', ht', hzt⟩ := (mem_ballPattern_liftSupport Mp p0 R z).mp (hQ hyz.2.1)
        have hadj : honeycomb.Adj (translateHex t s) (translateHex t' s') := by
          rw [← hys, ← hzt]; exact hyz.2.2
        have h0 := ballSigma_translate_adj Mp p0 R N hN hL hs hs' ht ht' hadj
        exact ⟨s', hs', by rw [hzt, h0]⟩
  refine ⟨-t, L.neg_mem ht, fun v hv => ?_⟩
  obtain ⟨s, hs, rfl⟩ := key v hv
  have : translateHex (-t) (translateHex t s) = s := by
    apply Prod.ext <;> simp [translateHex]
  rw [this]; exact hs

end
end TiltedIsing.Impl.Interface

/-!
## Statement -- `InterfaceBallPattern`, `InterfaceBallComponent`

Source: Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (a connected partial matching `P`), the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (the stabilizer `H_P` of a lifted
component), Definition 3.27 [`def:interface-perturbation`] (embedded case `H_P = {0}`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the ball embeds).
-/
