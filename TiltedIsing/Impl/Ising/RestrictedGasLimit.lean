-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasClusterHelpers
public import TiltedIsing.Impl.Ising.RestrictedGasCarrier
import Mathlib

/-!
# Boundary tails and exhaustion limits for a restricted contour gas

The arguments here isolate the deterministic summation steps in
§6.6.1 [`sec:ising-bubbles`]. The cluster geometry supplies the reserved-exponent
inequality; the lemmas below turn it into an exponential boundary tail, pass an increasing
cutoff to the infinite-height cluster potential, and record translation covariance under a
reindexing of the cluster carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open Filter
open scoped Topology symmDiff

/-- Clusters that meet both a finite interface support and a boundary support
(§6.6.1 [`sec:ising-bubbles`]). -/
def ClusterMeetsSet {C X : Type*} (touches : C → X → Bool)
    (c : C) (B : Set X) : Prop :=
  ∃ x ∈ B, touches c x = true

noncomputable instance instDecidableClusterMeetsSet {C X : Type*}
    (touches : C → X → Bool) (c : C) (B : Set X) :
    Decidable (ClusterMeetsSet touches c B) := Classical.propDecidable _

/-- A cluster meets a finite interface support and an arbitrary boundary set. -/
def ClusterMeetsBothSupports {C X : Type*} (touches : C → X → Bool)
    (c : C) (A : Finset X) (B : Set X) : Prop :=
  ClusterMeetsSupport touches c A ∧ ClusterMeetsSet touches c B

noncomputable instance instDecidableClusterMeetsBothSupports {C X : Type*}
    (touches : C → X → Bool) (c : C) (A : Finset X) (B : Set X) :
    Decidable (ClusterMeetsBothSupports touches c A B) := Classical.propDecidable _

/-- Add the boundary-touch condition to a cluster's anchor predicate. -/
noncomputable def touchesBoundary {C X : Type*} (touches : C → X → Bool)
    (B : Set X) : C → X → Bool :=
  fun c x => decide (ClusterMeetsSet touches c B) && touches c x

/-- The boundary-anchored support predicate is exactly the conjunction of meeting both supports. -/
theorem clusterMeetsSupport_touchesBoundary_iff {C X : Type*}
    (touches : C → X → Bool) (c : C) (A : Finset X) (B : Set X) :
    ClusterMeetsSupport (touchesBoundary touches B) c A ↔
      ClusterMeetsBothSupports touches c A B := by
  constructor
  · rintro ⟨x, hxA, hbool⟩
    simp only [touchesBoundary, Bool.and_eq_true, decide_eq_true_eq] at hbool
    exact ⟨⟨x, hxA, hbool.2⟩, hbool.1⟩
  · rintro ⟨⟨x, hxA, htouch⟩, hB⟩
    exact ⟨x, hxA, by simp [touchesBoundary, hB, htouch]⟩

private theorem supportSum_summable {C X : Type*} [Countable C]
    (S : Finset X) (f : X → C → ℝ)
    (hf : ∀ x ∈ S, Summable (f x)) :
    Summable (fun c => S.sum (fun x => f x c)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hx' : x ∈ insert x S := Finset.mem_insert_self x S
      have hS : ∀ y ∈ S, Summable (f y) := fun y hy => hf y (Finset.mem_insert_of_mem hy)
      simpa only [Finset.sum_insert hx] using (hf x hx').add (ih hS)

private theorem tsum_supportSum {C X : Type*} [Countable C]
    (S : Finset X) (f : X → C → ℝ)
    (hf : ∀ x ∈ S, Summable (f x)) :
    ∑' c, S.sum (fun x => f x c) = S.sum (fun x => ∑' c, f x c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hx' : x ∈ insert x S := Finset.mem_insert_self x S
      have hS : ∀ y ∈ S, Summable (f y) := fun y hy => hf y (Finset.mem_insert_of_mem hy)
      have hsum : Summable (fun c => S.sum (fun y => f y c)) := supportSum_summable S f hS
      calc
        _ = ∑' c, (f x c + S.sum (fun y => f y c)) := by simp only [Finset.sum_insert hx]
        _ = (∑' c, f x c) + ∑' c, S.sum (fun y => f y c) := (hf x hx').tsum_add hsum
        _ = (∑' c, f x c) + S.sum (fun y => ∑' c, f y c) := by rw [ih hS]
        _ = (insert x S).sum (fun y => ∑' c, f y c) := by rw [Finset.sum_insert hx]

private theorem clusterMass_le_card_of_anchor {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (S : Finset X) (ε : ℝ)
    (hSummable : Summable (fun c =>
      if ClusterMeetsSupport touches c S then |term c| else 0))
    (hAnchor : ∀ x ∈ S,
      Summable (fun c => if touches c x = true then |term c| else 0) ∧
        (∑' c, if touches c x = true then |term c| else 0) ≤ ε) :
    (∑' c, if ClusterMeetsSupport touches c S then |term c| else 0) ≤ ε * S.card := by
  classical
  let g : X → C → ℝ := fun x c => if touches c x = true then |term c| else 0
  have hsum : Summable (fun c => S.sum (fun x => g x c)) :=
    supportSum_summable S g (fun x hx => (hAnchor x hx).1)
  have hmajor : ∀ c,
      (if ClusterMeetsSupport touches c S then |term c| else 0) ≤ S.sum (fun x => g x c) := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · rcases hmeet with ⟨x, hx, htouch⟩
      calc
        (if ClusterMeetsSupport touches c S then |term c| else 0) = |term c| := if_pos ⟨x, hx, htouch⟩
        _ = g x c := by simp [g, htouch]
        _ ≤ S.sum (fun y => g y c) := Finset.single_le_sum
          (f := fun y => g y c) (fun y hy => by dsimp [g]; split_ifs <;> positivity) hx
    · simp only [if_neg hmeet]
      exact Finset.sum_nonneg fun x hx => by dsimp [g]; split_ifs <;> positivity
  calc
    (∑' c, if ClusterMeetsSupport touches c S then |term c| else 0) ≤
        ∑' c, S.sum (fun x => g x c) := hSummable.tsum_le_tsum hmajor hsum
    _ = S.sum (fun x => ∑' c, g x c) := tsum_supportSum S g (fun x hx => (hAnchor x hx).1)
    _ ≤ S.sum (fun _ => ε) := Finset.sum_le_sum fun x hx => (hAnchor x hx).2
    _ = ε * S.card := by simp [mul_comm]

/-- A reserved cluster exponent gives an exponential boundary tail. The hypothesis `hReserve`
is the geometric implication that a cluster touching the interface and the boundary has enough
total plaquette mass to pay for their separation. The rooted input is exactly the per-site
reserved sum of `eq:ising-anchored-clusters` (eq. (6.41) [`eq:ising-anchored-clusters`]); the conclusion is the tail estimate
used in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] (§6.6.1 [`sec:ising-bubbles`]).

Statement
* Finite interface support: `A`.
* Boundary support and distance parameter: `B` and `r`.
* Exponential rate and reserved cluster weight: `rate` and `reserveExponent`.
* Absolute convergence of clusters meeting each finite support: `hClusterAbs`.
* Per-site anchored estimate with its reserved exponential: `hAnchored`.
* Geometry converting boundary contact into the reserved exponent: `hReserve`.
* Exponential boundary tail conclusion: the final `tsum` inequality.
-/
theorem clusterPotential_boundaryTail_of_reservedAnchor
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (ε rate : ℝ) (A : Finset X) (B : Set X) (r : ℕ)
    (hClusterAbs : ∀ S : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c S then |term c| else 0))
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hReserve : ∀ c, ClusterMeetsSupport touches c A →
      ClusterMeetsSet touches c B → (rate * r : ℝ) ≤ (reserveExponent c : ℝ)) :
    (∑' c, if ClusterMeetsBothSupports touches c A B then |term c| else 0) ≤
      ε * Real.exp (-rate * r) * A.card := by
  classical
  let q : ℝ := rate * r
  let farTouch := touchesBoundary touches B
  let scale := Real.exp (-q)
  have hFarSummable : ∀ S : Finset X,
      Summable (fun c => if ClusterMeetsSupport farTouch c S then |term c| else 0) := by
    intro S
    apply Summable.of_nonneg_of_le (fun c => by split_ifs <;> positivity)
      (fun c => ?_) (hClusterAbs S)
    by_cases h : ClusterMeetsSupport farTouch c S
    · have hsource : ClusterMeetsSupport touches c S := by
        rcases h with ⟨x, hx, hb⟩
        simp only [farTouch, touchesBoundary, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨x, hx, hb.2⟩
      simp [h, hsource]
    · by_cases hsource : ClusterMeetsSupport touches c S
      · simp [h, hsource]
      · simp [h, hsource]
  have hFarAnchor : ∀ x ∈ A,
      Summable (fun c => if farTouch c x = true then |term c| else 0) ∧
      (∑' c, if farTouch c x = true then |term c| else 0) ≤ scale * ε := by
    intro x hxA
    let f : C → ℝ := fun c => if touches c x = true then
      |term c| * Real.exp (reserveExponent c : ℝ) else 0
    let g : C → ℝ := fun c => if farTouch c x = true then |term c| else 0
    have hpoint : ∀ c, g c ≤ scale * f c := by
      intro c
      by_cases htouch : touches c x = true
      · by_cases hboundary : ClusterMeetsSet touches c B
        · have hreserve := hReserve c ⟨x, hxA, htouch⟩ hboundary
          have hfactor : 1 ≤ scale * Real.exp (reserveExponent c : ℝ) := by
            dsimp [scale, q]
            calc
              1 ≤ Real.exp ((reserveExponent c : ℝ) - rate * r) :=
                Real.one_le_exp (sub_nonneg.mpr hreserve)
              _ = Real.exp (-(rate * r)) * Real.exp (reserveExponent c : ℝ) := by
                rw [← Real.exp_add]
                congr 1
                ring
          calc
            g c = |term c| := by simp [g, farTouch, touchesBoundary, htouch, hboundary]
            _ = 1 * |term c| := by ring
            _ ≤ (scale * Real.exp (reserveExponent c : ℝ)) * |term c| :=
              mul_le_mul_of_nonneg_right hfactor (abs_nonneg (term c))
            _ = scale * f c := by simp [f, htouch]; ring
        · have hnonneg : 0 ≤ scale *
              (|term c| * Real.exp (reserveExponent c : ℝ)) :=
            mul_nonneg (Real.exp_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          simpa [f, g, farTouch, touchesBoundary, htouch, hboundary, scale] using hnonneg
      · simp [f, g, farTouch, touchesBoundary, htouch]
    have hgnonneg : ∀ c, 0 ≤ g c := by
      intro c
      by_cases h : farTouch c x = true <;> simp [g, h]
    have hscaled : Summable (fun c => scale * f c) := (hAnchored x).1.mul_left scale
    have hgsum : Summable g := Summable.of_nonneg_of_le hgnonneg hpoint hscaled
    have hsumle : (∑' c, g c) ≤ scale * (∑' c, f c) := by
      calc
        (∑' c, g c) ≤ ∑' c, scale * f c := hgsum.tsum_le_tsum hpoint hscaled
        _ = scale * (∑' c, f c) := tsum_mul_left
    have hfinal : (∑' c, g c) ≤ scale * ε :=
      hsumle.trans (mul_le_mul_of_nonneg_left (hAnchored x).2 (Real.exp_nonneg _))
    exact ⟨by simpa [g] using hgsum, by simpa [g] using hfinal⟩
  have hmass := clusterMass_le_card_of_anchor term farTouch A (scale * ε)
    (hFarSummable A) hFarAnchor
  have hEq : ∀ c, ClusterMeetsSupport farTouch c A ↔
      ClusterMeetsBothSupports touches c A B :=
    fun c => clusterMeetsSupport_touchesBoundary_iff touches c A B
  have hsumEq :
      (∑' c, if ClusterMeetsBothSupports touches c A B then |term c| else 0) =
        (∑' c, if ClusterMeetsSupport farTouch c A then |term c| else 0) := by
    congr 1
    funext c
    congr 2
    exact propext (hEq c).symm
  calc
    _ = ∑' c, if ClusterMeetsSupport farTouch c A then |term c| else 0 := hsumEq
    _ ≤ (scale * ε) * A.card := hmass
    _ = ε * Real.exp (-rate * r) * A.card := by
      have hscale : scale = Real.exp (-rate * r) := by simp [scale, q]
      rw [hscale]
      ring

/-- The cutoff cluster potential is the Ursell sum over clusters admitted at height `N` and
touching a finite interface support. -/
noncomputable def clusterPotentialAtCutoff {C X : Type*} [Countable C]
    (term : C → ℝ) (touches : C → X → Bool) (admitted : ℕ → C → Bool)
    (S : Finset X) (N : ℕ) : ℝ :=
  -∑' c, if admitted N c = true ∧ ClusterMeetsSupport touches c S then term c else 0

/-- The omitted part of a cutoff cluster potential is bounded by the reserved mass of clusters
that connect the interface support to the cutoff exterior. The exterior is an arbitrary set and
may be infinite; both it and its distance from the interface vary with the cutoff
(§6.6.1 [`sec:ising-bubbles`]).

Statement
* Interface support: `S`.
* Cutoff-indexed exterior and distance: `boundary` and `distance`.
* Absolute cluster convergence: `hClusterAbs`.
* Reserved rooted estimate: `hAnchored`.
* Boundary-crossing mass implication: `hReserve`, for every cutoff.
* Missing-cluster characterization: `hMissing`, for every cutoff.
* Error conclusion: the final absolute difference estimate.
-/
theorem clusterPotential_cutoff_error_le_boundaryTail
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (admitted : ℕ → C → Bool) (S : Finset X)
    (boundary : ℕ → Set X) (distance : ℕ → ℕ)
    (ε rate : ℝ)
    (hClusterAbs : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hReserve : ∀ N c, ClusterMeetsSupport touches c S →
      ClusterMeetsSet touches c (boundary N) →
        (rate * distance N : ℝ) ≤ (reserveExponent c : ℝ))
    (hMissing : ∀ N c, ClusterMeetsSupport touches c S → admitted N c = false →
      ClusterMeetsSet touches c (boundary N)) :
    ∀ N, |clusterPotentialAtCutoff term touches admitted S N -
      clusterPotential term touches S| ≤
        ε * Real.exp (-rate * distance N) * S.card := by
  classical
  intro N
  let f : C → ℝ := fun c =>
    if admitted N c = true ∧ ClusterMeetsSupport touches c S then term c else 0
  let g : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then term c else 0
  let bound : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then |term c| else 0
  have hfb : ∀ c, ‖f c‖ ≤ bound c := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S <;>
      by_cases hadmit : admitted N c = true <;>
      simp [f, bound, hmeet, hadmit]
  have hgb : ∀ c, ‖g c‖ ≤ bound c := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S <;> simp [g, bound, hmeet]
  have hf : Summable f := (hClusterAbs S).of_norm_bounded hfb
  have hg : Summable g := (hClusterAbs S).of_norm_bounded hgb
  have hsub : Summable (fun c => f c - g c) := hf.sub hg
  have htsub : (∑' c, f c) - ∑' c, g c = ∑' c, (f c - g c) :=
    (hf.tsum_sub hg).symm
  have hTargetSummable : Summable (fun c =>
      if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0) := by
    apply Summable.of_nonneg_of_le (fun c => by split_ifs <;> positivity)
      (fun c => ?_) (hClusterAbs S)
    by_cases hboth : ClusterMeetsBothSupports touches c S (boundary N)
    · rcases hboth with ⟨hA, hB⟩
      simp [ClusterMeetsBothSupports, hA, hB]
    · by_cases hmeet : ClusterMeetsSupport touches c S <;> simp [hboth, hmeet]
  have hpoint : ∀ c, |f c - g c| ≤
      if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · by_cases hadmit : admitted N c = true
      · simp [f, g, hmeet, hadmit] <;> positivity
      · have hnot : admitted N c = false := by
          cases hval : admitted N c <;> simp_all
        have hboundary := hMissing N c hmeet hnot
        simp [f, g, hmeet, hadmit, ClusterMeetsBothSupports, hboundary]
    · simp [f, g, hmeet, ClusterMeetsBothSupports]
  have hboundDiff : |∑' c, (f c - g c)| ≤
      ∑' c, if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 := by
    calc
      |∑' c, (f c - g c)| ≤ ∑' c, |f c - g c| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub.norm
      _ ≤ ∑' c,
          if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 :=
        hsub.norm.tsum_le_tsum hpoint hTargetSummable
  have hUdiff :
      clusterPotentialAtCutoff term touches admitted S N - clusterPotential term touches S =
        -∑' c, (f c - g c) := by
    simp only [clusterPotentialAtCutoff, clusterPotential]
    change (-∑' c, f c) - (-∑' c, g c) = _
    rw [← htsub]
    ring
  calc
    |clusterPotentialAtCutoff term touches admitted S N - clusterPotential term touches S| =
        |∑' c, (f c - g c)| := by rw [hUdiff, abs_neg]
    _ ≤ ∑' c, if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 := hboundDiff
    _ ≤ ε * Real.exp (-rate * distance N) * S.card :=
      clusterPotential_boundaryTail_of_reservedAnchor term touches reserveExponent ε rate S
        (boundary N) (distance N) hClusterAbs hAnchored (hReserve N)

/-- Absolute summability and eventual admission of every finite cluster give the infinite-height
limit by dominated convergence (the exhaustion step in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`], §6.6.1 [`sec:ising-bubbles`]).

Statement
* Common countable cluster carrier, weight, and interface support: `C`, `term`, `touches`, `S`.
* Increasing-height admission rule: `admitted`.
* Absolute cluster convergence at the interface: `hClusterAbs`.
* Every finite cluster is eventually admitted: `hExhausts`.
* Limit conclusion: `clusterPotentialAtCutoff` tends to the unrestricted cluster potential.
-/
theorem clusterPotential_cutoff_tendsto
    {C X : Type*} [Countable C]
    (term : C → ℝ) (touches : C → X → Bool) (admitted : ℕ → C → Bool)
    (S : Finset X)
    (hClusterAbs : Summable (fun c =>
      if ClusterMeetsSupport touches c S then |term c| else 0))
    (hExhausts : ∀ c, ∀ᶠ N : ℕ in atTop, admitted N c = true) :
    Tendsto (fun N => clusterPotentialAtCutoff term touches admitted S N) atTop
      (𝓝 (clusterPotential term touches S)) := by
  let f : ℕ → C → ℝ := fun N c =>
    if admitted N c = true ∧ ClusterMeetsSupport touches c S then term c else 0
  let g : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then term c else 0
  let bound : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then |term c| else 0
  have hpoint : ∀ c, Tendsto (f · c) atTop (𝓝 (g c)) := by
    intro c
    apply tendsto_const_nhds.congr'
    filter_upwards [hExhausts c] with N hN
    simp [f, g, hN]
  have hbound : ∀ N c, ‖f N c‖ ≤ bound c := by
    intro N c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · by_cases hadmit : admitted N c = true <;> simp [f, bound, hmeet, hadmit]
    · simp [f, bound, hmeet]
  have hlim := tendsto_tsum_of_dominated_convergence hClusterAbs hpoint
    (Filter.Eventually.of_forall fun N => hbound N)
  simpa [f, g, clusterPotentialAtCutoff, clusterPotential] using hlim.neg

/-- Translation covariance of the infinite-height cluster potential follows by reindexing the
common cluster carrier. For a contour gas, `shiftCluster` is translation of a finite cluster and
`shiftSite` is translation of its interface support (§6.6.1 [`sec:ising-bubbles`]).

Statement
* Cluster carrier reindexing: `shiftCluster`.
* Shift of interface plaquettes: `shiftSite`.
* Translation invariance of cluster weights: `hTerm`.
* Translation covariance of cluster incidence: `hTouches`.
* Conclusion: the infinite-height cluster potential is unchanged by simultaneous translation.
-/
theorem clusterPotential_translationCovariant
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (S : Finset X)
    (shiftCluster : C ≃ C) (shiftSite : X ≃ X)
    (hTerm : ∀ c, term (shiftCluster c) = term c)
    (hTouches : ∀ c x, touches (shiftCluster c) (shiftSite x) = touches c x) :
    clusterPotential term touches (S.map shiftSite.toEmbedding) =
      clusterPotential term touches S := by
  classical
  let meetShifted : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c (S.map shiftSite.toEmbedding) then term c else 0
  let meetOriginal : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then term c else 0
  have hmeet (c : C) :
      ClusterMeetsSupport touches (shiftCluster c) (S.map shiftSite.toEmbedding) ↔
        ClusterMeetsSupport touches c S := by
    constructor
    · rintro ⟨x, hx, htx⟩
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simpa [hTouches] using htx⟩
    · rintro ⟨x, hx, htx⟩
      refine ⟨shiftSite x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      simpa [hTouches] using htx
  have hsum : (∑' c, meetShifted c) = ∑' c, meetOriginal c := by
    calc
      (∑' c, meetShifted c) = ∑' c, meetShifted (shiftCluster c) := by
        exact (shiftCluster.tsum_eq meetShifted).symm
      _ = ∑' c, meetOriginal c := by
        apply tsum_congr
        intro c
        simp [meetShifted, meetOriginal, hmeet c, hTerm c]
  simpa [clusterPotential, meetShifted, meetOriginal] using congrArg Neg.neg hsum

/-- Assemble the finite-support estimates, the cutoff boundary tail, the infinite-height limit,
and translation covariance from the three cluster-expansion identities and the geometric
diameter/exhaustion facts (§6.6.1 [`sec:ising-bubbles`]).

This is deliberately a conditional helper, not the source node declaration: the hypotheses
`hClusterConvergence`, `hAnchoredClusters`, and `hUClusters` are the exact abstract forms of
the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`], `eq:ising-anchored-clusters`, and `eq:ising-U-clusters`. The separate reserve, missing-cluster, and eventual-admission clauses are geometric inputs
needed to specialize the abstract tail and dominated-convergence lemmas to the cylinder gas.

Statement
* Common cluster carrier, Ursell term, incidence, height admission, and potential: `C`, `term`,
 `touches`, `admitted`, and `U`.
* Absolute cluster convergence ( the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]): `hClusterConvergence`.
* Reserved per-site anchored sum ( `eq:ising-anchored-clusters`): `hAnchoredClusters`.
* Interface cluster formula ( `eq:ising-U-clusters`): `hUClusters`.
* Distance reserve and cutoff boundary characterization: `hReserve` and `hMissing`.
* Every finite cluster eventually occurs in the height exhaustion: `hExhausts`.
* Cluster/site shift reindexing: `shiftCluster`, `shiftSite`, `hTerm`, and `hTouches`.
* Area and symmetric-difference estimates at `C₀ exp(-c β)`: the first two conjuncts.
* Cutoff-indexed boundary tail and infinite-height limit: the third and fourth conjuncts.
* Translation covariance of the infinite-height potential: the final conjunct.
* The exponential area constant is chosen directly as `C₀ exp(-c β)` from
 `hAnchoredClusters`, so no separate smallness premise is needed.
-/
theorem isingRestrictedGas_assembled_of_clusterConvergence
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (admitted : ℕ → C → Bool) (U : Finset X → ℝ)
    (rate β C₀ c : ℝ) (A : Finset X)
    (boundary : ℕ → Set X) (distance : ℕ → ℕ)
    (hClusterConvergence : ∀ S : Finset X,
      Summable (fun k => if ClusterMeetsSupport touches k S then term k else 0) ∧
      Summable (fun k => if ClusterMeetsSupport touches k S then |term k| else 0))
    (hAnchoredClusters : ∀ x : X,
      Summable (fun k => if touches k x = true then
        |term k| * Real.exp (reserveExponent k : ℝ) else 0) ∧
      (∑' k, if touches k x = true then
        |term k| * Real.exp (reserveExponent k : ℝ) else 0) ≤
          C₀ * Real.exp (-c * β))
    (hUClusters : ∀ S : Finset X, U S = clusterPotential term touches S)
    (hReserve : ∀ N k, ClusterMeetsSupport touches k A →
      ClusterMeetsSet touches k (boundary N) →
        (rate * distance N : ℝ) ≤ (reserveExponent k : ℝ))
    (hMissing : ∀ N k, ClusterMeetsSupport touches k A → admitted N k = false →
      ClusterMeetsSet touches k (boundary N))
    (hExhausts : ∀ k, ∀ᶠ N : ℕ in Filter.atTop, admitted N k = true)
    (shiftCluster : C ≃ C) (shiftSite : X ≃ X)
    (hTerm : ∀ k, term (shiftCluster k) = term k)
    (hTouches : ∀ k x, touches (shiftCluster k) (shiftSite x) = touches k x) :
    (∀ S : Finset X, |U S| ≤ C₀ * Real.exp (-c * β) * S.card) ∧
      (∀ S T : Finset X, |U S - U T| ≤ C₀ * Real.exp (-c * β) * (S ∆ T).card) ∧
      (∀ N : ℕ,
        |clusterPotentialAtCutoff term touches admitted A N -
          clusterPotential term touches A| ≤
            C₀ * Real.exp (-c * β) * Real.exp (-rate * distance N) * A.card) ∧
      Tendsto (fun N => clusterPotentialAtCutoff term touches admitted A N)
        Filter.atTop (𝓝 (clusterPotential term touches A)) ∧
      clusterPotential term touches (A.map shiftSite.toEmbedding) =
        clusterPotential term touches A := by
  let ε : ℝ := C₀ * Real.exp (-c * β)
  have hAnchored' : ∀ x : X,
      Summable (fun k => if touches k x = true then
        |term k| * Real.exp (reserveExponent k : ℝ) else 0) ∧
      (∑' k, if touches k x = true then
        |term k| * Real.exp (reserveExponent k : ℝ) else 0) ≤ ε := by
    simpa only [ε] using hAnchoredClusters
  have hFinite := isingRestrictedGas_finiteBounds_of_clusterConvergence
    term touches reserveExponent U ε hClusterConvergence hAnchored' hUClusters
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [ε] using hFinite.1
  · simpa [ε] using hFinite.2
  · exact clusterPotential_cutoff_error_le_boundaryTail term touches reserveExponent
      admitted A boundary distance ε rate
      (fun S => (hClusterConvergence S).2) hAnchored' hReserve hMissing
      |> fun h => by simpa only [ε] using h
  · exact clusterPotential_cutoff_tendsto term touches admitted A
      (hClusterConvergence A).2 hExhausts
  · exact clusterPotential_translationCovariant term touches A
      shiftCluster shiftSite hTerm hTouches

end TiltedIsing.Impl.Ising

end
