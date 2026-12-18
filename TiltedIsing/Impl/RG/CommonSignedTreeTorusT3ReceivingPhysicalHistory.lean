-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingCovariance
import Mathlib.Tactic

/-! # Regrouping the physical receiving sites at a fixed native channel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The receiving-site sum of a regular physical pair, with independent
choices of inherited endpoints. Each inherited endpoint retains its
original derivatives and contributes one field conversion. -/
theorem physicalT3_pairing_sum_mixed_receiving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (l r : JetLeg × Q[T]) (receiveL receiveR : Bool) :
    let f (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      if receive then physicalT3PreparedSiteSlot G A k z p x else if x = p.2 then 1 else 0
    let slot (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      ((p.1.1, if receive then JetMultiIndex.zero else p.1.2), x)
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    (∑ x, ∑ y, f receiveL l x * f receiveR r y * g (slot receiveL l x) (slot receiveR r y)) =
      (if receiveL then U else 1) * (if receiveR then U else 1) * g l r := by
  intro f slot g U
  by_cases hc : l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor r.1.1
  · obtain ⟨⟨b,m⟩,x⟩ := l
    obtain ⟨⟨w,m'⟩,y⟩ := r
    let v := infraredLabelFlavor b
    have hb : b = jetBlackLabel v := by
      have hp := hc.1
      change b.val % 2 = 0 at hp
      apply Fin.ext
      change b.val = 2 * (b.val / 2)
      omega
    have hw : w = jetWhiteLabel v := by
      have hp := hc.2.1
      change w.val % 2 = 1 at hp
      have hv := congrArg Fin.val hc.2.2
      change b.val / 2 = w.val / 2 at hv
      apply Fin.ext
      change w.val = 2 * (b.val / 2) + 1
      omega
    rw [hb, hw]
    cases receiveL <;> cases receiveR
    · simp [f, slot, ite_mul, mul_ite]
    · simpa [f, slot, U, g, mul_assoc, ite_mul, mul_ite] using
        physicalT3_preparedWhite_sum_pairing G A k h z v m m' x y
    · simpa [f, slot, U, g, mul_assoc, ite_mul, mul_ite] using
        physicalT3_preparedBlack_sum_pairing G A k h z v m m' x y
    · by_cases hk : k = 0 <;> simpa [f, slot, U, g, pow_two, hk] using
        physicalT3_preparedBoth_sum_pairing G A k h z v m m' x y
  · have hzero (u v : Q[T]) : g (slot receiveL l u) (slot receiveR r v) = 0 := by
      simp only [g, slot, physicalTorusPairing, hc, ite_false]
    have hzero' : g l r = 0 := by simp only [g, physicalTorusPairing, hc, ite_false]
    simp only [hzero, hzero', mul_zero, Finset.sum_const_zero]

/-- At a fixed regular BBF history the complete receiving sums replace
the selected lines and all residual entries by physical pairings at
the original emitted sites. The native Wick and deletion signs and
external extraction are those of the same labelled channel. -/
theorem physicalT3_bbfChannel_sum_mixed_receiving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (hist : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (black white : Fin q → JetLeg × Q[T]) (receiveB receiveW : Fin q → Bool) :
    let f (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      if receive then physicalT3PreparedSiteSlot G A k z p x else if x = p.2 then 1 else 0
    let slot (receive : Bool) (p : JetLeg × Q[T]) (x : Q[T]) :=
      ((p.1.1, if receive then JetMultiIndex.zero else p.1.2), x)
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    let term (p : (Fin q → Q[T]) × (Fin q → Q[T])) :=
      ((∏ i, f (receiveB i) (black i) (p.1 i)) *
        (∏ j, f (receiveW j) (white j) (p.2 j))) *
        renormalizedVertexBBFChannel a
          (fun i j => g (slot (receiveB i) (black i) (p.1 i))
            (slot (receiveW j) (white j) (p.2 j))) hist.1.val hist.2.val
    let regrouped :=
      ((∏ i, if receiveB i then U else 1) * (∏ j, if receiveW j then U else 1)) *
        renormalizedVertexBBFChannel a (fun i j => g (black i) (white j)) hist.1.val hist.2.val
    (∑ p, term p) = regrouped ∧
      ∀ window : Finset ((Fin q → Q[T]) × (Fin q → Q[T])),
        (∑ p ∈ window, term p) = regrouped - ∑ p ∈ Finset.univ \ window, term p := by
  intro f slot g U term regrouped
  have hp (i j : Fin q) :
      (∑ x, ∑ y, f (receiveB i) (black i) x * f (receiveW j) (white j) y *
        g (slot (receiveB i) (black i) x) (slot (receiveW j) (white j) y)) =
      (if receiveB i then U else 1) * (if receiveW j then U else 1) * g (black i) (white j) :=
    physicalT3_pairing_sum_mixed_receiving G A k h z (black i) (white j) (receiveB i) (receiveW j)
  have hfull : (∑ p, term p) = regrouped := by
    rw [Fintype.sum_prod_type]
    dsimp only [term, regrouped]
    rw [wickHistory_sum_channel a hist
      (fun i => f (receiveB i) (black i)) (fun j => f (receiveW j) (white j))
      (fun i j x y => g (slot (receiveB i) (black i) x) (slot (receiveW j) (white j) y))]
    simp_rw [hp]
    exact wickHistory_channel_scale_slots a hist
      (fun i => if receiveB i then U else 1) (fun j => if receiveW j then U else 1)
      (fun i j => g (black i) (white j))
  refine ⟨hfull, fun window => ?_⟩
  have hsplit := Finset.sum_sdiff (Finset.subset_univ window) (f := term)
  rw [hfull] at hsplit
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hsplit)

/-- Removing one off-diagonal receiving assignment can change the
actual signed sum at a regular pairing entry. The remaining window
contains every other pair of receiving sites. -/
theorem physicalT3_pairing_erase_offDiagonal_ne_full_of_active_drop
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (v : Fin 2)
    (χ η : AddChar Q[T] ℂ)
    (hscale : (if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))) ≠ 0)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A)) (v, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A)) (v, η)) = 0)
    (hc : physicalTorusGridMatrix G A k h (G.grid.symm (v, χ)) (G.grid.symm (v, χ)) ≠ 0) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let term (y : Q[T]) (p : Q[T] × Q[T]) :=
      physicalT3PreparedSiteSlot G A k z ((b, JetMultiIndex.zero), 0) p.1 *
        physicalT3PreparedSiteSlot G A k z ((w, JetMultiIndex.zero), y) p.2 *
        g ((b, JetMultiIndex.zero), p.1) ((w, JetMultiIndex.zero), p.2)
    ∃ (y : Q[T]) (p : Q[T] × Q[T]),
      (¬ ∃ x : ℤ × ℤ, (x : Q[T]) = 0 ∧ (x : Q[T]) = p.1) ∧
      (∑ u ∈ Finset.univ.erase p, term y u) ≠ ∑ u, term y u := by
  intro b w g term
  obtain ⟨r, t, y, ht, hlift⟩ :=
    physicalT3_nonzero_offDiagonal_pairing_term_of_active_drop G A k h z v χ η hscale hχ hη hc
  refine ⟨y, (r,t), hlift, fun hEq => ?_⟩
  have hsplit := Finset.sum_erase_add Finset.univ (term y) (Finset.mem_univ (r,t))
  exact ht (add_left_cancel (hsplit.trans (by simpa only [add_zero] using hEq.symm)))

end TiltedIsing.Impl.RG.Packet3
