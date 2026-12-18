-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedRetainedSymbols
public import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import Mathlib.Tactic

/-! # The conserved half of the marked signed sums

The marked signed-sum identity `FirstShellMarkedSignedSums` splits, as the ordinary one does
(`firstShellSignedSums_of_conservedSums`), into a conserved half (zero signed mode momentum and
flavor neutral labels) and the rest, which follows from the flavor neutrality and the exact
momentum support of the kernel, the flavor neutrality of the plane rows, and the support of the
contact coordinate on conserved neutral retained coordinates. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

/-- The conserved half of the marked signed-sum identity: at retained coordinates with zero signed
torus momentum and flavor neutral labels, the plane label terms of the sector-one rows pushed
forward to the fermion slots sum to the symbol of the kernel minus the contact coordinate. -/
def FirstShellMarkedConservedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L)) : Prop := by
  classical
  exact let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
      (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
        referenceDensityShellMomentum (c / 2 * L) (m k).1.val) = 0 →
      (∑ k, referenceFlavorCharge (α k)) = 0 →
      HasSum (fun l => (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) *
          planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
            (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
            (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
            (fun l => (V 1 l).map
              (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
            (n + 2) l α q)
        ((K.symbol (n + 1) α q) -
          (∏ k, if p k then (1 : ℂ) else -1) * ((L : ℂ) ^ 2) ^ (n + 1) * a *
            (basis _).coord u (X L))

/-- Support of the contact coordinate on the conserved neutral retained coordinates: the
coordinate of `X L` at a retained coordinate vanishes unless the signed torus momentum is zero and
the labels are flavor neutral. -/
def FirstShellContactSupport (G : AdaptedInfraredCutoffData)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L)) : Prop := by
  classical
  exact let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      (basis _).coord u (X L) ≠ 0 →
        (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
          referenceDensityShellMomentum (c / 2 * L) (m k).1.val) = 0 ∧
        (∑ k, referenceFlavorCharge (α k)) = 0

/-- Coordinate form of the support half with a contact term: at a retained coordinate the
nonconserved and non-neutral cases are settled by the exact momentum support and flavor neutrality
of the kernel and by the support of the contact coordinate; the remaining case is the conserved
hypothesis. -/
theorem firstShellMarked_coordinate_of_conserved {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (R : ℝ)
    (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport R)
    {I : Type*} {n : ℕ} (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : ∀ k, momentumNorm (q k) ≤ R) (P : Prop) (dec₁ : Decidable P)
    (dec₂ : Decidable (InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k)))
    (hP : P ↔ (∑ k, jetLabelSign (α k) • q k) = 0)
    (F : I → ℂ) (hF : (∑ k, referenceFlavorCharge (α k)) ≠ 0 → ∀ l, F l = 0)
    (contact : ℂ) (hcontact : contact ≠ 0 → P ∧ (∑ k, referenceFlavorCharge (α k)) = 0)
    (hC : P → (∑ k, referenceFlavorCharge (α k)) = 0 →
      HasSum F (K.symbol (n + 1) α q - contact)) :
    HasSum (fun l => @ite _ P dec₁ (F l) 0)
      (@ite _ (InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k)) dec₂
        (K.symbol (n + 1) α q) 0 - contact) := by
  by_cases hPN : P ∧ (∑ k, referenceFlavorCharge (α k)) = 0
  · obtain ⟨hS, hn⟩ := hPN
    have hfun : (fun l => @ite _ P dec₁ (F l) 0) = F := by
      funext l
      exact if_pos hS
    rw [hfun]
    have hH : ∑ k, infraredPhysicalMomenta p α q k = 0 := by
      rw [infraredPhysicalMomenta_sum_of_neutral p α q hn]
      exact hP.mp hS
    have hrec : InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k) := by
      rw [hH]
      exact ⟨0, 0, by ext <;> simp⟩
    rw [if_pos hrec]
    exact hC hS hn
  · have hc0 : contact = 0 := by
      by_contra h
      exact hPN (hcontact h)
    rw [hc0, sub_zero]
    exact firstShell_coordinate_of_conserved K R hFlav hSupp α q hq P dec₁ dec₂ hP F hF
      (fun hS hn => absurd ⟨hS, hn⟩ hPN)

/-- **The marked signed sums from their conserved half.**  The marked signed-sum identity follows
from its conserved half, the flavor neutrality and exact momentum support of the kernel, the flavor
neutrality of the sector-one rows, the support of the contact coordinate, and the momentum bound of
the retained modes.  The nonconserved and non-neutral retained coordinates are handled here. -/
theorem firstShellMarkedSignedSums_of_conservedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L))
    (R : ℝ) (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport R)
    (hNeut : ∀ l, PlaneFlavourNeutral G ((nativePositionTrackLabels B 1).2.colors 1 l) ∨
      V 1 l = 0)
    (hX : FirstShellContactSupport G X)
    (hR : FirstShellRetainedMomentaBound G R) (hCons : FirstShellMarkedConservedSums B G V K a X) :
    FirstShellMarkedSignedSums B G V K a X := by
  classical
  unfold FirstShellMarkedSignedSums
  simp only []
  filter_upwards [hR, hCons, hX] with L hRL hCL hXL
  intro hT n u hn i p hu hMask
  have hq := hRL hT n u hn i p hu hMask
  have hC := hCL hT n u hn i p hu hMask
  have hXu := hXL hT n u hn i p hu
  simp only [] at hC hXu
  refine firstShellMarked_coordinate_of_conserved K R hFlav hSupp _ _ hq _ _ _
    ((retained_signedMomentum_zero_iff G L (fun k => ((irEquiv (packet7InitialRadius G) L).symm
      (i k)).1.val) (fun k => ((irEquiv (packet7InitialRadius G) L).symm (i k)).2) p))
    _ (fun hn l => ?_) _ (fun hc => hXu (right_ne_zero_of_mul hc)) hC
  rw [planeLabelTerm_eq_zero_of_not_neutral G _ _ _ _ _ l ?_ _ _ hn, mul_zero]
  rcases hNeut l with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [h])

end TiltedIsing.Impl.Reference.Packet7R1
