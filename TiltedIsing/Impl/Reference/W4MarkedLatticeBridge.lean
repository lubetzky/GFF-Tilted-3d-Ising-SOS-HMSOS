-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedConservedHalf
public import TiltedIsing.Impl.Reference.W4FirstShellConservedHalf
import Mathlib.Tactic

/-! # From the plane label sum to the lattice conserved sums (marked, first shell)

The marked analogue of `firstShellConservedSums_of_symbolInvClosed`: a plane label-sum identity on
the strict adapted disc of radius `2 * infraredScale G.shell 0`, whose right-hand side carries a
momentum independent constant `T n β`, gives `FirstShellMarkedConservedSums` at every retained
coordinate, provided `T n α` equals the contact term at that coordinate. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

/-- **The lattice step.**  A plane label-sum identity with constant `T`, valid at conserved
physical momenta on the strict disc of radius `2 * infraredScale G.shell 0`, gives the marked
conserved sums on the lattice once `T` agrees with the contact term at the retained coordinates
of conserved neutral signed momentum.  The retained quasi-momenta of the receiving mask of depth
one lie in the closed disc of radius `2 * infraredScale G.shell 1`, which is strictly smaller. -/
theorem firstShellMarkedConservedSums_of_planeLabelSum
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L))
    (T : ∀ n : ℕ, (Fin (n + 2) → Fin 4) → ℂ)
    (hPlane : ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
      (∀ k, momentumNorm (G.A (p k)) < 2 * infraredScale G.shell 0) →
      (∑ k, infraredPhysicalMomenta G.shell.p β p k = 0) →
      HasSum (fun l => (packet7C3SeedPhysicalFactor G (d + 2) : ℂ) *
          planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
            (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
            (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
            (fun l => (V 1 l).map
              (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
            (d + 2) l β p)
        (K.symbol (d + 1) β p - T d β))
    (hContact : ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ (n : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
        (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool),
        (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
        (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 Z) =
          (basis _).coord u Z) →
        (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
          referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
            ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0 →
        (∑ k, referenceFlavorCharge (packet7C3SeedJetLabel G
          ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))) = 0 →
        T n (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2
            (p k)) =
          (∏ k, if p k then (1 : ℂ) else -1) * ((L : ℂ) ^ 2) ^ (n + 1) * a *
            (basis _).coord u (X L)) :
    FirstShellMarkedConservedSums B G V K a X := by
  classical
  unfold FirstShellMarkedConservedSums
  filter_upwards [hContact] with L hC
  intro hT n u hn i p hu hMask m α q hS hn'
  have hlow : ∀ k, i k ∈ lowShellModes (packet7InitialRadius G) L 1 := fun k =>
    retained_mode_mem_lowShell _ L 1 u hMask (i k) (p k) (by
      rw [← hu k]
      exact Finset.orderEmbOfFin_mem u hn k)
  have hreg : ∀ k, momentumNorm (G.A (q k)) < 2 * infraredScale G.shell 0 := fun k =>
    lt_of_le_of_lt (retained_mode_adaptedNorm_le G 1 L (i k) (hlow k)) (by
      have := G.shell.dStar.property
      rw [infraredScale_succ]
      have h0 : 0 < infraredScale G.shell 0 := by
        unfold infraredScale; simpa using this
      linarith)
  have hcons : ∑ k, infraredPhysicalMomenta G.shell.p α q k = 0 := by
    rw [infraredPhysicalMomenta_sum_of_neutral G.shell.p α q hn']
    exact (retained_signedMomentum_zero_iff G L (fun k => (m k).1.val) (fun k => (m k).2) p).mp hS
  have h := hPlane n α q hreg hcons
  rw [hC hT n u hn i p hu hMask hS hn'] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
