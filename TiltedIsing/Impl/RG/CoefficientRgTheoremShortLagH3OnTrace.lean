-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndProbe
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import all TiltedIsing.Impl.RG.AtomicCovarianceOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun PlaneContract
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped ENNReal BigOperators

private theorem compactF54_transport
    (Ac Ac' : AdaptedInfraredCutoffData) (hi : Ac = Ac')
    (g r : ℝ) (c : Fin 3 → Fin 2 → ℂ) (v : ℂ)
    (X : Item5PrescribedExpansion (physicalKernelChart Ac false))
    (h : Packet8F54PlaneIdentity (physicalNativeShellChart Ac) g r
      (packet9ChiralityTransport (physicalNativeShellChart Ac) c) v X) :
    Packet8F54PlaneIdentity (physicalNativeShellChart Ac') g r
      (packet9ChiralityTransport (physicalNativeShellChart Ac') c) v
      ((hi ▸ X) : Item5PrescribedExpansion (physicalKernelChart Ac' false)) := by
  subst Ac'
  exact h

/-- The identity on the compact member, on a disc chosen before the
chart point and all pinned orders. -/
@[expose] def ShortLagCompactF54At {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  let S := P.hRun.selection
  ∃ d > (0 : ℝ), ∀ (i : P.weights.weights × DressedSourceParameter S.s.val S.b),
    let Ac := movingNativeChart (S.P.O i.1 i.2)
    let D := packet7C3SelectedChart S.P i
    ∀ (g : ℝ), ‖g‖ < d →
    ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
      (hfin : ∀ (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool),
        (∑' n : ℕ, (((g : ℂ) /
          (packet7C3Parameters (physicalNativeShellChart Ac)).discriminant)^n •
          V f m hf χ α n).variation Set.univ) ≠ ⊤),
    V.PinnedViaUV D → ∀ ell : ℝ, 0 < ell →
    Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D c) (((ell : ℂ)^2)⁻¹)
      ((routeBRestoreInitialOrdinaryQuartic Ac g
        (routeBOrientedTaylorRun Ac 1 g c V hfin)).routeBScale (ell : ℂ))

/-- Move the compact member's identity to the matched stopped trace
on the selected coupling disc and the literal moving chart. -/
theorem shortLagRouteBH3On_of_compactF54
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (Cd r : ℝ)
    (hQuartic : Packet8AtomicQuarticOn P)
    (hMember : ShortLagCompactF54At P r) :
    ShortLagRouteBH3On P Cd r := by
  unfold ShortLagCompactF54At at hMember
  obtain ⟨d, hd, hAt⟩ := hMember
  have hCold := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic hd
  unfold ShortLagRouteBH3On Packet8AtomicEventuallyOn
  refine hCold.mono ?_
  intro β₀ hColdAt hbase β hβ hb x y hx
  dsimp only
  intro hdens i hi V hfin hPinned ell hEll
  let c := (Classical.choice hdens).c
  have hF54 := hAt i _ (hColdAt hbase β hβ hb x y hx) c V hfin hPinned ell hEll
  exact compactF54_transport _ _ hi _ r c _ _ hF54

end TiltedIsing.Impl.RG.Weak51
