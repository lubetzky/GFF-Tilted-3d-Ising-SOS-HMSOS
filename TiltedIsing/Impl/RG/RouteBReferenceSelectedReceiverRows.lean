-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverSelectedPrice
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc

/-! # Absolute rows on the selected localized receiver -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The localized receiver has absolute rows at the two-source price on the
state whose positive-field successors are the signed setwise sums. -/
theorem routeB_selectedReceiverAbsoluteRows_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let cB (a : Fin 3) (χ : Bool) := c a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
        ∃ (T Uord : State) (k ρ C : ℝ), 0 < k ∧ 1 ≤ ρ ∧ 0 < C ∧
          κ = k / Real.sqrt 2 ∧ T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
          absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g cB j (T j)) ∧
          (∀ j, RouteBReceiverLocalizedAt D g k ρ C 2 T Uord j) := by
  obtain ⟨S₁, hS₁, hLoc⟩ :=
    packet9RouteB_selectedLocalizedReceiving_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hHist⟩ :=
    packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs
  obtain ⟨cap, hcap, hRows⟩ := routeB_receiverAbsoluteRows_of_preparedActivity_and_quarticBound P
  let reserve := (32 * Real.sqrt (384 / Real.pi^2))^2
  obtain ⟨k, hk, hkcap, ρ, hρ₁, hρ, C, hC, d₁, hd₁, hState⟩ :=
    hLoc P (hs.trans (min_le_left ..)) cap reserve hcap
  obtain ⟨d₂, L, hd₂, hL, hQuart⟩ := hHist P (hs.trans (min_le_right ..))
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ / 16 := by
    dsimp only [reserve] at hρ
    rw [Real.sqrt_sq (by positivity)] at hρ
    linarith [Real.sqrt_nonneg (384 / Real.pi^2)]
  obtain ⟨d₃, hd₃, hAbs⟩ := hRows k ρ C L hk hkcap hWide hC.le hL.le
  refine ⟨k / Real.sqrt 2, by positivity, min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_⟩
  as_aux_lemma =>
    intro i g hg D F hfin c hPin cB
    obtain ⟨hg₁, hg₂, hg₃⟩ := (lt_min_iff.mp hg).imp_right lt_min_iff.mp
    obtain ⟨T, Uord, hSeed, H⟩ := (hState i g hg₁).2 F hfin c hPin 2
    refine ⟨T, Uord, k, ρ, C, hk, hρ₁, hC, rfl, hSeed, hAbs i g cB T hg₃ (fun j => (H j).1) ?_ (fun j => (H j).2.1)
      (fun j m _ hm => (H j).2.2.1 m hm), H⟩
    · intro j
      have hg₂' : ‖(g : ℂ)‖ < d₂ := by simpa only [Complex.norm_real] using hg₂
      simpa only [Complex.norm_real] using (hQuart i (g : ℂ) hg₂' j).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
