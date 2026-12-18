-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverRows
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc

/-! # Absolute rows on the witness of the selected incoming Fourier identity -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Select the receiver from the incoming identity and use its prepared
activities to price the absolute Taylor-localized rows on that state. -/
theorem routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hIncoming : Packet9RouteBSelectedLocalizedIncoming support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi →
      ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let cB (a : Fin 3) (χ : Bool) := c a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}).toPrimitive
        ∃ (T Uord : State) (k ρ C : ℝ), 0 < k ∧ 1 ≤ ρ ∧ 0 < C ∧
          κ = k / Real.sqrt 2 ∧ T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
          absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g cB j (T j)) ∧
          (∀ j, RouteBReceiverLocalizedAt D g k ρ C 2 T Uord j) ∧
          ∀ j, Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.sourcePrepared j)
            (routeBReceiverAlternated (prepared D g j (T j))) := by
  obtain ⟨S₁, hS₁, hLoc⟩ := hIncoming
  obtain ⟨S₂, hS₂, hHist⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs band hb hbπ
  obtain ⟨cap, hcap, hRows⟩ := routeB_receiverAbsoluteRows_of_preparedActivity_and_quarticBound P
  let reserve := (32 * Real.sqrt (384 / Real.pi^2))^2
  obtain ⟨k, hk, hkcap, ρ, hρ₁, hρ, C, hC, d₁, hd₁, hState⟩ :=
    hLoc P (hs.trans (min_le_left ..)) band hb hbπ cap reserve hcap
  obtain ⟨d₂, L, hd₂, hL, hQuart⟩ := hHist P (hs.trans (min_le_right ..))
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ / 16 := by
    dsimp only [reserve] at hρ
    rw [Real.sqrt_sq (by positivity)] at hρ
    linarith [Real.sqrt_nonneg (384 / Real.pi^2)]
  obtain ⟨d₃, hd₃, hAbs⟩ := hRows k ρ C L hk hkcap hWide hC.le hL.le
  refine ⟨k / Real.sqrt 2, by positivity, min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_⟩
  as_aux_lemma =>
    intro i g hg A D F hfin c hPin cB Z Q
    obtain ⟨hg₁, hg₂, hg₃⟩ := (lt_min_iff.mp hg).imp_right lt_min_iff.mp
    obtain ⟨T, Uord, hSeed, H⟩ := (hState i g hg₁).2 F hfin c hPin 2
    have hL4 (j : ℕ) : RouteBReceiverLocalizedAt D g k ρ C 2 T Uord j := (H j).2
    have hQuartic j : ‖packet7C3ComplexQuartic D j g‖ ≤ L * ‖g‖ := by
      have hg₂' : ‖(g : ℂ)‖ < d₂ := by simpa only [Complex.norm_real] using hg₂
      simpa only [Complex.norm_real] using (hQuart i (g : ℂ) hg₂' j).2
    refine ⟨T, Uord, k, ρ, C, hk, hρ₁, hC, rfl, hSeed, ?_, hL4, fun j => (H j).1⟩
    exact hAbs i g cB T hg₃ (fun j => (hL4 j).1) hQuartic (fun j => (hL4 j).2.1)
      (fun j m _ hm => (hL4 j).2.2.1 m hm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
