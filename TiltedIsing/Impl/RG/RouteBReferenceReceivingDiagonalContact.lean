-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackRestore
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal

/-! # Restore the two native contacts from the sampled diagonal -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Removing the common outgoing divisor and exchanging the exterior
labels gives the two signed native contacts of the canonical kernel. -/
theorem Item5PrimitivePrefix.receivingNativeContact_of_diagonalRead
    (A : AdaptedInfraredCutoffData)
    (X : Item5PrimitivePrefix (physicalKernelChart A false)) (g : ℝ) (j : ℕ) (e : Fin 3)
    (c : Fin 2 → ℂ) (K L : JetKernel (physicalKernelChart A false).p)
    (hCov : PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared j)) :
    let D := physicalNativeShellChart A
    let ζ := 1 + (X.history (j+1)).2
    let U := fun l => sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    ζ ≠ 0 → ∀ {κ ρ s : ℝ}, 0 ≤ κ → 0 < ρ → 0 < s →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [(0,e)] z.1 z.2.1 z.2.2‖) →
    (∀ n α x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n α x) (K.value n α x)) →
    (∀ n α q, K.symbol n α q = (L.normalize ζ).symbol n α q) →
    (∀ i, X.bilinearRead j (0,e) i i = c i * (nativeDivisor D g (j+1) *
      packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) →
    ∀ w : ℤˣ, L.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 =
      (-c (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))) *
        (nativeDivisor D g (j+1) * packet7C3ComplexDensity D g (j+1) w) := by
  intro D ζ U hζ κ ρ s hκ hρ hs hMass hRaw hSymbol hDiag w
  have hRawDiag (i : Fin 2) :
      L.symbol 1 ![jetBlackLabel i, jetWhiteLabel i] 0 = X.bilinearRead j (0,e) i i := by
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    have h := X.zeroTransfer_untrimmed_diagonal_symbol j e i K hCov hκ hρ hs hMass
      (fun m x => hRaw 2 (fun l => (α l,m l)) x)
    rw [hSymbol, JetKernel.symbol_normalize] at h
    rw [show (1 + 1) / 2 = (1 : ℕ) by decide, pow_one] at h
    exact mul_left_cancel₀ (inv_ne_zero hζ) h
  let Q (i : Fin 2) := c i * (nativeDivisor D g (j+1) *
    packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))
  have hQ (i : Fin 2) : L.symbol 1 ![jetBlackLabel i, jetWhiteLabel i] 0 = Q i :=
    (hRawDiag i).trans (hDiag i)
  let t := referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1)
  have ht : packet7C3Chirality (referenceLatticeOrientedFlavor D t) = w := by
    dsimp only [t]
    rw [referenceLatticeOrientedFlavor_involutive]
    rcases Int.units_eq_one_or w with rfl | rfl <;> decide
  calc
    _ = -Q t := routeB_nativeContact_pair_of_diagonal D L Q hQ w
    _ = _ := by
      dsimp only [Q]
      rw [ht, ← packet7C3ComplexDensity_real, neg_mul]

end TiltedIsing.Impl.RG.Packet3
