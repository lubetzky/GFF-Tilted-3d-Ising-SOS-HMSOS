-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import TiltedIsing.Impl.RG.SelectedFiniteWindowCanonicalKineticTest
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
import all TiltedIsing.Impl.RG.UVPositiveFieldCoefficientLimit
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits

/-! # Signed ordinary UV coefficients at the physical window period -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The two-leg UV seed at a physical antiperiodic label equals the Taylor
coefficient of the signed native weight at the same finite cutoff. -/
theorem finiteWindow_seedCoeff_eq_canonicalTaylor (w : Window) {r : ℕ} (hr : 0 < r)
    (k : ℤ)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hcut : (w.M : ℤ) = (M : ℤ)+k+1)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top M n)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) w.L)
    (hside : 1 ≤ (packet7InitialRadius w.D / 2)*w.L) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let a := irEquiv c w.L (⟨n,hn⟩, 1)
    let S := ({phiIdx a false, phiIdx a true} : Finset _)
    seedCoeff w w.L r S = taylorV2 r (fun g (t : Fin 0 → ℂ) =>
      coordV2 S (gmt20NativeRestrictModes c c w.L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g Fin.elim0 w.L w.M t))) := by
  intro c P a S
  let hs := Packet7R1.packet7InitialRadius_half_pos w.D
  let : Fact (0 < (packet7InitialRadius w.D / 2) * w.L) := ⟨mul_pos hs w.pos⟩
  have hL := finiteWindow_period_ge_one_of_cutoffSide w hside
  have hμ β := quadraticLift_finite w r hL β
  refine seedCoeff_eq_taylor_of_pinned w hr k hs hk top M hM hcut hN htop n hn hside hμ ?_
  intro β
  exact finiteWindow_quadraticTest_eq_canonical w r hr β n k top M hM hL hside hcut hk
    (fun u => by rw [hcut, htop]) (hμ β)

/-- Each positive ordinary quadratic UV coefficient converges as the physical
window's ultraviolet cutoff is removed at fixed period. -/
theorem finiteWindow_seedCoeff_quadratic_tendsto (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 0 < L) (hSide : 1 ≤ packet7InitialRadius D / 2 * L)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (r : ℕ) (hr : 0 < r) (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L) :
    let a := irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, 1)
    let S := ({phiIdx a false, phiIdx a true} : Finset _)
    ∃ c : ℂ, Tendsto (fun N : ℕ => seedCoeff ⟨D,L,hL,N⟩ L r S) atTop (𝓝 c) := by
  intro a S
  have hS : S.Nonempty := ⟨phiIdx a false, Finset.mem_insert_self ..⟩
  obtain ⟨c, hlim⟩ := wardOrder_tendsto_of_side D hL hSide ε hε hsmall r hS
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  have hRadius := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually
    (eventually_initialRadius_le_uvRadius D)
  refine ⟨c, hlim.congr' ?_⟩
  filter_upwards [hRadius, eventually_ge_atTop ((k+2).toNat)] with N hN hlarge
  let M := ((N : ℤ)-k-1).toNat
  have hcut : (N : ℤ) = (M : ℤ) + k + 1 := by
    have hle : k+2 ≤ (N : ℤ) := (by omega)
    dsimp [M]
    omega
  have hM : 1 ≤ M := by omega
  rw [wardOrder_eq_taylor_of_nonempty D hL N hN r hS]
  exact (finiteWindow_seedCoeff_eq_canonicalTaylor ⟨D,L,hL,N⟩ hr k hk top M hM
    hcut hN (htop L hL M) n hn hSide).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
