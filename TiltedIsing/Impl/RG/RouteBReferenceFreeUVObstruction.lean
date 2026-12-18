-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFreeDiagonal
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import TiltedIsing.Impl.RG.RouteBReferenceFreePreparedSupport
import TiltedIsing.Impl.RG.RouteBReferenceFermiCutoff
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm

/-! # The free diagonal on the UV-first sampled endpoint -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem routeB_freeUVOrder_eq_zero_of_aboveDegree
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders)
    (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (hdegree : 2*m < f) (top : NativeUVC3TopDilation)
    (hUV : ∀ E, MeasurableSet E →
      let s := packet7InitialRadius D / 2
      ViaUV D 0 (fun L hL M =>
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < s * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D) top
          0 M 0 χ α (.inl ⟨0, by omega⟩) E) (V f m hf χ α 0 E)) :
    V f m hf χ α 0 = 0 := by
  ext E hE : 1
  let s := packet7InitialRadius D / 2
  have hz (L : ℝ) (hL : 0 < L) (M : ℕ) :
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D) top
        0 M 0 χ α (.inl ⟨0, by omega⟩) = 0 := by
    intro hT
    letI : Fact (0 < s * L) := ⟨hT⟩
    exact nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by simpa using hdegree)
      (s*L) s hT (packet7C3PositionScale_pos D) top 0 M χ α (.inl ⟨0, by omega⟩)
  have h := (hUV E hE).2
  have hv : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (V f m hf χ α 0 E)) := by
    refine h.congr fun L => ?_
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr fun M => ?_
    dsimp only
    by_cases hL : 0 < L
    · rw [dif_pos hL]
      have hm := congrArg (fun μ : VM f m => μ E) (hz L hL M)
      simpa only [zero_apply] using hm.symm
    · rw [dif_neg hL]
  simpa only [zero_apply] using (tendsto_nhds_unique hv tendsto_const_nhds)

/-- The shell-zero diagonal equality fails at zero coupling for the
current mixed sampled endpoint on a native half-scale chart, with UV
orders identified by the actual coefficient limits. -/
theorem routeBTaylorSeed_free_diagonal_ne_of_uvOrders
    (O : AdaptedInfraredCutoffData) (b : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (e : CoefficientRgEdge) (i : Fin 2) (hc : c e.2 i ≠ 0)
    (hp : ∀ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) k,
      ∀ᵐ x ∂(V 2 1 (by decide) χ α k).variation, x (.inl 0) = 0) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let X := routeBTaylorSeed (packet8RouteBReferenceMixedRun A b 0 c V hfin)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    ‖D.shell.p i‖ ≤ Real.pi →
    (∀ f m (hf : 2 ≤ f) χ α, 2*m < f → ∀ E, MeasurableSet E →
      let s := packet7InitialRadius D / 2
      ViaUV D 0 (fun L hL M =>
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < s * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D)
          ⟨1, by norm_num⟩ 0 M 0 χ α (.inl ⟨0, by omega⟩) E) (V f m hf χ α 0 E)) →
    X.toPrimitive.bilinearRead 0 e i i ≠
      c e.2 i * (nativeDivisor D 0 1 * packet7C3Density D 0 1 w) := by
  intro A D X w hπ hUV
  have hV f m hf χ α hd : V f m hf χ α 0 = 0 :=
    routeB_freeUVOrder_eq_zero_of_aboveDegree D V f m hf χ α hd ⟨1, by norm_num⟩
      (hUV f m hf χ α hd)
  obtain ⟨hOrd, hQuad⟩ := routeBTaylorSeed_free_prepared_support_of_zeroOrder A b c V hfin hV e
  exact routeBTaylorSeed_free_diagonal_ne_of_fermiCutoff A b c V hfin hb hbπ e i hp hπ
    (routeB_nativeHalfScale_cutoff_at_fermi_eq_zero O i) hOrd hQuad hc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
