-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticOrder
public import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all TiltedIsing.Impl.Reference.GMT20UVKineticSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # The fixed-period quadratic Fourier series of the C.3 restart -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- At every retained mode and either chirality the native restart
sums the signed pinned quadratic coefficients on the compact-width
coupling disc. The momentum uses the dilated side and the coefficient
is returned in the original physical normalization. -/
theorem packet7C3Native_twoPoint_hasSum_of_pinnedLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let s := packet7InitialRadius G / 2
        let c := packet7InitialRadius G
        let P := packet7C3Parameters G
        ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)],
          1 ≤ s*L →
          ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
          (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
          ∀ (n : ℤ × ℤ), n ∈ irModes c L → ∀ (ω : ℤˣ),
          let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
          ∀ (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
            (∀ β r, IsFiniteMeasure (U β r).variation) →
            (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
              (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
            ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
              HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * ((s : ℂ) * (P.sqrtDisc : ℂ))) *
                ∑ β : Fin 2 → Bool × Bool,
                  packet7C3ChiralUVQuadraticTest (decide (ω = 1)) (adaptedMode (s*L) n) β (U β r))
                (twoPointKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) n ω) := by
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hWidth s c P L hL hs _ hSide k hk top hTop n hn ω X U hU hLim g hg
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let R := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let j := irEquiv c L (⟨n,hn⟩,ω)
  let Q : Finset (Fin (4*irDim c L)) := {phiIdx j false, phiIdx j true}
  have hQ : Q.card = 2 := Finset.card_pair (phiIdx_false_lt_true j).ne
  obtain ⟨A,hA,hSum⟩ := H G hWidth L hL hSide g hg Q (by omega)
  have hRead : twoPointKernel c L R n ω = (-((L : ℂ)^2)) * (basis _).coord Q R := by
    rw [twoPointKernel, dite_eq_left hn, pairCoeff, mul_neg, neg_mul]
    rfl
  classical
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hpot T hT hSide).continuous
  let χ := decide (ω = 1)
  let q := adaptedMode T n
  let D (x : X) := x (.inl 1) - x (.inl 0)
  let W (β : Fin 2 → Bool × Bool) (M r : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β (.inl 0)
  let a (r : ℕ) := ((g / (P.discriminant : ℂ))^(r+1) * ((s : ℂ) * (P.sqrtDisc : ℂ)))
  have hF (r : ℕ) (β : Fin 2 → Bool × Bool) :
      Tendsto (fun M : ℕ => packet7C3ChiralUVQuadraticTest χ q β (W β M r)) atTop
        (𝓝 (packet7C3ChiralUVQuadraticTest χ q β (U β r))) := by
    let finiteLimit := hU β r
    let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    have hfin (M : ℕ) : IsFiniteMeasure (W β M r).variation :=
      topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hFourier q' := twoPointFourier_tendsto_of_variation D hD (fun M => W β M r)
      (U β r) hfin (hLim β r) q'
    unfold packet7C3ChiralUVQuadraticTest
    split_ifs
    · exact hFourier q
    · exact (hFourier (-q)).neg
    · exact tendsto_const_nhds
  have hEval (r : ℕ) : (-((L : ℂ)^2)) * A r =
      a r * ∑ β, packet7C3ChiralUVQuadraticTest χ q β (U β r) := by
    have ha := ((hA r).comp hcofinal).const_mul (-((L : ℂ)^2))
    have hb := (tendsto_finsetSum Finset.univ fun β _ => hF r β).const_mul (a r)
    apply tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (packet7C3WardUVOrder_twoPoint_eq_pinned_chiral (by omega : 0 < r+1)
      G g L hL k hs hk top M hM (hTop M) n hn ω hSide).symm
  rw [hRead]
  exact HasSum.congr_fun (hSum.mul_left (-((L : ℂ)^2))) fun r => (hEval r).symm

end TiltedIsing.Impl.Reference
