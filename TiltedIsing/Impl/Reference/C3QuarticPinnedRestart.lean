-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
public import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
import all TiltedIsing.Impl.Reference.C3QuarticRestartDerivative
import Mathlib.Tactic

/-! # The signed pinned series of the actual fixed-period C.3 quartic -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- Passing to the cutoff limit in the actual quartic of the restarted
action uses its same signed pinned four-field coefficients at every
positive coupling order on a common disc for compact widths. -/
theorem packet7C3WardUVRestart_quartic_hasSum_of_pinnedLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let s := packet7InitialRadius G / 2
        let c := packet7InitialRadius G
        let P := packet7C3Parameters G
        ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
          ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
          (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
          ∀ (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L),
          let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
          ∀ (U : (Fin 4 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
            (∀ β r, IsFiniteMeasure (U β r).variation) →
            (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
              (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
            ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
              HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.discriminant : ℂ)) *
                ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L (s*L) (0, 0) hn β (U β r))
                (quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  classical
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hWidth s c P L hL hs _ hSide k hk top hTop hn X U hU hLim g hg
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let S := packet7C3QuarticSupport c L (0,0) hn
  let R := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  have hCard : S.card = 4 := packet7C3QuarticSupport_card c L (0,0) hn
  obtain ⟨A,hA,hSum⟩ := H G hWidth L hL hSide g hg S (by omega)
  have hRead : quarticKernel c L R = (L : ℂ)^6 * (basis _).coord S R := by
    rw [quarticKernel, dite_eq_left hn]
    rfl
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hpot T hT hSide).continuous
  let W (β : Fin 4 → Bool × Bool) (M r : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β (.inl 0)
  let b (r : ℕ) :=
    ((g / (P.discriminant : ℂ))^(r+1) * (P.discriminant : ℂ)) *
      ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L T (0,0) hn β (U β r)
  have hPair (β : Fin 4 → Bool × Bool) (r : ℕ) :
      Tendsto (fun M => packet7C3QuarticPinnedTest c L T (0,0) hn β (W β M r))
        atTop (𝓝 (packet7C3QuarticPinnedTest c L T (0,0) hn β (U β r))) := by
    have := hU β r
    let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    have hfin (M : ℕ) : IsFiniteMeasure (W β M r).variation :=
      topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    exact (pair_tendsto_of_variation (U β r) (fun M => W β M r) hfin (hLim β r)
      (packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2))
      (quarticPhase_continuous T (0,0) _).measurable 1
      (fun x => (quarticPhase_norm T (0,0) _ x).le)).const_mul _
  have hAB (r : ℕ) : (L : ℂ)^6 * A r = b r := by
    have ha := ((hA r).comp hcofinal).const_mul ((L : ℂ)^6)
    have hb := (tendsto_finsetSum Finset.univ fun β _ => hPair β r).const_mul
      ((g / (P.discriminant : ℂ))^(r+1) * (P.discriminant : ℂ))
    refine tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (packet7C3WardUVOrder_quartic_eq_pinned (r := r+1) (by omega) G g L hL k hs hk
      top M hM (hTop M) (0,0) hn hSide).symm
  change HasSum b _
  rw [← funext hAB, hRead]
  exact hSum.mul_left _

/-- Passing to the cutoff limit in the actual quartic of the restarted
action uses its same signed pinned four-field coefficients at every
positive coupling order. -/
theorem packet7C3WardUVRestart_quartic_hasSum_of_pinnedLimits
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L),
      let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
      ∀ (U : (Fin 4 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
          atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
          HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.discriminant : ℂ)) *
            ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L (s*L) (0, 0) hn β (U β r))
            (quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  intro s c P
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_quartic_hasSum_of_pinnedLimits_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ, hγ, H G rfl⟩

/-- At fixed period the signed pinned series retains the unit first
quartic coefficient. The finite plateau calculation fixes the first
term before either cutoff is removed. -/
theorem packet7C3WardUVRestart_quartic_first_pinned
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (hs : 0 < packet7InitialRadius G/2) [Fact (0 < (packet7InitialRadius G/2)*L)]
    (hside : 1 ≤ (packet7InitialRadius G/2)*L)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G/2) (top : NativeUVC3TopDilation)
    (htop : ∀ (M : ℕ) n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G/2)*L) top M n)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius G) L) :
    let s := packet7InitialRadius G/2
    let T := s*L
    let c := packet7InitialRadius G
    ∀ (U : (Fin 4 → Bool × Bool) → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ β, IsFiniteMeasure (U β).variation) →
      (∀ β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β)
        (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M 1 Fin.elim0 β (.inl 0)))
        atTop (𝓝 0)) →
      (∑ β, packet7C3QuarticPinnedTest c L T (0,0) hn β (U β)) = 1 := by
  classical
  intro s T c U hU hLim
  let P := packet7C3Parameters G
  let g : ℂ := P.discriminant
  have hg : g ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
  let S := packet7C3QuarticSupport c L (0,0) hn
  let hT : 0 < T := mul_pos hs hL
  let C (β : Fin 4 → Bool × Bool) (M : ℕ) := nativeUVC3TopCoefficient T s hT hs top 0 M 1 Fin.elim0 β (.inl 0)
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hpot T hT hside).continuous
  have htest (β : Fin 4 → Bool × Bool) :=
    let finiteLimit := hU β
    (pair_tendsto_of_variation (U β) (C β) (fun M =>
      topCoefficient_finiteVariation (r := 1) T hT s hs hv top 0 M Fin.elim0 β (.inl 0))
      (hLim β) (packet7C3QuarticFourierPhase T (0,0) (fun i => (β i).2))
      (quarticPhase_continuous T (0,0) _).measurable 1
      (fun x => (quarticPhase_norm T (0,0) _ x).le)).const_mul
        (packet7C3QuarticLabelSign c L (0,0) hn β)
  have hsum := (tendsto_finsetSum Finset.univ fun β _ => htest β).const_mul g
  have hEq : g * ∑ β, packet7C3QuarticPinnedTest c L T (0,0) hn β (U β) = g := by
    refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hcofinal.eventually (firstQuartic_eventually_cutoff P c L hL hn)] with M hM hCut
    have hOrder := packet7C3WardUVOrder_quartic_eq_pinned (r := 1) (by omega)
      G g L hL k hs hk top M hM (htop M) (0,0) hn hside
    change (L : ℂ)^6 * packet7C3WardUVOrder G g L ((M : ℤ)+k+1) 1 Fin.elim0 Fin.elim0 S =
      (g/g)^1 * g * ∑ β, packet7C3QuarticPinnedTest c L T (0,0) hn β (C β M) at hOrder
    rw [div_self hg, one_pow, one_mul] at hOrder
    change g = g * ∑ β, packet7C3QuarticPinnedTest c L T (0,0) hn β (C β M)
    rw [← hOrder, packet7C3WardUVOrder_one_quartic_coord G g L _ S
      (packet7C3QuarticSupport_card c L (0,0) hn)]
    have hBare := packet7C3_retainedBareQuartic_eq G g L hL ((M : ℤ)+k+1)
      hCut.1 hn (by rw [hCut.2]; exact one_ne_zero)
    dsimp only at hBare
    rw [quarticKernel, dite_eq_left hn] at hBare
    exact hBare.symm
  exact mul_left_cancel₀ hg (hEq.trans (mul_one g).symm)

end TiltedIsing.Impl.Reference
