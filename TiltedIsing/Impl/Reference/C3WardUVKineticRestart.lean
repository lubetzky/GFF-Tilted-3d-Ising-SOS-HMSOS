-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticMesh
public import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.GMT20UVKineticSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # Fixed-period kinetic series on the actual C.3 UV restart -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- Taking the UV limit at fixed period in each signed order identifies
the kinetic readout of the actual ordinary restart with their sum. The
coefficient measures are the total-variation limits from the same
finite Gaussian band. The coupling disc is common to compact widths. -/
theorem packet7C3WardUVRestart_gradTwo_hasSum_of_pinnedLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let s := packet7InitialRadius G / 2
        let c := packet7InitialRadius G
        let P := packet7C3Parameters G
        ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)],
          1 ≤ s*L →
          ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
          (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
          (∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
          let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
          let D (x : X) := x (.inl 1) - x (.inl 0)
          ∀ (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
            (∀ β r, IsFiniteMeasure (U β r).variation) →
            (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
              (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
            ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
              HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
                ∑ β : Fin 2 → Bool × Bool,
                  if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
                      (β 0 = (true, false) ∧ β 1 = (true, true)) then
                    twoPointFourierMeshTwo (s*L) ((U β r).map D)
                  else 0)
                ((finiteLocalValues c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad 1).2 := by
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hWidth s c P L hL hs _ hSide k hk top hTop hMode X D U hU hLim g hg
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let R := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let E : Finset (ℤ × ℤ) := {(0, 0), (0, -1), (-1, 0), (-1, -1)}
  have hOrder (n : ℤ × ℤ) (hn : n ∈ E) :
      let j := irEquiv c L (⟨n, hMode n hn⟩, (1 : ℤˣ))
      let Q := ({phiIdx j false, phiIdx j true} : Finset (Fin (4*irDim c L)))
      ∃ A : ℕ → ℂ,
        (∀ r, Tendsto (fun N : ℤ => (-((L : ℂ)^2)) *
          packet7C3WardUVOrder G g L N (r+1) Fin.elim0 Fin.elim0 Q)
          atTop (𝓝 (A r))) ∧ HasSum A (twoPointKernel c L R n 1) := by
    intro j Q
    have hQ : Q.card = 2 := Finset.card_pair (phiIdx_false_lt_true j).ne
    obtain ⟨A,hA,hSum⟩ := H G hWidth L hL hSide g hg Q (by omega)
    refine ⟨fun r => (-((L : ℂ)^2)) * A r, fun r => (hA r).const_mul _, ?_⟩
    have hRead : twoPointKernel c L R n 1 = (-((L : ℂ)^2)) * (basis _).coord Q R := by
      rw [twoPointKernel, dite_eq_left (hMode n hn), pairCoeff, mul_neg, neg_mul]
      rfl
    exact hRead.symm ▸ hSum.mul_left _
  obtain ⟨A₀,hA₀,h₀⟩ := hOrder (0,0) (by simp [E])
  obtain ⟨A₁,hA₁,h₁⟩ := hOrder (0,-1) (by simp [E])
  obtain ⟨A₂,hA₂,h₂⟩ := hOrder (-1,0) (by simp [E])
  obtain ⟨A₃,hA₃,h₃⟩ := hOrder (-1,-1) (by simp [E])
  let scale := (L : ℂ) / (4 * Real.pi)
  let a r := scale * (A₀ r - A₁ r + A₂ r - A₃ r)
  have hSum : HasSum a ((finiteLocalValues c L R).grad 1).2 :=
    (((h₀.sub h₁).add h₂).sub h₃).mul_left scale
  let indicator (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  classical
  let W (β : Fin 2 → Bool × Bool) (M r : ℕ) := nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β (.inl 0)
  let b r := ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
    ∑ β : Fin 2 → Bool × Bool,
      if indicator β then twoPointFourierMeshTwo T ((U β r).map D) else 0
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hpot T hT hSide).continuous
  have hF (r : ℕ) (β : Fin 2 → Bool × Bool) :
      Tendsto (fun M : ℕ => twoPointFourierMeshTwo T ((W β M r).map D))
        atTop (𝓝 (twoPointFourierMeshTwo T ((U β r).map D))) := by
    have := hU β r
    let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    have hfin (M : ℕ) : IsFiniteMeasure (W β M r).variation :=
      topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hq (n : ℤ × ℤ) :=
      twoPointFourier_tendsto_of_variation D hD (fun M => W β M r) (U β r) hfin (hLim β r)
        (adaptedMode T n)
    exact ((((hq (0,0)).sub (hq (0,-1))).add (hq (-1,0))).sub (hq (-1,-1))).const_smul _
  have hab (r : ℕ) : a r = b r := by
    have ha := (((((hA₀ r).comp hcofinal).sub ((hA₁ r).comp hcofinal)).add
      ((hA₂ r).comp hcofinal)).sub ((hA₃ r).comp hcofinal)).const_mul scale
    have hEach (β : Fin 2 → Bool × Bool) :
        Tendsto (fun M : ℕ => if indicator β then twoPointFourierMeshTwo T ((W β M r).map D) else 0)
          atTop (𝓝 (if indicator β then twoPointFourierMeshTwo T ((U β r).map D) else 0)) := by
      by_cases h : indicator β
      · simpa only [ite_eq_left h] using hF r β
      · simpa only [ite_eq_right h] using
          (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
    have hb := (tendsto_finsetSum Finset.univ fun β _ => hEach β).const_mul
      ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ))
    refine tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (packet7C3WardUVOrder_gradTwo_eq_pinned (r := r+1) (by omega) G g L hL k hs hk
      top M hM (hTop M) hMode hSide).symm
  change HasSum b _
  rw [← funext hab]
  exact hSum

/-- Taking the UV limit at fixed period in each signed order identifies
the kinetic readout of the actual ordinary restart with their sum. The
coefficient measures are the total-variation limits from the same
finite Gaussian band; the two orientations retain their centred signs. -/
theorem packet7C3WardUVRestart_gradTwo_hasSum_of_pinnedLimits
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)],
      1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      (∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
      let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∀ (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
          atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
          HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
            ∑ β : Fin 2 → Bool × Bool,
              if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
                  (β 0 = (true, false) ∧ β 1 = (true, true)) then
                twoPointFourierMeshTwo (s*L) ((U β r).map D)
              else 0)
            ((finiteLocalValues c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad 1).2 := by
  intro s c P
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_gradTwo_hasSum_of_pinnedLimits_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ, hγ, H G rfl⟩

end TiltedIsing.Impl.Reference
