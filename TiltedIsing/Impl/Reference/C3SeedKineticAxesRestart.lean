-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticRestart
public import TiltedIsing.Impl.Reference.C3SeedKineticAxes
import Mathlib.Tactic

/-! # The two finite-volume kinetic slopes on the C.3 restart -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- The first and second centred differences of the actual restart
are given by the corresponding signed first-moment meshes. They
use the same cutoff limits in both chiralities. -/
theorem packet7C3Native_grad_hasSum_of_pinnedLimits_on_compact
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
          ∀ (ω : ℤˣ) (first : Bool),
          let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
          let D (x : X) := x (.inl 1) - x (.inl 0)
          ∀ (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
            (∀ β r, IsFiniteMeasure (U β r).variation) →
            (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
              (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
            ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
              let χ := decide (ω = 1)
              let grad := (finiteLocalValues c L
                (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad ω
              HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
                ∑ β : Fin 2 → Bool × Bool,
                  if (β 0 = (χ, true) ∧ β 1 = (χ, false)) ∨
                      (β 0 = (χ, false) ∧ β 1 = (χ, true)) then
                    twoPointFourierMeshTwo (s*L)
                      (if first then ((U β r).map D).map Prod.swap else (U β r).map D)
                  else 0)
                (if first then grad.1 else grad.2) := by
  classical
  obtain ⟨γ,hγ,H⟩ := packet7C3Native_twoPoint_hasSum_of_pinnedLimits_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hWidth s c P L hL hs _ hSide k hk top hTop hMode ω first X D U hU hLim g hg χ grad
  let T := s*L
  let R := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let e (n : ℤ × ℤ) := if first then n.swap else n
  let a r := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)
  let F n β r := packet7C3ChiralUVQuadraticTest χ (adaptedMode T (e n)) β (U β r)
  let K n r := (a r * (s : ℂ)) * ∑ β, F n β r
  let E : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
  have hMem (n : ℤ × ℤ) (hn : n ∈ E) : e n ∈ E := by
    cases first with
    | false => exact hn
    | true =>
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      rcases hn with rfl | rfl | rfl | rfl <;> simp [e]
  have hKernel (n : ℤ × ℤ) (hn : n ∈ E) :
      HasSum (K n) (twoPointKernel c L R (e n) ω) := by
    refine (H G hWidth L hL hs hSide k hk top hTop (e n) (hMode _ (hMem n hn))
      ω U hU hLim g hg).congr_fun ?_
    intro r
    simp only [K, a, F, ← mul_assoc]
    rw [mul_right_comm ((g / (P.discriminant : ℂ))^(r+1))]
  have h₀ := hKernel (0,0) (by simp [E])
  have h₁ := hKernel (0,-1) (by simp [E])
  have h₂ := hKernel (-1,0) (by simp [E])
  have h₃ := hKernel (-1,-1) (by simp [E])
  let scale := (L : ℂ) / (4 * Real.pi)
  have hSum := (((h₀.sub h₁).add h₂).sub h₃).mul_left scale
  have hGrad :
      scale * (twoPointKernel c L R (e (0,0)) ω - twoPointKernel c L R (e (0,-1)) ω +
        twoPointKernel c L R (e (-1,0)) ω - twoPointKernel c L R (e (-1,-1)) ω) =
      if first then grad.1 else grad.2 := by
    cases first <;> rfl
  rw [hGrad] at hSum
  refine hSum.congr_fun ?_
  intro r
  have hScale : scale * (a r * (s : ℂ)) = a r * ((T : ℂ) / (4 * Real.pi)) := by
    simp only [scale, T, Complex.ofReal_mul]
    ring
  simp only [K, ← mul_sub, ← mul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_assoc, hScale]
  simp only [mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  have : IsFiniteMeasure (U β r).variation := hU β r
  have hMesh := packet7C3ChiralUVQuadraticTest_fourMode T χ β (U β r) first
  dsimp only at hMesh
  rw [← mul_assoc, hMesh]

end TiltedIsing.Impl.Reference
