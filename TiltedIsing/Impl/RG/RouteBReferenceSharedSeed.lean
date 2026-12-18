-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc

/-! # The restored receiver seed from the common compact-width orders -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem routeB_viaUV_weightedFinsetSum
    (D : AdaptedInfraredCutoffData) {I : Type*} (S : Finset I)
    (u : I → (L : ℝ) → 0 < L → ℕ → ℂ) (a w : I → ℂ)
    (hu : ∀ i ∈ S, ViaUV D 0 (u i) (a i)) :
    ViaUV D 0 (fun L hL M => ∑ i ∈ S, w i * u i L hL M) (∑ i ∈ S, w i * a i) := by
  classical
  let u' (i : I) (L : ℝ) := if hL : 0 < L then u i L hL else fun _ => 0
  let U (L : ℝ) := if hL : 0 < L then (fun M => ∑ i ∈ S, w i * u i L hL M) else fun _ => 0
  have hEq (L : ℝ) (M : ℕ) : U L M = ∑ i ∈ S, w i * u' i L M := by
    by_cases hL : 0 < L <;> simp [U, u', hL]
  have hFixed (L : ℝ) (hL : 8 ≤ packet9TorusSize D L 0) :
      Tendsto (U L) atTop (𝓝 (∑ i ∈ S, w i * limUnder atTop (u' i L))) :=
    (tendsto_finsetSum S (fun i hi => ((hu i hi).1 L hL).const_mul (w i))).congr
      (fun M => (hEq L M).symm)
  refine ⟨fun L hL => by rw [(hFixed L hL).limUnder_eq]; exact hFixed L hL, ?_⟩
  have hLarge : ∀ᶠ L : ℝ in atTop, 8 ≤ packet9TorusSize D L 0 := by
    have hs := packet7C3PositionScale_pos D
    have hSize (L : ℝ) : packet9TorusSize D L 0 = (packet7InitialRadius D / 2) * L := by
      unfold packet9TorusSize packet7InitialRadius
      rw [packet9_infraredScale_zero]
      ring
    filter_upwards [eventually_ge_atTop (8 / (packet7InitialRadius D / 2))] with L hL
    rw [hSize, mul_comm]
    exact (div_le_iff₀ hs).mp hL
  exact (tendsto_finsetSum S (fun i hi => (hu i hi).2.const_mul (w i))).congr'
    (hLarge.mono fun L hL => (hFixed L hL).limUnder_eq.symm)

/-- If the selected compact-width UV orders have the native coefficient
limits at each retained source chirality, the receiver seed has their
exact ordered colour readout on every measurable test set. Both density
factors and the source factorial are retained. -/
theorem routeB_restoredSeed_hasSum_of_matchingUVOrders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : RouteBReferenceOrders) (v : SelectedPlaneWords) (hv : RestoredSeed D g c v)
    {f m : ℕ} (hf : Even f) (hf₀ : 0 < f) (hm : m ≤ 2)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hj : ∀ l, (β l).2 = JetMultiIndex.zero) (E : Set (Pos f m)) (hE : MeasurableSet E) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let o : Slots f m := .inl ⟨0,hf₀⟩
    let hf₂ : 2 ≤ f := by obtain ⟨u,hu⟩ := hf; omega
    let weight (χ : Fin m → Bool) := ∏ l, c (col l) (χ l) /
      ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (if χ l then 1 else -1))
    (∀ top χ r, ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D) top
        0 M r χ (fun l => (β l).1) o E) (V f m hf₂ χ (fun l => (β l).1) r E)) →
    HasSum (fun r => (m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r *
      ∑ χ, weight χ * V f m hf₂ χ (fun l => (β l).1) r E) (v f m β col E) := by
  classical
  intro s P o hf₂ weight hV
  obtain ⟨_, top, _, hSeed⟩ := hv
  obtain ⟨A, _, hA⟩ := hSeed f m hf hf₀ hm β col
  obtain ⟨hLimit, hSum⟩ := hA E hE
  apply hSum.congr_fun
  intro r
  let fac := (m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r
  let term (χ : Fin m → Bool) (L : ℝ) (hL : 0 < L) (M : ℕ) :=
    let hT := mul_pos (packet7C3PositionScale_pos D) hL
    letI : Fact (0 < s * L) := ⟨hT⟩
    nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D) top
      0 M r χ (fun l => (β l).1) o E
  have hc := routeB_viaUV_weightedFinsetSum D Finset.univ term
    (fun χ => V f m hf₂ χ (fun l => (β l).1) r E) (fun χ => fac * weight χ)
    (fun χ _ => hV top χ r)
  have hFn : (fun L hL M => ∑ χ, (fac * weight χ) * term χ L hL M) =
      seedOrder D g c top β col o r E := by
    funext L hL M
    rw [seedOrder, ite_eq_left hj]
    simp only [← Finset.mul_sum, mul_assoc, term, fac, weight, s, P]
  rw [hFn] at hc
  rw [show (∑ χ, (fac * weight χ) * V f m hf₂ χ (fun l => (β l).1) r E) =
      fac * ∑ χ, weight χ * V f m hf₂ χ (fun l => (β l).1) r E by
    simp only [Finset.mul_sum, mul_assoc]] at hc
  exact tendsto_nhds_unique hc.2 (hLimit r).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
