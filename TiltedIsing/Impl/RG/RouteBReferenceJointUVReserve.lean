-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferencePreparedActivity
import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderReserve
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve

/-! # Joint UV reserve on the pinned all-order Route B coefficients -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- UV-first uniqueness assigns the joint compact field and source
reserve to the very coefficients used by the plane and lattice
seeds. The spatial exponent and coupling radius work for every order. -/
theorem routeBReferenceOrders_jointMass_of_pinnedViaUV
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 0 < a → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (V : RouteBReferenceOrders), V.PinnedViaUV D →
        (∑' f : ℕ, ∑' n : ℕ, ENNReal.ofReal (a^f * b^n) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) *
            (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
              (fun χ α => V f n hf χ α r) else 0)) ≤ ENNReal.ofReal C := by
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ,hκ,H⟩ := nativeUVC3_planeEndpoint_withSpatialReserve_on_compact K hK hpos top
  refine ⟨κ,hκ,?_⟩
  intro a ha
  obtain ⟨b,hb,γ,hγ,C,hC,F,hF,hMass⟩ := H a ha
  refine ⟨b,hb,γ,hγ,C,hC,?_⟩
  intro D hw V hV
  let w : K := ⟨_,hw⟩
  have hEq f n (hf : 2 ≤ f) (χ : Fin n → Bool) (α : Fin f → Bool × Bool) r :
      V f n hf χ α r = F f n hf χ α w r := by
    obtain ⟨U,A,δ,hA,hδ,hCut,hVol,_⟩ := hF f n hf χ α
    ext E _
    have h := routeB_nativeUVOrder_viaUV_of_compactLimits D χ α (.inl ⟨0, by omega⟩)
      (U w) (F f n hf χ α w) A δ hA hδ (hCut w)
      (fun n ε hε => (hVol n ε hε).mono fun _ hL => hL w) top r E
    exact tendsto_nhds_unique ((hV f n hf χ α r).2 E).2 h.2
  simpa only [hEq] using (hMass w).1

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- One compact UV reserve controls the prepared seed at every positive
source length, with the source-length bound chosen after the coupling
radius. -/
theorem packet9RouteBReferencePreparedSeed_positiveDegreeSum_le_of_pinnedUV
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ κ > 0, ∀ A : ℝ, 0 < A → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (M : ℕ),
        V.PinnedViaUV D →
        ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
        ‖nativeStepRatio D g 0‖ ≤ 1/2 →
        ∀ (L : ℝ), 0 ≤ L →
          (∀ t ω, ‖packet9ChiralityTransport D c t ω /
            ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if ω then 1 else -1))‖ ≤ L) →
        ∀ n, 0 < n →
          (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ A 1 0
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)) ⟨f,n,z⟩) ≤
            ENNReal.ofReal ((3 * L / b)^n * C) := by
  obtain ⟨κ,hκ,hUV⟩ := routeBReferenceOrders_jointMass_of_pinnedViaUV K hK hpos
  refine ⟨κ,hκ,?_⟩
  intro A hA
  obtain ⟨b,hb,γ,hγ,C,hC,hMass⟩ := hUV (2*A) (by positivity)
  refine ⟨b,hb,γ,hγ,C,hC,?_⟩
  intro D hw g c V hfin M hPin hg hz L hL hCharge n hn
  let u := ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖
  let E (f n r : ℕ) := if hf : 2 ≤ f then nativeUVFamilyMass
    (referencePlanar_steinerWeight κ) (fun χ α => V f n hf χ α r) else 0
  let S := ∑' f, ENNReal.ofReal ((2*A)^f) * ∑' r, ENNReal.ofReal (u^r) * E f n r
  have hSlice : S ≤ ENNReal.ofReal C / ENNReal.ofReal (b^n) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hb n)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    unfold S
    rw [← ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans (hMass D hw V hPin)
    rw [mul_right_comm, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun k => ENNReal.ofReal ((2*A)^f * b^k) *
      ∑' r, ENNReal.ofReal (γ^r) * E f k r) n)
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hg _)) le_rfl)
  refine (ENNReal.tsum_le_tsum fun f =>
    packet9RouteBReferencePreparedSeed_positiveSlice_le_of_ratio
      D g c V hfin κ A M f n hn hz hL hA.le hCharge).trans ?_
  simp only [ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ 2*A) _)]
  simp_rw [mul_comm (ENNReal.ofReal ((2*A)^_)) (ENNReal.ofReal ((3*L)^n)), mul_assoc]
  rw [ENNReal.tsum_mul_left]
  change ENNReal.ofReal ((3*L)^n) * S ≤ _
  refine (mul_le_mul' le_rfl hSlice).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hb n), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
