-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelAssembly

/-! # `#planar-kernel-identification`

§6.3.1 [`sec:hmsos-reconstruction`] (`prop:hmsos-conditional-locality`, the planar lift and kernel identity),
read (standing compact slope regime) and (graph embedding of the lifted ball).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- `prop:hmsos-conditional-locality#planar-kernel-identification`
(§6.3.1 [`sec:hmsos-reconstruction`]), in the standing slope regime and reading. -/
theorem hmsosPlanarKernelIdentification : HmsosPlanarKernelIdentificationStatement := by
  classical
  refine ⟨max hmsosConditionalLocalityBetaThreshold 1, le_max_left _ _,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro K hK r
  obtain ⟨c0, hc0, hshort⟩ := hmsosPlanar_transverseSystoleLowerBound K hK
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((6 * r + 6 : ℕ) : ℝ) / c0)
  refine ⟨max N (2 * r + 3), ?_⟩
  intro n Θ₁ Θ₂ hn hs β hβ ψ o A hA
  have hβ' : hmsosConditionalLocalityBetaThreshold ≤ β := (le_max_left _ _).trans hβ
  have hnN : N ≤ (n : ℕ) := (le_max_left _ _).trans hn
  have hnr : 2 * r + 3 ≤ (n : ℕ) := (le_max_right _ _).trans hn
  obtain ⟨c, hloc⟩ := hmsosPlanar_dotLocalization (periodicSortingPlanarReference ψ) o r
  have hdiam : 2 * ((6 * r + 6 : ℕ) : ℝ) < c0 * (n : ℕ) := by
    have h₁ : 2 * ((6 * r + 6 : ℕ) : ℝ) < c0 * (N : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hc0).mp hN
    have h₂ : c0 * (N : ℝ) ≤ c0 * (n : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnN) hc0.le
    exact h₁.trans_le h₂
  have hinj0 := hmsosPlanar_transverseCoordinateBall_injOn c0 hshort n Θ₁ Θ₂ hs
    (6 * r + 6) c hdiam
  have hdata : HmsosPlanarKernelChartData ψ o r c := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have := hloc x hx
      push_cast
      exact this
    · refine hinj0.mono ?_
      intro x hx
      change |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r + 6 : ℕ) : ℤ)
      change |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r : ℕ) : ℤ) + 6 at hx
      push_cast at hx ⊢
      exact hx
    · apply hmsosPlanarTriangleProjection_injOn_ball'
      have : 2 * ((r + 1 : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by
        have : 2 * (r + 1) < (n : ℕ) := by omega
        exact_mod_cast this
      exact this
  have hA' : ∀ v ∈ A, v ∈ honeycomb.ball o (r : ℕ∞) := fun v hv =>
    honeycomb.ball_mono (by exact_mod_cast Nat.div_le_self r 2) (hA v hv)
  have hS := hmsos_chart_embedded c (6 * r) hdata.inj
  refine ⟨hmsosL1Ball c (6 * r), hmsos_chart_nbhd2_injOn c (6 * r) hdata.inj, ?_, ?_⟩
  · intro σ D hD
    dsimp only
    exact hmsosKernelChart_component_lift hdata σ D hD _ (fun x => Finset.mem_filter)
  · exact hmsosKernelChart_kernel_eq hdata β hβ' A hA'

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — `hmsosPlanarKernelIdentification`

Source: §6.3.1 [`sec:hmsos-reconstruction`] (`prop:hmsos-conditional-locality`, the
paragraph on the approximating kernel): "At fixed `r` this patch lifts
to the plane for large `n`, giving the same kernel there by
`lem:periodic-locality`", read 
(standing compact slope regime, §3.1.3 [`sec:periodic-hmsos`]) and (the lifted ball is a graph embedding).

Lean statement, verbatim:

```lean
theorem hmsosPlanarKernelIdentification: HmsosPlanarKernelIdentificationStatement
```

where `HmsosPlanarKernelIdentificationStatement`
(`HmsosPhysicalLocalLimitPlanarKernelStatement.lean`, §2.2 [`sec:enumeration`]) reads

```lean
∃ β₀ : ℝ, ∃ hβ₀ : hmsosConditionalLocalityBetaThreshold ≤ β₀, 0 < β₀ ∧
 ∀ (K: Set (ℝ × ℝ)), CompactPositiveSlopes K → ∀ r: ℕ,
 ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ n → (Θ₁/n, Θ₂/n) ∈ K →
 ∀ (β : ℝ) (hβ : β₀ ≤ β) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
 (o: HexVertex) (A: Finset HexVertex),
 (∀ v ∈ A, v ∈ honeycomb.ball o (r / 2)) →
 ∃ S: Finset Square,
 InjOn mk (nbhd2 S) ∧
 (∀ σ ∈ truncated states, ∀ D ∈ components of σ, the lift
 S.filter (mk · ∈ D) is nonempty, `*`-connected, with image D) ∧
 IsProbabilityMeasure (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r) ∧
 hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
 hmsosPulledBackPeriodicRadiusKernel β ψ A o r S _
```

* Quantifier order and constant dependence. `β₀ = max hmsosConditionalLocalityBetaThreshold 1`
 is an absolute constant (the large-`β` regime of the complete-fiber summability theorem). The
 compact slope set `K` is fixed first, then the radius `r`; the threshold
 `n₀ = max N (2r + 3)` depends only on `(K, r)`, through the transverse systole constant `c₀(K)`
 of `hmsosPlanar_transverseSystoleLowerBound` and `N > 2 (6r + 6) / c₀(K)`. The chart `S` is the
 `ℓ¹` coordinate ball `hmsosL1Ball c (6 r)` around a column `c` that depends on
 `(ψ, o, r)` (the dot localization `hmsosPlanar_dotLocalization`).
* Premises. None is added to the source statement; the chart data
 (`HmsosPlanarKernelChartData`) are discharged inside the proof: planar dot localization
 (`hmsosPlanar_dotLocalization`, antitone column heights), injectivity of the transverse
 projection on the coordinate ball of radius `6r + 6` (`hmsosPlanar_transverseCoordinateBall_injOn`
 from the compact-slope systole), and injectivity of the planar triangle projection on the graph
 ball of radius `r + 1` (`hmsosPlanarTriangleProjection_injOn_ball'`, `n > 2 (r + 1)`).
* Proof route. Every periodic marked defect with footprint in the quotient ball lies over the
 chart (`hmsosPlanar_support_lift_mem`, via `hmsosPlanarDot_lift`), and the quotient and planar
 cutoffs agree mark by mark (`hmsosKernelChart_cut`, path lifting along the connected tile set);
 the carrier bijection `hmsosKernelChart_stateEquiv` carries the fiber Boltzmann weight to the
 planar physical-bond weight (`hmsosKernelChart_weight`, from `hmsosPlanarChartMarkedFamilyWeight_eq`)
 and the embedded window list to the planar window observation (`hmsosKernelChart_observation`);
 `hmsosKernelChart_kernel_eq` identifies the two normalized laws.
-/
