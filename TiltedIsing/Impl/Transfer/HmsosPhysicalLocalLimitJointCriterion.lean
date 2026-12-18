-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditioning
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Countable-window joint limits along admissible windings -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def interleaveWindings {α : Type*} (f g : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then f (k / 2) else g (k / 2)

private theorem tendsto_half_atTop : Tendsto (fun k : ℕ => k / 2) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (2 * m)] with k hk
  omega

private theorem tendsto_interleaveWindings {α : Type*} {l : Filter α} {f g : ℕ → α}
    (hf : Tendsto f atTop l) (hg : Tendsto g atTop l) :
    Tendsto (interleaveWindings f g) atTop l := by
  apply Filter.tendsto_def.2
  intro s hs
  filter_upwards [(hf.comp tendsto_half_atTop).eventually hs,
    (hg.comp tendsto_half_atTop).eventually hs] with k hkf hkg
  change s (if k % 2 = 0 then f (k / 2) else g (k / 2))
  split_ifs <;> assumption

/-- For each admissible sequence the countable-window criterion yields a
joint probability limit in the topology of the complete marked carrier.
The coupling in the criterion orders the list and reference coordinates
oppositely to the physical orbit law. -/
theorem hmsosCommonDiagonal_limit_of_jointLimitHypotheses
    (P : ℕ → ProbabilityMeasure HmsosCommonDiagonalData)
    (D : JointLimitHypotheses (HexVertex × HexVertex) (Finset HexVertex) Bool HmsosCommonMarkedList)
    (hP : D.P = fun k => (P k : Measure HmsosCommonDiagonalData).map Prod.swap) :
    ∃ Q : ProbabilityMeasure HmsosCommonDiagonalData, Tendsto P atTop (𝓝 Q) := by
  obtain ⟨R, ⟨hR, hlocal⟩, _⟩ := (jointLimit_windowwise.{0, 0} D).2.1
  let := hR
  let Q : ProbabilityMeasure HmsosCommonDiagonalData :=
    ⟨R.map Prod.swap, (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hR⟩
  refine ⟨Q, hmsosCommonDiagonal_tendsto_of_jointLimitLocally ?_⟩
  rw [← hP]
  have hQR : (Q : Measure HmsosCommonDiagonalData).map Prod.swap = R := by
    change (R.map Prod.swap).map Prod.swap = R
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  rw [hQR]
  exact hlocal

private theorem windingLimit_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {θ₁ θ₂ : ℝ} (law : ℕ+ × ℕ+ × ℕ+ → Y)
    (hex : ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∃ Q : Y, Tendsto (fun k => law (n k, Θ₁ k, Θ₂ k)) atTop (𝓝 Q))
    {n a b n' a' b' : ℕ → ℕ+}
    (h : HmsosWindingsConverge n a b θ₁ θ₂) (h' : HmsosWindingsConverge n' a' b' θ₁ θ₂)
    {Q Q' : Y}
    (hQ : Tendsto (fun k => law (n k, a k, b k)) atTop (𝓝 Q))
    (hQ' : Tendsto (fun k => law (n' k, a' k, b' k)) atTop (𝓝 Q')) : Q = Q' := by
  let N := interleaveWindings n n'
  let A := interleaveWindings a a'
  let B := interleaveWindings b b'
  have hw : HmsosWindingsConverge N A B θ₁ θ₂ := by
    refine ⟨?_, ?_, ?_⟩
    · convert tendsto_interleaveWindings h.1 h'.1 using 1
      funext k
      unfold N interleaveWindings
      split_ifs <;> rfl
    · convert tendsto_interleaveWindings h.2.1 h'.2.1 using 1
      funext k
      unfold A N interleaveWindings
      split_ifs <;> rfl
    · convert tendsto_interleaveWindings h.2.2 h'.2.2 using 1
      funext k
      unfold B N interleaveWindings
      split_ifs <;> rfl
  obtain ⟨R, hR⟩ := hex N A B hw
  have heven : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    omega
  have hodd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    omega
  have hQR : Tendsto (fun k => law (n k, a k, b k)) atTop (𝓝 R) := by
    apply (hR.comp heven).congr
    intro k
    have hmod : 2 * k % 2 = 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    change law (N (2*k), A (2*k), B (2*k)) = _
    simp only [N, A, B, interleaveWindings, hmod, if_pos, hdiv]
  have hQ'R : Tendsto (fun k => law (n' k, a' k, b' k)) atTop (𝓝 R) := by
    apply (hR.comp hodd).congr
    intro k
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    change law (N (2*k+1), A (2*k+1), B (2*k+1)) = _
    simp only [N, A, B, interleaveWindings, hmod, if_false, hdiv]
  exact (tendsto_nhds_unique hQ hQR).trans (tendsto_nhds_unique hQ'R hQ')

/-- Existence of a countable-window kernel approximation on every
admissible sequence gives a single winding-independent limit and
convergence after conditioning on the horizontal face (§6.3.1 [`sec:hmsos-reconstruction`]).
Interleaving sequences proves independence even when the approximations
were constructed separately along each sequence. -/
theorem hmsosCommonDiagonalConverges_of_jointLimitHypotheses
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (hkernel : ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∃ D : JointLimitHypotheses (HexVertex × HexVertex) (Finset HexVertex) Bool HmsosCommonMarkedList,
        D.P = fun k =>
          (physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)) : Measure _).map Prod.swap) :
    ∃! Q : ProbabilityMeasure HmsosCommonDiagonalData,
      HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q := by
  have hex (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
      ∃ Q : ProbabilityMeasure HmsosCommonDiagonalData,
        Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe (n k) (a k) (b k)))
          atTop (𝓝 Q) := by
    obtain ⟨D, hD⟩ := hkernel n a b hw
    exact hmsosCommonDiagonal_limit_of_jointLimitHypotheses _ D hD
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨Q, hQ⟩ := hex n a b hw
  refine ⟨Q, hmsosCommonDiagonalConverges_of_unconditioned hβ hθ₁ hθ₂ observe Q ?_, ?_⟩
  · intro n' a' b' hw'
    obtain ⟨Q', hQ'⟩ := hex n' a' b' hw'
    let law (w : ℕ+ × ℕ+ × ℕ+) := physicalPalmDiagonalLaw β hβ (observe w.1 w.2.1 w.2.2)
    have he := windingLimit_eq law hex hw' hw hQ' hQ
    exact he ▸ hQ'
  · intro R hR
    exact tendsto_nhds_unique (hR.2 hβ n a b hw).1 hQ

/-- Every window of a faithful local limit is in the planar branch.
A fixed wrapping code carries one fixed volume label. Its cylinder
cannot be realized in arbitrarily large admissible volumes (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCommonDiagonalConverges_planar_ae
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (hQ : HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ A, ∃ L, ω.2 A = .inl L := by
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  filter_upwards [hmsosJointLimit_cylinderSupport_ae β θ₁ θ₂ hβ n a b hw observe Q hQ] with ω hω
  intro A
  cases hA : ω.2 A with
  | inl L => exact ⟨L, rfl⟩
  | inr L =>
    exfalso
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hw.1.eventually_gt_atTop ((hmsosPeriodicCommonListDecode L).1 : ℕ))
    obtain ⟨k, hk, q, he⟩ := hω ∅ {A} N
    have hread := congrFun (congrArg Prod.snd he)
      (⟨A, Finset.mem_singleton_self A⟩ : {x // x ∈ ({A} : Finset (Finset HexVertex))})
    change observe (n k) (a k) (b k) q A = ω.2 A at hread
    have hf := ho (n k) (a k) (b k) q A
    rw [hread, hA] at hf
    have hlabel := congrArg (fun d : Σ n : ℕ+, Σ a : ℕ+, Σ b : ℕ+,
      TiltedIsing.Impl.Hmsos.HmsosLocalDefectList n a b => (d.1 : ℕ)) hf.2
    exact (ne_of_lt (hN k hk)) hlabel

end
end TiltedIsing.Impl.Transfer
end
