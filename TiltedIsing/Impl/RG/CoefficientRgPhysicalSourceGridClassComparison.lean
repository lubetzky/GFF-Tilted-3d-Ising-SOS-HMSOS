-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridNormalizedReadout
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.CriticalFlowQuotientProbeBound
import Mathlib.Tactic

/-! # Comparing ordinary bulk symbols through their finite active classes -/

public section

namespace TiltedIsing.Impl.RG

open Filter Grassmann
open scoped Topology

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Each shifted-grid coordinate lies in the principal Brillouin box.
At fixed degree this gives a common jet multiplier budget for every
torus and twist, and for every ordering of the same word. -/
theorem finiteVolumeBBFGridWordMultiplier_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {m : ℕ} (f : Fin m → Fin 4 × AddChar Q[Γ] ℂ)
    (u : Fin m → JetMultiIndex) {s : ℝ} (hs : 0 < s) :
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
    ‖jetWordMultiplier (Prod.fst ∘ f) u q‖ ≤
      (max 1 (Real.pi / s)) ^ (2 * m) * s ^ jetWordOrder (fun i => ((f i).1, u i)) := by
  intro q
  let R : ℝ := max 1 (Real.pi / s)
  have hR : 1 ≤ R := le_max_left _ _
  have hπ : Real.pi ≤ R * s := (div_le_iff₀ hs).mp (le_max_right _ _)
  have hq (i : Fin m) (j : Fin 2) : |jetMomentumCoordinate (q i) j| ≤ R * s := by
    have hb := infraredCharacterMomentum_mem
      (infraredShiftedCharacter Γ (τ (infraredLabelFlavor (f i).1)) (f i).2)
    fin_cases j
    · exact hb.1.trans hπ
    · exact hb.2.trans hπ
  let a : Fin m → JetLeg := fun i => ((f i).1, u i)
  have hlo := finiteVolumeJetProbe_test_norm_le a q hq 1 (by simp)
  have hlen : jetWordOrder a ≤ 2 * m := by
    unfold jetWordOrder
    calc
      _ ≤ ∑ _ : Fin m, (2 : ℕ) := Finset.sum_le_sum fun i _ => (u i).property
      _ = _ := by simp [mul_comm]
  have he : ‖jetWordMultiplier (Prod.fst ∘ f) u q‖ ≤ (R * s) ^ jetWordOrder a := by
    simpa only [a, Function.comp_def, one_mul] using hlo
  rw [mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hlen) (by positivity))

/-- A bulk symbol comparison at fixed degree through the same active
finite class. The two periods of the bulk representatives use the
same shifted grid. Only their respective chart errors enter the bound
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGrid_symbol_sub_le_of_activeClass_eq
    {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (U V : FiniteVolumeJetChart Γ) (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)
    (hf : Function.Injective f) (A : Finset (Fin d))
    (hfA : ∀ i, grid.symm (infraredLabelFlavor (f i).1, (f i).2) ∈ A) :
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let T := fun (M : JetKernel p) (hM : M.FiniteAt κ ρ s) =>
      M.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hM
    let α := Prod.fst ∘ f
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
    let P := finiteVolumeActiveModeProjection A
    let pol := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) →
    (Quotient.mk _ (pol U) : FiniteVolumeModeClass P) = Quotient.mk _ (pol V) →
    ‖K.symbol (n + 1) α q - L.symbol (n + 1) α q‖ ≤
      ((max 1 (Real.pi / s)) ^ (2 * (n + 2)) /
        (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)) *
        (‖U - T K hK‖ + ‖V - T L hL‖) := by
  classical
  intro phase hphase T α q P pol hrec hclass
  let B : ℝ := (max 1 (Real.pi / s)) ^ (2 * (n + 2))
  have hB : 0 ≤ B := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hjet (π : Equiv.Perm (Fin (n + 2))) m :
      ‖jetWordMultiplier (α ∘ π) m (q ∘ π)‖ ≤
        B * s ^ jetWordOrder (fun i => (α (π i), m i)) :=
    finiteVolumeBBFGridWordMultiplier_norm_le Γ τ (f ∘ π) m hs
  let e := finiteVolumeBBFGridBasisEquiv Γ grid
  let S := Finset.univ.image (e ∘ f)
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let read := (monomialBasis d).coord S
  have hS : ∀ i ∈ S, P (b i) = b i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hmode := hfA j
    change P (b (e (f j))) = b (e (f j))
    by_cases hc : (f j).1.val % 2 = 0
    · have hb : b (e (f j)) = blackVector (grid.symm (infraredLabelFlavor (f j).1, (f j).2)) := by
        simp [b, e, finiteVolumeBBFGridBasisEquiv, hc, Pi.basisFun_apply, blackVector]
      rw [hb]
      simp [P, hmode]
    · have hw : b (e (f j)) = whiteVector (grid.symm (infraredLabelFlavor (f j).1, (f j).2)) := by
        simp [b, e, finiteVolumeBBFGridBasisEquiv, hc, Pi.basisFun_apply, whiteVector]
      rw [hw]
      simp [P, hmode]
  have hread : read (pol U) = read (pol V) := by
    change (monomialBasis d).coord S (pol U) = _
    rw [← finiteVolumeActiveModeProjection_preserves_coord A S hS (pol U),
      ← finiteVolumeActiveModeProjection_preserves_coord A S hS (pol V), Quotient.exact hclass]
  have hdeg : n < 2 * d := by
    have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
    simp only [Fintype.card_fin] at hcard
    omega
  have h₁ := finiteVolumeBBFGridChartPolynomial_normalizedCoord_sub_le_of_periodized
    K Γ τ hτ grid κ ρ s hκ hρ hs hK U f hf hdeg hrec hphase hB hjet
  have h₂ := finiteVolumeBBFGridChartPolynomial_normalizedCoord_sub_le_of_periodized
    L Γ τ hτ grid κ ρ s hκ hρ hs hL V f hf hdeg hrec hphase hB hjet
  let coeff (m : Fin 4 × AddChar Q[Γ] ℂ) :=
    if m.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
  let N := (Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) *
    read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
  let c : ℝ := B / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)
  change ‖read (pol U) / N - K.symbol (n + 1) α q‖ ≤ c * ‖U - T K hK‖ at h₁
  change ‖read (pol V) / N - L.symbol (n + 1) α q‖ ≤ c * ‖V - T L hL‖ at h₂
  change _ ≤ c * (‖U - T K hK‖ + ‖V - T L hL‖)
  rw [hread, norm_sub_rev] at h₁
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (read (pol V) / N) _).trans (add_le_add h₁ h₂)

/-- Pointwise bulk equality follows once the two fixed-degree errors
from the common finite class tend to zero. This limit may be taken
along any cofinal test filter. -/
theorem JetKernel.symbol_eq_of_tendsto_norm_sub_bound
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ}
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (qv : ι → Fin (n + 2) → ℝ × ℝ) (hq : Tendsto qv l (𝓝 q))
    (error : ι → ℝ) (he : Tendsto error l (𝓝 0))
    (hb : ∀ᶠ i in l, ‖K.symbol (n + 1) α (qv i) - L.symbol (n + 1) α (qv i)‖ ≤ error i) :
    K.symbol (n + 1) α q = L.symbol (n + 1) α q := by
  have hKt := ((hK.symbol_continuous hκ hρ hs n α).tendsto q).comp hq
  have hLt := ((hL.symbol_continuous hκ hρ hs n α).tendsto q).comp hq
  have ht := (hKt.sub hLt).norm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto ht he hb))

end TiltedIsing.Impl.RG
