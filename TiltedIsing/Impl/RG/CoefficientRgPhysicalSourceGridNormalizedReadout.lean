-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridCoordinate
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridPeriodization
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridSymbolBound
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase
import Mathlib.Tactic

/-! # Normalized chart tests at each fixed field degree -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The ordered symbol of the physical periodized chart agrees with the
anchored planar symbol, for arbitrary degree and any shifted-grid word. -/
theorem JetKernel.periodizedChart_gridSymbol_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    {n : ℕ} (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ) :
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
    let T := K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK
    finiteVolumeJetChartSymbolCLM Γ κ ρ s n (Prod.fst ∘ f) q T =
      K.symbol (n + 1) (Prod.fst ∘ f) q := by
  intro phase hphase q T
  rw [finiteVolumeJetChartSymbolCLM_apply]
  rw [(K.periodizedChart_norm_le Γ (fun _ a i => phase (a i.succ).1)
    (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK).1]
  exact K.periodizedRelativeRow_symbol_eq Γ phase n (Prod.fst ∘ f) q
    (fun i => finiteVolumeBBFGridCharge_restrict_eq Γ τ hτ (f i).1 (f i).2)
    hκ hρ hs hK

/-- Divide out the physical Fourier factors before taking a
large-volume limit of a tested coefficient. The weighted chart norm
then controls the defect independently of the quotient size. -/
theorem finiteVolumeBBFGridChartPolynomial_normalizedCoord_sub_le_of_periodized
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (U : FiniteVolumeJetChart Γ) (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)
    (hf : Function.Injective f) (hn : n < 2 * d)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p
      (Prod.fst ∘ f) (fun i => finiteVolumeBBFGridMomentum Γ τ
        (infraredLabelFlavor (f i).1, (f i).2)) i)) :
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let T := K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK
    let e := finiteVolumeBBFGridBasisEquiv Γ grid
    let read := (monomialBasis d).coord (Finset.univ.image (e ∘ f))
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let α := Prod.fst ∘ f
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
    let coeff (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
    let N := (Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) *
      read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
    ∀ {B : ℝ}, 0 ≤ B →
      (∀ (π : Equiv.Perm (Fin (n + 2))) m, ‖jetWordMultiplier (α ∘ π) m (q ∘ π)‖ ≤
        B * s ^ jetWordOrder (fun i => (α (π i), m i))) →
    ‖read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) / N -
        K.symbol (n + 1) α q‖ ≤
      (B / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)) * ‖U - T‖ := by
  classical
  intro phase hphase T e read b α q coeff N B hB hjet
  have hvol : (Fintype.card Q[Γ] : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Q[Γ])).ne'
  have hc (m) : coeff m ≠ 0 := by unfold coeff; split_ifs <;> simp [hvol]
  have hw : read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f)) ≠ 0 := by
    intro hz
    have hsq := monomialCoord_word_sq (e ∘ f) (e.injective.comp hf)
    have he : (fun i => (Pi.single ((e ∘ f) i) 1 : GeneratorSpace d)) = b ∘ e ∘ f := by
      funext i
      simp only [b, Pi.basisFun_apply, Function.comp_apply]
    rw [he] at hsq
    change read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f)) ^ 2 = 1 at hsq
    rw [hz, zero_pow (by omega)] at hsq
    exact zero_ne_one hsq
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero hvol (Finset.prod_ne_zero_iff.mpr
    (fun i _ => hc (f i)))) hw
  let readWord (π : Equiv.Perm (Fin (n + 2))) :=
    finiteVolumeJetChartSymbolCLM Γ κ ρ s n (α ∘ π) (q ∘ π)
  have hU : read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) =
      N * ((∑ π, (π.sign : ℂ) * readWord π U) / ((n + 2).factorial : ℂ)) :=
    finiteVolumeBBFGridChartPolynomial_coord_eq_permAverage Γ p τ grid κ ρ s U f hf hn hrec
  have hrec' := hrec
  rw [jetPhysicalMomentum_sum] at hrec'
  have hr (π : Equiv.Perm (Fin (n + 2))) :
      (π.sign : ℂ) * readWord π T = K.symbol (n + 1) α q := by
    have hper : readWord π T = K.symbol (n + 1) (α ∘ π) (q ∘ π) :=
      K.periodizedChart_gridSymbol_eq Γ τ hτ κ ρ s hκ hρ hs hK (f ∘ π) hphase
    rw [hper, K.symbol_permute _ α q hrec' π]
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  have hfac : ((n + 2).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 2)
  have havg : (∑ π, (π.sign : ℂ) * readWord π T) / ((n + 2).factorial : ℂ) =
      K.symbol (n + 1) α q := by
    simp_rw [hr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hfac
  rw [hU, mul_div_cancel_left₀ _ hN, ← havg, ← sub_div, ← Finset.sum_sub_distrib]
  let c : ℝ := B / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)
  have hbound (π : Equiv.Perm (Fin (n + 2))) :
      ‖(π.sign : ℂ) * readWord π U - (π.sign : ℂ) * readWord π T‖ ≤ c * ‖U - T‖ := by
    have hsign : ‖(π.sign : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    rw [← mul_sub, norm_mul, hsign, one_mul, ← map_sub]
    exact finiteVolumeJetChartSymbolCLM_norm_apply_le_of_multiplier Γ κ ρ s hκ hρ hs
      n (α ∘ π) (q ∘ π) hB (hjet π) (U - T)
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _π : Equiv.Perm (Fin (n + 2)), c * ‖U - T‖ := Finset.sum_le_sum fun π _ => hbound π
    _ = _ := by simp [Fintype.card_perm, c, mul_comm]

end TiltedIsing.Impl.RG
