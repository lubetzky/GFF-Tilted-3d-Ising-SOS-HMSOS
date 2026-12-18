-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Unit Gram coordinates of a fully integrated shell word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The physical vacuum integrand and its Gram-normalized integrand have
the same signed connected cumulant after the engineering factors are
restored. Every derivative power appears once, since no leg is retained.
The word-length factorials are the same in both expressions
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumWord_eq_rescaled
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (hn : n = 0)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2)) (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (word : Fin (q + q + n) → JetLeg × Q[Γ])
    (hblack : ∀ i : Fin q, (word (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (word (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1) :
    let α (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (word ((a.words i).get (Fin.cast (hlen i).symm j))).1
    let x (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (word ((a.words i).get (Fin.cast (hlen i).symm j))).2
    let b := fun i j => decide ((α i j).1.val % 2 = 0)
    let K := ∏ i, ((degree i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (degree i) (b i) (α i) (x i)
    let K₁ := ∏ i, ((degree i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (b i) (α i) (x i)
    let C := jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
      (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m))
        (fun i => word (Fin.castAdd n i))
    let C₁ := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => word (Fin.castAdd n i))
    K * renormalizedVertexCumulant a C =
      ((cGram : ℂ) / (ρ : ℂ)^2)^q * (K₁ * renormalizedVertexCumulant a C₁) := by
  subst n
  intro α x b K K₁ C C₁
  let t (l : JetLeg × Q[Γ]) := (s : ℂ)^l.1.2.order
  let black (i : Fin q) := word (Fin.castAdd 0 (Fin.castAdd q i))
  let white (i : Fin q) := word (Fin.castAdd 0 (Fin.natAdd q i))
  let c : ℂ := ((cGram * s : ℝ) : ℂ)
  let u₁ : Fin q → ℂ := fun i => c * t (black i)
  let v₁ : Fin q → ℂ := fun i => t (white i)
  have hC : C = fun i j => u₁ i * v₁ j * C₁ i j := by
    apply Matrix.ext
    intro i j
    change finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (black i))
        (finiteVolumeBBFSiteLeg Γ (white j)) = _
    rw [finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s (cGram * s) hs
      (mul_pos hc hs) _ _ (hblack i) (hwhite j)]
    push_cast
    rw [pow_add]
    simp only [u₁, v₁, t, c, C₁, jetKernelOneStepCovariance, black, white, Complex.ofReal_mul, mul_assoc]
  have hK : K₁ = ((ρ : ℂ)^2 * (s : ℂ))^q * ((∏ j, t (word j)) * K) := by
    let e : ℂ := ((ρ * Real.sqrt s : ℝ) : ℂ)
    have he (i : Fin (r + 1)) :
        ((degree i + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (b i) (α i) (x i) =
          e^(a.words i).length * (((∏ j : Fin (a.words i).length,
            t (word ((a.words i).get j)))) *
            (((degree i + 2).factorial : ℂ)⁻¹ *
              finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (degree i) (b i) (α i) (x i))) := by
      rw [finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs
        (u i) (degree i) (heven i), congrArg (e ^ ·) (hlen i), jetWordOrder,
        ← Finset.prod_pow_eq_pow_sum]
      have hprod : (∏ j : Fin (degree i + 2), (s : ℂ)^((α i j).2.order)) =
          ∏ j : Fin (a.words i).length, t (word ((a.words i).get j)) := by
        change (∏ j, t (word ((a.words i).get ((finCongr (hlen i).symm) j)))) = _
        exact (finCongr (hlen i).symm).prod_comp (fun j => t (word ((a.words i).get j)))
      rw [hprod]
      simp only [e, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have hlenSum : (∑ i, (a.words i).length) = q + q + 0 := by
      have h := Fintype.card_congr a.wordSlotsEquiv
      simpa only [Fintype.card_sigma, Fintype.card_fin] using h
    have he2 : e^2 = (ρ : ℂ)^2 * (s : ℂ) := by
      have hsq : (↑(Real.sqrt s) : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
      simp only [e, Complex.ofReal_mul, mul_pow, hsq]
    have hep : e^(q + q + 0) = ((ρ : ℂ)^2 * (s : ℂ))^q := by
      rw [show q + q + 0 = 2 * q by omega, pow_mul, he2]
    have hflat : (∏ i, ∏ j : Fin (a.words i).length, t (word ((a.words i).get j))) =
        ∏ j, t (word j) := by
      simpa only [Function.comp_apply] using jetKernelOneStep_prod_occurrences a (t ∘ word)
    rw [show K₁ = _ from Finset.prod_congr rfl (fun i _ => he i),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hlenSum,
      hflat, hep]
  have hUV : (∏ i, u₁ i) * ∏ j, v₁ j = c^q * ∏ j, t (word j) := by
    simp only [u₁, v₁, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_assoc, Fin.prod_univ_add, Fin.prod_univ_zero, mul_one, black, white]
  rw [hC, jetKernelOneStep_cumulant_row_column a (fun i => (hlen i).symm ▸ heven i),
    hUV, hK]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hfactor : ((cGram : ℂ) / (ρ : ℂ)^2)^q * (((ρ : ℂ)^2 * (s : ℂ))^q) = c^q := by
    rw [← mul_pow]
    congr 1
    dsimp only [c, Complex.ofReal_mul]
    push_cast
    field_simp
  rw [← hfactor]
  ring

end TiltedIsing.Impl.Transfer
