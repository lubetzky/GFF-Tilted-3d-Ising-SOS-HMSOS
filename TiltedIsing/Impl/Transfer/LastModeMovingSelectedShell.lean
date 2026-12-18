-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingBareSelected
public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedAbsorption
import TiltedIsing.Impl.Transfer.LastModeShellAbsorption

/-! # An absorbed causal shell with the two retained modes left external -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The successor step of the discarded Gaussian integration, with its
quadratic correction evaluated also on the surviving fields. The shell covariance is supported on the discarded modes,
and the selected quadratic exponential uses only the retained map
(§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedMoment_eq_nextShellAt_of_nonzero
    (D : AdaptedInfraredCutoffData) (H : FiniteTorusPrescribedHistory)
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hHZ : ∀ j, H.Z j = Z j)
    (j k : ℕ) {n d : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (S : Finset (Fin n)) (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hψ : ∀ i ∈ S, ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0)
    (X : Algebra n) :
    let z := Z (j + 1) / Z j - 1
    let cut l i := (adaptedInfraredCutoff D (k + l) (q i) : ℂ)
    let χ l i := if i ∈ S then cut l i else 0
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let μ l i := (Z l : ℂ) * L i + R i
    let ν i := (Z j : ℂ) * (1 + (z : ℂ) * χ 0 i) * L i + R i
    let g i := criticalAbsorbedShell D k (Z j) z false (ω i) (q i)
    (∀ i, χ 0 i ≠ 0 → μ j i ≠ 0) →
    (∀ i, χ 0 i ≠ 0 → ν i ≠ 0) →
    (∀ i, i ∉ S → g i = 0) →
    let C l := Matrix.diagonal fun i => (Z (j + l) : ℂ) * (χ l i / μ (j + l) i)
    let t := H.fieldScale j
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    let A := bilinearForm n (Matrix.diagonal fun i =>
      if cut 0 i = 0 then 0 else -(z : ℂ) * L i)
    let a := ∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i / (L i + R i / (Z j : ℂ)))
    finiteVolumeShellMoment (C 0) LinearMap.id (t • ψ) X *
        IsNilpotent.exp (ExteriorAlgebra.map (t • ψ) A) =
      Complex.exp a • finiteVolumeShellMoment (C 1) LinearMap.id ψ
        (finiteVolumeShellMoment (t ^ 2 • Matrix.diagonal g) LinearMap.id f
          (X * IsNilpotent.exp A)) := by
  classical
  intro z cut χ L R μ ν g hμ hν hg C t f A logRatio
  let a := (Z j : ℂ)
  let b := (Z (j + 1) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ j).ne'
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ (j + 1)).ne'
  have hz : 1 + z = Z (j + 1) / Z j := by dsimp [z]; ring
  have hz' : 1 + z ≠ 0 := hz ▸ div_ne_zero (hZ (j + 1)).ne' (hZ j).ne'
  have hab : ((Z j * (1 + z) : ℝ) : ℂ) = b := by
    rw [hz]
    dsimp only [b]
    exact_mod_cast (show Z j * (Z (j + 1) / Z j) = Z (j + 1) by
      field_simp [(hZ j).ne'])
  have ht : t ^ 2 * b = a := by
    simpa only [t, a, b, ← hHZ] using H.fieldScale_sq j
  let jet i := if cut 0 i = 0 then 0 else -(z : ℂ) * L i
  let U i := μ j i / a
  let V i := ν i / a
  have hV (i : Fin n) : V i = U i + (z : ℂ) * χ 0 i * L i := by
    dsimp [U, V, μ, ν]
    field_simp
    ring
  have hj (i : Fin n) : U i - V i = χ 0 i * jet i := by
    rw [hV, sub_add_eq_sub_sub, sub_self, zero_sub]
    by_cases hi : χ 0 i = 0
    · simp [hi]
    · have hcut : cut 0 i ≠ 0 := by
        intro he
        exact hi (by simp [χ, he])
      rw [show jet i = -(z : ℂ) * L i from ite_eq_right hcut]
      ring
  have hAbs := lastMode_selectedMoment_absorption_of_nonzero S (χ 0) U V jet
    (fun i hi => by simp [χ, hi])
    (fun i hi => div_ne_zero (hμ i hi) ha) (fun i hi => div_ne_zero (hν i hi) ha)
    hj (fun i hi hc => by
      have hcut : cut 0 i = 0 := by simpa only [χ, ite_eq_left hi] using hc
      exact ite_eq_left hcut) (t • ψ)
    (fun i hi => by simp [(hψ i hi).1, (hψ i hi).2]) X
  have hbefore : (Matrix.diagonal fun i => χ 0 i / U i) = C 0 := by
    apply congrArg Matrix.diagonal
    funext i
    simp only [U, Nat.add_zero, div_div_eq_mul_div, mul_comm (χ 0 i) a, mul_div_assoc]
    rfl
  have hratio : (∏ i, if χ 0 i = 0 then 1 else V i / U i) = Complex.exp logRatio := by
    rw [show logRatio = _ from rfl, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : χ 0 i = 0
    · simp [hi]
    · have he : L i + R i / a = U i := by
        dsimp [U, μ]
        rw [add_div, mul_div_cancel_left₀ _ ha]
      have hU : U i ≠ 0 := div_ne_zero (hμ i hi) ha
      rw [ite_eq_right hi, he, ← div_self hU, ← add_div, ← hV, Complex.exp_log]
      exact div_ne_zero (div_ne_zero (hν i hi) ha) hU
  have hafter : (Matrix.diagonal fun i => χ 0 i / V i) =
      t ^ 2 • Matrix.diagonal g + t ^ 2 • C 1 := by
    dsimp only [C]
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    change χ 0 i / V i = t ^ 2 * g i + t ^ 2 * (b * (χ 1 i / μ (j + 1) i))
    by_cases hi : i ∈ S
    · have hs := lastMode_absorbedSlowCovariance_eq_causalShell_add_next_of_normalization
        D k (Z j) z (hZ j).ne' hz' (ω i) (q i)
      dsimp only at hs
      rw [hab] at hs
      change cut 0 i / ((Z j : ℂ) * (1 + (z : ℂ) * cut 0 i) * L i + R i) =
        g i / b + cut 1 i / μ (j + 1) i at hs
      have hv : χ 0 i / V i = a *
          (cut 0 i / ((Z j : ℂ) * (1 + (z : ℂ) * cut 0 i) * L i + R i)) := by
        simp only [V, ν, χ, ite_eq_left hi, div_div_eq_mul_div, mul_div_assoc]
        ring
      rw [hv, hs, show χ 1 i = cut 1 i from ite_eq_left hi, ← ht,
        mul_add, mul_assoc, mul_div_cancel₀ _ hb]
      ring
    · simp [χ, hi, hg i hi]
  rw [hbefore, hratio, hafter] at hAbs
  rw [← lastMode_selectedMoment_add_covariance_rescale (t ^ 2 • Matrix.diagonal g) (C 1) t ψ]
  exact hAbs

set_option backward.isDefEq.respectTransparency false in
/-- In the selected polynomial the correction adds its opposite to the
Gaussian quadratic form. Transporting both by the outgoing field map
takes `L + R/Zⱼ` to `L + R/Zⱼ₊₁`, including at zero selected eigenvalues
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedMoment_withKinetic_eq_nextShellAt_of_nonzero
    (D : AdaptedInfraredCutoffData) (H : FiniteTorusPrescribedHistory)
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hHZ : ∀ j, H.Z j = Z j)
    (j k : ℕ) {n d : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (S : Finset (Fin n)) (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hψ : ∀ i ∈ S, ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0)
    (hActive : ∀ i, adaptedInfraredCutoff D k (q i) = 0 →
      ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0)
    (X : Algebra n) :
    let z := Z (j + 1) / Z j - 1
    let cut l i := (adaptedInfraredCutoff D (k + l) (q i) : ℂ)
    let χ l i := if i ∈ S then cut l i else 0
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let μ l i := (Z l : ℂ) * L i + R i
    let ν i := (Z j : ℂ) * (1 + (z : ℂ) * χ 0 i) * L i + R i
    let g i := criticalAbsorbedShell D k (Z j) z false (ω i) (q i)
    (∀ i, χ 0 i ≠ 0 → μ j i ≠ 0) →
    (∀ i, χ 0 i ≠ 0 → ν i ≠ 0) →
    (∀ i, i ∉ S → g i = 0) →
    let C l := Matrix.diagonal fun i => (Z (j + l) : ℂ) * (χ l i / μ (j + l) i)
    let t := H.fieldScale j
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    let A := bilinearForm n (Matrix.diagonal fun i =>
      if cut 0 i = 0 then 0 else -(z : ℂ) * L i)
    let a := ∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i / (L i + R i / (Z j : ℂ)))
    let K l := bilinearForm n (Matrix.diagonal fun i => L i + R i / (Z (j + l) : ℂ))
    finiteVolumeShellMoment (C 0) LinearMap.id (t • ψ) X *
        IsNilpotent.exp (ExteriorAlgebra.map (t • ψ) (K 0)) =
      Complex.exp a • (finiteVolumeShellMoment (C 1) LinearMap.id ψ
        (finiteVolumeShellMoment (t ^ 2 • Matrix.diagonal g) LinearMap.id f
          (X * IsNilpotent.exp A)) * IsNilpotent.exp (ExteriorAlgebra.map ψ (K 1))) := by
  classical
  intro z cut χ L R μ ν g hμ hν hg C t f A a K
  have ht : t ^ 2 * (Z (j + 1) : ℂ) = (Z j : ℂ) := by
    simpa only [t, ← hHZ] using H.fieldScale_sq j
  have hZj : (Z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ j).ne'
  have hZj' : (Z (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ (j + 1)).ne'
  have ht' : t ^ 2 * (1 + (z : ℂ)) = 1 := by
    dsimp only [z]
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
    have he : 1 + ((Z (j + 1) : ℂ) / (Z j : ℂ) - 1) =
        (Z (j + 1) : ℂ) / (Z j : ℂ) := by ring
    rw [he, ← mul_div_assoc, ht, div_self hZj]
  have hR : t ^ 2 / (Z j : ℂ) = (Z (j + 1) : ℂ)⁻¹ := by
    field_simp
    exact ht
  let u i := L i + R i / (Z j : ℂ)
  let v i := if cut 0 i = 0 then 0 else -(z : ℂ) * L i
  let F := bilinearForm n (Matrix.diagonal fun i => u i - v i)
  let P := ExteriorAlgebra.map (t • ψ)
  let Q := ExteriorAlgebra.map ψ
  have hdiag (c : Fin n → ℂ) :
      bilinearForm n (Matrix.diagonal c) = ∑ i, c i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hF : K 0 = A + F := by
    change bilinearForm n (Matrix.diagonal u) = _
    rw [← bilinearForm_add, Matrix.diagonal_add]
    apply congrArg (fun c => bilinearForm n (Matrix.diagonal c))
    funext i
    ring
  have hpair (i : Fin n) : pair i i =
      ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i) := rfl
  have hp (i : Fin n) : P (pair i i) = t ^ 2 • Q (pair i i) := by
    simp only [hpair, P, Q, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply,
      map_smul, smul_mul_smul, pow_two]
  have hFK : P F = Q (K 1) := by
    change P (bilinearForm n (Matrix.diagonal fun i => u i - v i)) =
      Q (bilinearForm n (Matrix.diagonal fun i => L i + R i / (Z (j + 1) : ℂ)))
    simp only [hdiag, map_sum, map_smul, hp, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : cut 0 i = 0
    · have he : adaptedInfraredCutoff D k (q i) = 0 :=
        Complex.ofReal_eq_zero.mp (by simpa only [cut, Nat.add_zero] using hi)
      obtain ⟨hb, hw⟩ := hActive i he
      simp [Q, hpair, hb, hw]
    · have hs : (u i - v i) * t ^ 2 = L i + R i / (Z (j + 1) : ℂ) := by
        have hu : u i - v i = (1 + (z : ℂ)) * L i + R i / (Z j : ℂ) := by
          simp only [u, v, ite_eq_right hi]
          ring
        calc
          _ = (t ^ 2 * (1 + (z : ℂ))) * L i + (t ^ 2 / (Z j : ℂ)) * R i := by
            rw [hu]
            ring
          _ = _ := by rw [ht', hR, one_mul, div_eq_mul_inv, mul_comm ((Z (j + 1) : ℂ)⁻¹)]
      rw [hs]
  have hnilA : IsNilpotent A := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hnilF : IsNilpotent F := ⟨_, bilinearForm_pow_eq_zero _⟩
  have he : IsNilpotent.exp (P (K 0)) =
      IsNilpotent.exp (P A) * IsNilpotent.exp (Q (K 1)) := by
    have hnilK : IsNilpotent (K 0) := ⟨_, bilinearForm_pow_eq_zero _⟩
    rw [← IsNilpotent.map_exp hnilK P, hF,
      IsNilpotent.exp_add_of_commute (bilinearForm_commute _ _) hnilA hnilF,
      map_mul, IsNilpotent.map_exp hnilA, IsNilpotent.map_exp hnilF, hFK]
  have h := lastMode_selectedMoment_eq_nextShellAt_of_nonzero D H Z hZ hHZ j k ω q S ψ hψ X
    hμ hν hg
  rw [he, ← mul_assoc]
  change (finiteVolumeShellMoment (C 0) LinearMap.id (t • ψ) X * IsNilpotent.exp (P A)) * _ = _
  rw [show finiteVolumeShellMoment (C 0) LinearMap.id (t • ψ) X *
      IsNilpotent.exp (P A) = _ from h, smul_mul_assoc]

end TiltedIsing.Impl.Transfer
