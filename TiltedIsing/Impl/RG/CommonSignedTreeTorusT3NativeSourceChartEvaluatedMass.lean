-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinExtension

/-! # From positive source words to one evaluated pinned input -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Sum an actual coefficientwise source expansion in the absolute
planar chart norm at the whole support. Each positive word pays at most
one support-diameter factor. -/
theorem planarSourcedJetRowNorm_le_of_sourceWordSum
    {I : Type*} {M : ℕ} (f : Fin M → ℤ × ℤ) (m : I → ℕ)
    (hm : ∀ i, 0 < m i) (pin : ∀ i, Fin (m i) → ℤ × ℤ)
    (hpin : ∀ i, Set.range (pin i) ⊆ Set.range f)
    (coeff : I → ℂ) (K : I → PlanarSourcedJetRows) (δ : PlanarSourcedJetRows)
    (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hδ : ∀ n a x, HasSum (fun i => coeff i * K i n a x) (δ n a x)) :
    planarSourcedJetRowNorm f δ σ κ ρ s ≤
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * planarTupleDiameter f))) *
        ∑' i, ‖coeff i‖ₑ * planarSourcedJetRowNorm (pin i) (K i) σ κ ρ s := by
  let J := Σ n : ℕ, (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)
  let w {q : ℕ} (e : Fin q → ℤ × ℤ) (j : J) :=
    (ρ ^ (j.1 + 2) * s ^ ((j.1 + 2 : ℝ) / 2 - σ) / (j.1 + 2).factorial) *
      (s ^ jetWordOrder j.2.1 * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e j.2.2))))
  let F := Real.exp (κ * Real.sqrt (s * planarTupleDiameter f))
  have hw {q : ℕ} (e : Fin q → ℤ × ℤ) (j : J) : 0 ≤ w e j := by
    dsimp only [w]
    positivity
  have hF : 0 ≤ F := Real.exp_nonneg _
  have hWd i j : w f j ≤ F * w (pin i) j := by
    have h := planarSourcedWeight_pinExtension_le (pin i) f (hm i) (hpin i) j.2.2 hκ hs
    dsimp only [w, F]
    calc
      _ ≤ (ρ ^ (j.1 + 2) * s ^ ((j.1 + 2 : ℝ) / 2 - σ) / (j.1 + 2).factorial) *
          (s ^ jetWordOrder j.2.1 *
            (Real.exp (κ * Real.sqrt (s * planarTupleDiameter f)) *
              Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (pin i) j.2.2))))) := by
        gcongr
      _ = _ := by ring
  have hEq {q : ℕ} (e : Fin q → ℤ × ℤ) (P : PlanarSourcedJetRows) :
      planarSourcedJetRowNorm e P σ κ ρ s =
        ∑' j : J, ENNReal.ofReal (w e j) * ‖P j.1 j.2.1 j.2.2‖ₑ := by
    rw [ENNReal.tsum_sigma' (fun j : J => ENNReal.ofReal (w e j) * ‖P j.1 j.2.1 j.2.2‖ₑ)]
    simp_rw [ENNReal.tsum_prod']
    unfold planarSourcedJetRowNorm
    refine tsum_congr fun n => tsum_congr fun a => tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hw e ⟨n, a, x⟩), ofReal_norm]
  have hpoint j : ENNReal.ofReal (w f j) * ‖δ j.1 j.2.1 j.2.2‖ₑ ≤
      ∑' i, ENNReal.ofReal F *
        (‖coeff i‖ₑ * (ENNReal.ofReal (w (pin i) j) * ‖K i j.1 j.2.1 j.2.2‖ₑ)) := by
    have hδj := hδ j.1 j.2.1 j.2.2
    rw [← hδj.tsum_eq]
    refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    have hi := ENNReal.ofReal_le_ofReal (hWd i j)
    rw [ENNReal.ofReal_mul hF] at hi
    simp only [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg (coeff i))] at *
    calc
      _ ≤ (ENNReal.ofReal F * ENNReal.ofReal (w (pin i) j)) *
          (ENNReal.ofReal ‖coeff i‖ * ENNReal.ofReal ‖K i j.1 j.2.1 j.2.2‖) :=
        mul_le_mul' hi le_rfl
      _ = _ := by ac_rfl
  rw [hEq f δ]
  refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
  rw [ENNReal.tsum_comm]
  simp only [hEq, ENNReal.tsum_mul_left, F]

end TiltedIsing.Impl.RG
