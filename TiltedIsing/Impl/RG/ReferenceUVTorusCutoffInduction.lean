-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCutoffNormTriangle
public import TiltedIsing.Impl.RG.ReferenceUVENNRealCutoffInduction
import Mathlib.Tactic

/-! # The actual common-scale cutoff induction -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The shell and dangerous-sector recurrences yield the
((3/4)^{N-h}) cutoff rate for the actual coefficient family. -/
theorem referenceUV_torusCutoffDecay_of_dangerousStep
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M N p : ℕ) (hM : N+p ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ : ℝ≥0∞) (B B' A : ℝ) (hB : 0 ≤ B) (hB' : 2*B ≤ B') (hA : 0 ≤ A)
    (hLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal B ≤ 1)
    (hLam' : 4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B ≤ (1/16 : ℝ≥0∞))
    (hRate : A*(1+(35/16)*B') ≤ B'/16)
    (hEdge : ∀ h : ℤ, 0 < h → h ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M h ω κ x ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-h)))
    (hAbs : ∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) ≤ M →
      referenceUV_uvNormScale h*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
        (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal B) :
    let Δ (h : ℤ) := referenceUV_torusNormalizedCutoffDifference L hL M h
      (((N:ℤ)-h).toNat+p) ((N:ℤ)-h).toNat v κ ε ρ γ
    (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) = N →
      let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h (n+p) n κ
        (referenceUV_fermionFugacity ε h)
      let ζ := referenceUV_sourceFugacity ρ h
      let s := referenceUV_uvNormScale h
      s*referenceUV_uvDangerousJointMass γ ζ m ≤ ENNReal.ofReal A*
        (s*referenceUV_uvIrrelevantJointMass γ ζ m+referenceUV_uvNormScale (N:ℤ)+
          referenceUV_uvCutoffMemory n h Δ)) →
    ∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) = N →
      referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε ρ γ ≤
        ENNReal.ofReal (B'*(3/4 : ℝ)^n) := by
  intro Δ hDanger
  let s (k : ℕ) := (N:ℤ)-(k:ℤ)
  let ζ (k : ℕ) := referenceUV_sourceFugacity ρ (s k)
  let m (k : ℕ) := referenceUV_torusSteinerInputDifferenceMass L hL v M (s k) (k+p) k κ
    (referenceUV_fermionFugacity ε (s k))
  let I (k : ℕ) := referenceUV_uvNormScale (s k)*referenceUV_uvIrrelevantJointMass γ (ζ k) (m k)
  let D (k : ℕ) := referenceUV_uvNormScale (s k)*referenceUV_uvDangerousJointMass γ (ζ k) (m k)
  let F (k : ℕ) := referenceUV_uvCutoffMemory k (s k) Δ
  let u : ℝ := (2 : ℝ)^(-2*(N:ℤ))
  have hsplit (k : ℕ) : Δ (s k) = I k+D k := by
    have hnat : ((N:ℤ)-s k).toNat = k := by dsimp [s]; omega
    unfold Δ referenceUV_torusNormalizedCutoffDifference
    rw [hnat, referenceUV_uvJointMass_eq_irrelevant_add_dangerous, mul_add]
    rfl
  have hbd (h : ℤ) (hh : 0 ≤ h) (hN : h ≤ N) : Δ h ≤ ENNReal.ofReal (2*B) := by
    let n := ((N:ℤ)-h).toNat
    have hn : h+(n:ℤ) = N := by dsimp [n]; omega
    have H := referenceUV_torusNormalizedCutoffDifference_le_add L hL M h (n+p) n v κ ε ρ γ
      (ENNReal.ofReal B) (ENNReal.ofReal B) (hAbs h (n+p) hh (by omega)) (hAbs h n hh (by omega))
    exact H.trans_eq (by rw [← ENNReal.ofReal_add hB hB, two_mul])
  have hf (k : ℕ) (hk : k ≤ N) : I k + D k ≠ ⊤ := by
    rw [← hsplit]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd (s k) (by dsimp [s]; omega) (by dsimp [s]; omega))
  have hIf (k : ℕ) (hk : k ≤ N) : I k ≠ ⊤ := (ENNReal.add_ne_top.mp (hf k hk)).1
  have hDf (k : ℕ) (hk : k ≤ N) : D k ≠ ⊤ := (ENNReal.add_ne_top.mp (hf k hk)).2
  have hFf (k : ℕ) (hk : k ≤ N) : F k ≠ ⊤ := by
    unfold F referenceUV_uvCutoffMemory
    refine (ENNReal.sum_lt_top.mpr fun j hj => ?_).ne
    have hj' := Finset.mem_range.mp hj
    exact (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hbd (s k+(j:ℤ)+1) (by dsimp [s]; omega) (by dsimp [s]; omega)))).lt_top
  have hinit : I 0+D 0 ≤ ENNReal.ofReal B' := by
    rw [← hsplit]
    exact (hbd (s 0) (by dsimp [s]; omega) (by dsimp [s]; omega)).trans (ENNReal.ofReal_le_ofReal hB')
  have hmem (k : ℕ) (_ : k < N) : F (k+1) = I k+D k+F k/4 := by
    have he : s (k+1) = s k-1 := by dsimp [s]; omega
    change referenceUV_uvCutoffMemory (k+1) (s (k+1)) Δ = _
    rw [he, referenceUV_uvCutoffMemory_succ, hsplit]
    change I k+D k+(1/4 : ℝ≥0∞)*F k = I k+D k+F k/4
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  have hirr (k : ℕ) (hk : k < N) : I (k+1) ≤ (11/16 : ℝ≥0∞)*(I k+D k) := by
    have hpos : 0 ≤ s k := by dsimp [s]; omega
    have htop : s k+((k+p:ℕ):ℤ) ≤ M := by dsimp [s]; omega
    have htop' : s k+(k:ℤ) ≤ M := by dsimp [s]; omega
    have H := referenceUV_torusNormalizedShell_difference_irrelevant_le L hL hL₁ M (s k) hpos
      (k+p) k htop htop' v hv κ ε ρ C hκ hε hC hsmall (hEdge (s k) (by dsimp [s]; omega) (by omega))
      γ (ENNReal.ofReal B) hLam (hAbs (s k) (k+p) hpos htop) (hAbs (s k) k hpos htop')
    have he : s k-1 = s (k+1) := by dsimp [s]; omega
    rw [he, show 1+(k+p) = k+1+p by omega, Nat.add_comm 1 k] at H
    have H' : I (k+1) ≤ (5/8 : ℝ≥0∞)*I k+4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B*Δ (s k) := by
      have hnat : ((N:ℤ)-s k).toNat = k := by dsimp [s]; omega
      unfold Δ referenceUV_torusNormalizedCutoffDifference
      rw [hnat]
      exact H
    rw [hsplit] at H'
    apply le_trans H'
    calc
      _ ≤ (5/8 : ℝ≥0∞)*(I k+D k)+(1/16 : ℝ≥0∞)*(I k+D k) :=
        add_le_add (mul_le_mul' le_rfl (le_add_right le_rfl)) (mul_le_mul' hLam' le_rfl)
      _ = _ := by
        have he : (5/8 : ℝ≥0∞)+(1/16 : ℝ≥0∞) = 11/16 := by
          have hf := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
            (show (5/8 : ℝ≥0)+(1/16 : ℝ≥0) = 11/16 by norm_num)
          rw [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
            ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0),
            ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0)] at hf
          simpa only [ENNReal.coe_ofNat, ENNReal.coe_one] using hf
        rw [← add_mul, he]
  have hdang (k : ℕ) (hk : k < N) : D (k+1) ≤ ENNReal.ofReal A*(I (k+1)+ENNReal.ofReal u+F (k+1)) := by
    exact hDanger (s (k+1)) (k+1) (by dsimp [s]; omega) (by dsimp [s]; omega)
  have hu : u ≤ (3/4 : ℝ)^N := by
    calc
      _ = (1/4 : ℝ)^N := by unfold u; rw [zpow_mul, zpow_natCast]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have H := referenceUV_cutoff_decay_of_ennreal_recurrences N B' A u I D F
    (by linarith) hA (by unfold u; positivity) hu hRate hIf hDf hFf hinit
    (by simp [F, referenceUV_uvCutoffMemory]) hmem hirr hdang
  intro h n hh hN
  have hn : n ≤ N := by omega
  have he : h = s n := by dsimp [s]; omega
  subst h
  have hnat : ((N:ℤ)-s n).toNat = n := by dsimp [s]; omega
  have H' := (hsplit n).le.trans (H n hn)
  unfold Δ at H'
  rw [hnat] at H'
  exact H'

end TiltedIsing.Impl.RG
