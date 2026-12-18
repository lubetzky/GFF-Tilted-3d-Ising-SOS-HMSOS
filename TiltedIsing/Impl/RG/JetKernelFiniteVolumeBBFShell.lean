-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # The actual flavor-diagonal pairing in unit Gram coordinates -/

public section
open Classical
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The coefficient used by the finite-quotient BBF datum. Dividing out
one copy of the shell Gram cost and the two jet powers is the same
normalization used for the bulk datum. -/
@[expose] noncomputable def finiteVolumeJetBBFUnitPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (s c : ℝ) (l r : JetLeg × Q[Γ]) : ℂ :=
  let w := infraredLabelFlavor l.1.1
  if l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧ w = infraredLabelFlavor r.1.1 then
    ((c * s ^ (l.1.2.order + r.1.2.order) : ℝ) : ℂ)⁻¹ *
      finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.1.2 r.1.2 (l.2 - r.2)
  else 0

/-- Both uniform primitive inputs for the actual gauged
quotient shell, with a Gram constant depending only on the common
shape, stopping, adaptation and bulk line constants. -/
theorem sourceRGShellBounds_quotient_BBF
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell k) :
    let s := infraredScale D.shell k
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let c := C * s * (2 * L) ^ 4
    let I := AddChar Q[Γ] ℂ
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ I)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s c
    (∀ t l r, J (l.1, l.2 + t) (r.1, r.2 + t) = J l r) ∧
    (∀ l r, (∑' x : Q[Γ], ‖J (l, x) (r, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ (c₁ * s / c) / s ^ 2) ∧
    ∃ A B : JetLeg × Q[Γ] → E,
      (∀ l r, J l r = ⟪A l, B r⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ r, ‖B r‖ ≤ 1) := by
  intro s L C c I E J
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hden (m m' : JetMultiIndex) :
      0 < c * s ^ (m.order + m'.order) := by positivity
  refine ⟨fun t l r => by simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub],
    ?_, ?_⟩
  · intro l r
    rw [tsum_fintype]
    change ∑ x : Q[Γ], ‖J (l, x) (r, 0)‖ * _ ≤ _
    by_cases h : l.1.val % 2 = 0 ∧ r.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1 = infraredLabelFlavor r.1
    · simp only [J, finiteVolumeJetBBFUnitPairing, ite_eq_left h, sub_zero, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, abs_of_nonneg (pow_nonneg hs.le (l.2.order + r.2.order)), mul_assoc,
        ← Finset.mul_sum, finiteVolumeJetBBFLineWeight]
      let w := infraredLabelFlavor l.1
      have hline : (∑ q : Q[Γ], ‖finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.2 r.2 q‖ *
          Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
          c₁ * s ^ (l.2.order + r.2.order) / s :=
        sourceRGShellBounds_quotient_line_le Γ (τ w) (hτ w) D k κ c₁ cΓ g w l.2 r.2 hm hg
      apply (mul_le_mul_of_nonneg_left hline (inv_nonneg.mpr (hden l.2 r.2).le)).trans_eq
      have hc' : c ≠ 0 := hc0.ne'
      have hs' : s ≠ 0 := hs.ne'
      have hp : s ^ (l.2.order + r.2.order) ≠ 0 := pow_ne_zero _ hs'
      field_simp
    · simp only [J, finiteVolumeJetBBFUnitPairing, ite_eq_right h, norm_zero, zero_mul,
        Finset.sum_const_zero]
      positivity
  have hG := fun w => sourceRGShellBounds_quotient_gram Γ P B b N cstar hB hb hN hc
    hupper hlower (τ w) (hτ w) D k κ c₁ cΓ g w hm hg hstop
  choose U W hUW hU hW using hG
  let d (m : JetMultiIndex) := Real.sqrt (C * s) * (2 * L) ^ 2 * s ^ m.order
  have hd (m : JetMultiIndex) : 0 < d m := by dsimp [d]; positivity
  have hdprod (m m' : JetMultiIndex) : d m * d m' = c * s ^ (m.order + m'.order) := by
    calc
      _ = (Real.sqrt (C * s) * Real.sqrt (C * s)) * (2 * L) ^ 4 *
          s ^ (m.order + m'.order) := by dsimp only [d]; rw [pow_add]; ring
      _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ C * s by positivity)]
  have hfactor (m : JetMultiIndex) :
      Real.sqrt (C * s) * (2 * L * s) ^ m.order ≤ d m := by
    have hm' : m.order ≤ 2 := m.property
    dsimp [d]
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * L) hm') (Real.sqrt_nonneg _)) (by positivity)
  let a (l : JetLeg × Q[Γ]) (w : Fin 2) :=
    if l.1.1.val % 2 = 0 ∧ infraredLabelFlavor l.1.1 = w then
      ((d l.1.2 : ℂ)⁻¹) • U w l.1.2 l.2 else 0
  let b' (l : JetLeg × Q[Γ]) (w : Fin 2) :=
    if l.1.1.val % 2 = 1 ∧ infraredLabelFlavor l.1.1 = w then
      ((d l.1.2 : ℂ)⁻¹) • W w l.1.2 l.2 else 0
  have hunit (l : JetLeg × Q[Γ]) (V : EuclideanSpace ℂ I) (hV : ‖V‖ ≤ d l.1.2) :
      ‖((d l.1.2 : ℂ)⁻¹) • V‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd _)]
    calc
      _ ≤ (d l.1.2)⁻¹ * d l.1.2 := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (hd _).le)
      _ = _ := inv_mul_cancel₀ (hd _).ne'
  have hv (F : Fin 2 → EuclideanSpace ℂ I) (w : Fin 2)
      (hw : ‖F w‖ ≤ 1) (hzero : ∀ v, v ≠ w → F v = 0) :
      ‖(WithLp.toLp 2 F : E)‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num)
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ j, ‖F j‖ ^ 2 ≤ _
    rw [Finset.sum_eq_single w]
    · exact pow_le_pow_left₀ (norm_nonneg _) hw 2
    · intro v _ hne
      simp [hzero v hne]
    · simp
  refine ⟨fun l => WithLp.toLp 2 (a l), fun r => WithLp.toLp 2 (b' r), ?_,
    fun l => hv (a l) (infraredLabelFlavor l.1.1) ?_ ?_,
    fun r => hv (b' r) (infraredLabelFlavor r.1.1) ?_ ?_⟩
  · intro l r
    rw [PiLp.inner_apply]
    change J l r = ∑ w, ⟪a l w, b' r w⟫_ℂ
    rw [Finset.sum_eq_single (infraredLabelFlavor l.1.1)]
    · by_cases hl : l.1.1.val % 2 = 0
      · by_cases hr : r.1.1.val % 2 = 1
        · by_cases hf : infraredLabelFlavor l.1.1 = infraredLabelFlavor r.1.1
          · rw [show J l r = _ from
              ite_eq_left (show l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧
                infraredLabelFlavor l.1.1 = infraredLabelFlavor r.1.1 from ⟨hl, hr, hf⟩)]
            dsimp only [a, b']
            rw [ite_eq_left ⟨hl, rfl⟩, ite_eq_left ⟨hr, hf.symm⟩]
            rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, ← hUW,
              ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, hdprod]
          · simp only [J, finiteVolumeJetBBFUnitPairing, a, b', hl, hr, hf, Ne.symm hf,
              true_and, and_self, ite_false, ite_true, inner_zero_right]
        · simp only [J, finiteVolumeJetBBFUnitPairing, b', hr, false_and, and_false,
            ite_false, inner_zero_right]
      · simp only [J, finiteVolumeJetBBFUnitPairing, a, hl, false_and, ite_false, inner_zero_left]
    · intro w _ hne
      simp [a, hne.symm]
    · simp
  · dsimp [a]
    split_ifs
    · exact hunit _ _ ((hU _ _ _).trans (hfactor _))
    · simp
  · intro v hv
    simp [a, hv.symm]
  · dsimp [b']
    split_ifs
    · exact hunit _ _ ((hW _ _ _).trans (hfactor _))
    · simp
  · intro v hv
    simp [b', hv.symm]

end TiltedIsing.Impl.RG
