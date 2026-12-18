-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import TiltedIsing.Impl.RG.InfraredLocalizationTaylor
import Mathlib.Tactic

/-! # Gram vectors that retain the Taylor gain on the shifted grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ComplexConjugate InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Use the actual finite Fourier modes to represent
the normalized sampled pairing. Moving either leg with its twist
phase changes its Gram vector by at most the momentum radius times
the length of the lift. The same vectors have norm at most one for
the ordinary Gram estimate, including at singular twists. -/
theorem witnessEndpoint_sampledGramVectors_both_of_spectralMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (s cGram a : ℝ)
    (hs : 0 < s) (hc : 0 < cGram) (ha : 1 ≤ a) :
    let I := AddChar Q[Γ] ℂ
    let p (w : Fin 2) (χ : I) := infraredCharacterMomentum (infraredShiftedCharacter Γ (τ w) χ)
    let v := (Fintype.card Q[Γ] : ℝ)⁻¹ / (cGram * s)
    (∀ w χ, g w (p w χ) ≠ 0 → momentumNorm (p w χ) ≤ a * s) →
    (∀ w, (v * ∑ χ, ‖g w (p w χ)‖) * a ^ 4 ≤ 1) →
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ I)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    ∃ A B : JetLeg × Q[Γ] → E,
      (∀ l r, J l r = ⟪A l, B r⟫_ℂ) ∧
      (∀ l, ‖A l‖ ≤ 1) ∧ (∀ r, ‖B r‖ ≤ 1) ∧
      (∀ l (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor l.1.1) z • A (l.1, l.2 + (z : Q[Γ])) - A l‖ ≤
          (a * s) * momentumNorm (rgIntegerDisplacement z)) ∧
      (∀ r (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor r.1.1) z • B (r.1, r.2 + (z : Q[Γ])) - B r‖ ≤
          (a * s) * momentumNorm (rgIntegerDisplacement z)) := by
  intro I p v hp hm E J
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  let b (w : Fin 2) (α : Fin 4) (m : JetMultiIndex) (χ : I) : ℂ :=
    ((s : ℂ) ^ m.order)⁻¹ * jetLegMultiplier α m (p w χ)
  have hb w α m χ (hχ : g w (p w χ) ≠ 0) : ‖b w α m χ‖ ≤ a ^ 2 := by
    have hcoord (i : Fin 2) : |jetMomentumCoordinate (p w χ) i| ≤ a * s := by
      have hq := (infraredExternal_productNorm_le_momentumNorm (p w χ)).trans (hp w χ hχ)
      fin_cases i
      · exact (norm_fst_le _).trans hq
      · exact (norm_snd_le _).trans hq
    calc
      _ ≤ (s ^ m.order)⁻¹ * (a * s) ^ m.order := by
        simp only [b, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact mul_le_mul_of_nonneg_left (jetLegMultiplier_norm_le_of_coordinates α m _ _ hcoord)
          (by positivity)
      _ = a ^ m.order := by rw [mul_pow]; field_simp
      _ ≤ _ := pow_le_pow_right₀ ha m.property
  let c (w : Fin 2) (χ : I) := g w (p w χ)
  let U (w : Fin 2) (l : JetLeg × Q[Γ]) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 (fun χ =>
      (Real.sqrt v : ℂ) *
        (conj (b w (jetBlackLabel w) l.1.2 χ * χ l.2) * infraredGramLeft (c w χ)))
  let W (w : Fin 2) (l : JetLeg × Q[Γ]) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 (fun χ =>
      (Real.sqrt v : ℂ) *
        ((b w (jetWhiteLabel w) l.1.2 χ * χ (-l.2)) * infraredGramRight (c w χ)))
  have hweight (w : Fin 2) (d : ℝ) (hd : 0 ≤ d)
      (f : I → ℂ) (e : ℂ → ℂ) (he : ∀ z, ‖e z‖ = Real.sqrt ‖z‖)
      (hf : ∀ χ, c w χ ≠ 0 → ‖f χ‖ ≤ a ^ 2 * d) :
      ‖(WithLp.toLp 2 (fun χ => (Real.sqrt v : ℂ) * (f χ * e (c w χ))) :
        EuclideanSpace ℂ I)‖ ≤ d := by
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ χ, v * ((a ^ 2 * d) ^ 2 * ‖c w χ‖) := by
        apply Finset.sum_le_sum
        intro χ _
        change ‖(Real.sqrt v : ℂ) * (f χ * e (c w χ))‖ ^ 2 ≤ _
        simp only [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hv, he,
          Real.sq_sqrt (norm_nonneg _)]
        by_cases hχ : c w χ = 0
        · simp [hχ]
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf χ hχ) 2)
              (norm_nonneg _)) hv
      _ = (v * ∑ χ, ‖c w χ‖) * a ^ 4 * d ^ 2 := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hm w)
  have hU w l : ‖U w l‖ ≤ 1 := by
    apply hweight w 1 zero_le_one _ _ (fun z => (infraredGramFactor_norms z).1)
    intro χ hχ
    simpa [norm_mul, χ.norm_apply] using hb w (jetBlackLabel w) l.1.2 χ hχ
  have hW w l : ‖W w l‖ ≤ 1 := by
    apply hweight w 1 zero_le_one _ _ (fun z => (infraredGramFactor_norms z).2)
    intro χ hχ
    simpa [norm_mul, χ.norm_apply] using hb w (jetWhiteLabel w) l.1.2 χ hχ
  have hphase (w : Fin 2) (χ : I) (z : ℤ × ℤ) (hχ : c w χ ≠ 0) :
      ‖(τ w z)⁻¹ * χ (z : Q[Γ]) - 1‖ ≤ (a * s) * momentumNorm (rgIntegerDisplacement z) := by
    rw [← infraredShiftedCharacter_planeWave Γ (τ w) (hτ w) χ z]
    exact (infraredPhase_sub_one_le _).trans
      ((infraredMomentumDot_abs_le _ _).trans
        (mul_le_mul_of_nonneg_right (hp w χ hχ) (momentumNorm_nonneg _)))
  have hconj (w : Fin 2) (z : ℤ × ℤ) : conj (τ w z) = (τ w z)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hτ]
    simp
  have hshift (w : Fin 2) (l : JetLeg × Q[Γ]) (z : ℤ × ℤ) :
      ‖τ w z • U w (l.1, l.2 + (z : Q[Γ])) - U w l‖ ≤
        (a * s) * momentumNorm (rgIntegerDisplacement z) := by
    let d := (a * s) * momentumNorm (rgIntegerDisplacement z)
    let f (χ : I) := conj (b w (jetBlackLabel w) l.1.2 χ * χ l.2) *
      conj ((τ w z)⁻¹ * χ (z : Q[Γ]) - 1)
    have he :
        τ w z • U w (l.1, l.2 + (z : Q[Γ])) - U w l =
          WithLp.toLp 2 (fun χ => (Real.sqrt v : ℂ) * (f χ * infraredGramLeft (c w χ))) := by
      ext χ
      change τ w z * ((Real.sqrt v : ℂ) *
        (conj (b w (jetBlackLabel w) l.1.2 χ * χ (l.2 + (z : Q[Γ]))) * infraredGramLeft (c w χ))) -
        (Real.sqrt v : ℂ) * (conj (b w (jetBlackLabel w) l.1.2 χ * χ l.2) * infraredGramLeft (c w χ)) =
        (Real.sqrt v : ℂ) * (f χ * infraredGramLeft (c w χ))
      rw [χ.map_add_eq_mul]
      simp only [f, map_mul, map_sub, map_inv₀, hconj, inv_inv, map_one]
      ring
    rw [he]
    refine hweight w d (mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg _)) _
      _ (fun u => (infraredGramFactor_norms u).1) ?_
    intro χ hχ
    simp only [f, norm_mul, Complex.norm_conj, χ.norm_apply, mul_one]
    exact mul_le_mul (hb w (jetBlackLabel w) l.1.2 χ hχ) (hphase w χ z hχ)
      (norm_nonneg _) (by positivity)
  have hshiftRight (w : Fin 2) (l : JetLeg × Q[Γ]) (z : ℤ × ℤ) :
      ‖τ w z • W w (l.1, l.2 + (z : Q[Γ])) - W w l‖ ≤
        (a * s) * momentumNorm (rgIntegerDisplacement z) := by
    let d := (a * s) * momentumNorm (rgIntegerDisplacement z)
    let f (χ : I) := (b w (jetWhiteLabel w) l.1.2 χ * χ (-l.2)) *
      conj ((τ w z)⁻¹ * χ (z : Q[Γ]) - 1)
    have he :
        τ w z • W w (l.1, l.2 + (z : Q[Γ])) - W w l =
          WithLp.toLp 2 (fun χ => (Real.sqrt v : ℂ) * (f χ * infraredGramRight (c w χ))) := by
      ext χ
      change τ w z * ((Real.sqrt v : ℂ) *
        ((b w (jetWhiteLabel w) l.1.2 χ * χ (-(l.2 + (z : Q[Γ])))) * infraredGramRight (c w χ))) -
        (Real.sqrt v : ℂ) * ((b w (jetWhiteLabel w) l.1.2 χ * χ (-l.2)) * infraredGramRight (c w χ)) =
        (Real.sqrt v : ℂ) * (f χ * infraredGramRight (c w χ))
      have hχ (x : Q[Γ]) : conj (χ x) = χ (-x) := by
        rw [χ.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, χ.norm_apply, one_pow]
        norm_num
      rw [neg_add, χ.map_add_eq_mul]
      simp only [f, map_mul, map_sub, map_inv₀, hconj, hχ, inv_inv, map_one]
      ring
    rw [he]
    refine hweight w d (mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg _)) _
      _ (fun u => (infraredGramFactor_norms u).2) ?_
    intro χ hχ
    simp only [f, norm_mul, Complex.norm_conj, χ.norm_apply, mul_one]
    exact mul_le_mul (hb w (jetWhiteLabel w) l.1.2 χ hχ) (hphase w χ z hχ)
      (norm_nonneg _) (by positivity)
  let left (l : JetLeg × Q[Γ]) (w : Fin 2) :=
    if l.1.1.val % 2 = 0 ∧ infraredLabelFlavor l.1.1 = w then U w l else 0
  let right (l : JetLeg × Q[Γ]) (w : Fin 2) :=
    if l.1.1.val % 2 = 1 ∧ infraredLabelFlavor l.1.1 = w then W w l else 0
  have hone (F : Fin 2 → EuclideanSpace ℂ I) (w : Fin 2) (C : ℝ) (hC : 0 ≤ C)
      (hw : ‖F w‖ ≤ C) (hzero : ∀ w', w' ≠ w → F w' = 0) :
      ‖(WithLp.toLp 2 F : E)‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ w', ‖F w'‖ ^ 2) ≤ C ^ 2
    rw [Finset.sum_eq_single w]
    · exact pow_le_pow_left₀ (norm_nonneg _) hw 2
    · intro w' _ hne
      simp [hzero w' hne]
    · simp
  refine ⟨fun l => WithLp.toLp 2 (left l), fun l => WithLp.toLp 2 (right l), ?_,
    ?_, ?_, ?_, ?_⟩
  · intro l r
    let w := infraredLabelFlavor l.1.1
    rw [PiLp.inner_apply]
    change J l r = ∑ u, ⟪left l u, right r u⟫_ℂ
    rw [Finset.sum_eq_single w]
    · by_cases hl : l.1.1.val % 2 = 0
      · by_cases hr : r.1.1.val % 2 = 1 ∧ infraredLabelFlavor r.1.1 = w
        · have hJ : J l r =
              (((cGram * s) * s ^ (l.1.2.order + r.1.2.order) : ℝ) : ℂ)⁻¹ *
                finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.1.2 r.1.2 (l.2 - r.2) := by
            unfold J finiteVolumeJetBBFUnitPairing
            rw [ite_eq_left ⟨hl, hr.1, hr.2.symm⟩]
          rw [hJ, show left l w = U w l by simp [left, hl, w],
            show right r w = W w r by simp [right, hr], PiLp.inner_apply]
          let x := infraredTorusImageEquiv Γ (l.2 - r.2, 0)
          have hx : (x : Q[Γ]) = l.2 - r.2 := infraredTorusImageEquiv_quotient Γ _ _
          simp only [finiteVolumeJetGaugeShell, jetFiniteVolumeShellJet]
          change _ * (τ w x * ((Fintype.card Q[Γ] : ℂ)⁻¹ * ∑ χ : I,
            jetShellJetSymbol w (g w) l.1.2 r.1.2 (p w χ) *
              Complex.exp (Complex.I * (momentumPairing (p w χ) (x.1, x.2) : ℂ)))) = _
          rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          rw [infraredShiftedCharacter_planeWave Γ (τ w) (hτ w) χ x, hx, sub_eq_add_neg,
            AddChar.map_add_eq_mul]
          change _ = ⟪(Real.sqrt v : ℂ) *
              (conj (b w (jetBlackLabel w) l.1.2 χ * χ l.2) * infraredGramLeft (c w χ)),
              (Real.sqrt v : ℂ) *
              ((b w (jetWhiteLabel w) r.1.2 χ * χ (-r.2)) * infraredGramRight (c w χ))⟫_ℂ
          simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
          have hv' : (Real.sqrt v : ℂ) * (Real.sqrt v : ℂ) = (v : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt hv
          rw [show (Real.sqrt v : ℂ) * (b w (jetBlackLabel w) l.1.2 χ * χ l.2 *
                conj (infraredGramLeft (c w χ))) * ((Real.sqrt v : ℂ) *
                (b w (jetWhiteLabel w) r.1.2 χ * χ (-r.2) * infraredGramRight (c w χ))) =
              ((Real.sqrt v : ℂ) * (Real.sqrt v : ℂ)) *
                (conj (infraredGramLeft (c w χ)) * infraredGramRight (c w χ)) *
                  (b w (jetBlackLabel w) l.1.2 χ * χ l.2 *
                    (b w (jetWhiteLabel w) r.1.2 χ * χ (-r.2))) by ring,
            hv', infraredGramFactor_inner]
          simp only [b, c, v, jetShellJetSymbol, Complex.ofReal_div, Complex.ofReal_inv,
            Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_inv]
          have hτinv : τ w x * (τ w x)⁻¹ = 1 := mul_inv_cancel₀ ((τ w).val_isUnit x).ne_zero
          linear_combination
            (((cGram : ℂ) * s)⁻¹ * ((s : ℂ) ^ l.1.2.order)⁻¹ *
              ((s : ℂ) ^ r.1.2.order)⁻¹ * (Fintype.card Q[Γ] : ℂ)⁻¹ *
              (jetLegMultiplier (jetBlackLabel w) l.1.2 (p w χ) *
               jetLegMultiplier (jetWhiteLabel w) r.1.2 (p w χ) *
               g w (p w χ)) * (χ l.2 * χ (-r.2))) * hτinv
        · have hzero : ¬(l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧
                infraredLabelFlavor l.1.1 = infraredLabelFlavor r.1.1) :=
              fun h => hr ⟨h.2.1, h.2.2.symm⟩
          simp only [J, finiteVolumeJetBBFUnitPairing, ite_eq_right hzero,
            right, ite_eq_right hr, inner_zero_right]
      · simp [J, finiteVolumeJetBBFUnitPairing, left, hl]
    · intro u _ hu
      simp [left, w, hu.symm]
    · simp
  · intro l
    apply hone _ (infraredLabelFlavor l.1.1) 1 zero_le_one
    · dsimp only [left]
      split_ifs
      · exact hU _ _
      · simp
    · intro w hw
      simp [left, hw.symm]
  · intro l
    apply hone _ (infraredLabelFlavor l.1.1) 1 zero_le_one
    · dsimp only [right]
      split_ifs
      · exact hW _ _
      · simp
    · intro w hw
      simp [right, hw.symm]
  · intro l z
    let w := infraredLabelFlavor l.1.1
    change ‖(WithLp.toLp 2 (fun u =>
      τ w z • left (l.1, l.2 + (z : Q[Γ])) u - left l u) : E)‖ ≤ _
    apply hone _ w _ (mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg _))
    · by_cases hl : l.1.1.val % 2 = 0
      · simpa [left, w, hl] using hshift w l z
      · simpa [left, hl] using mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg (rgIntegerDisplacement z))
    · intro u hu
      simp [left, w, hu.symm]

  · intro l z
    let w := infraredLabelFlavor l.1.1
    change ‖(WithLp.toLp 2 (fun u =>
      τ w z • right (l.1, l.2 + (z : Q[Γ])) u - right l u) : E)‖ ≤ _
    apply hone _ w _ (mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg _))
    · by_cases hl : l.1.1.val % 2 = 1
      · simpa [right, w, hl] using hshiftRight w l z
      · simpa [right, hl] using mul_nonneg (mul_nonneg ha₀ hs.le) (momentumNorm_nonneg (rgIntegerDisplacement z))
    · intro u hu
      simp [right, w, hu.symm]

/-- The black-leg projection of the Fourier Gram estimate. -/
theorem witnessEndpoint_sampledGramVectors_of_spectralMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (s cGram a : ℝ)
    (hs : 0 < s) (hc : 0 < cGram) (ha : 1 ≤ a) :
    let I := AddChar Q[Γ] ℂ
    let p (w : Fin 2) (χ : I) := infraredCharacterMomentum (infraredShiftedCharacter Γ (τ w) χ)
    let v := (Fintype.card Q[Γ] : ℝ)⁻¹ / (cGram * s)
    (∀ w χ, g w (p w χ) ≠ 0 → momentumNorm (p w χ) ≤ a * s) →
    (∀ w, (v * ∑ χ, ‖g w (p w χ)‖) * a ^ 4 ≤ 1) →
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ I)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    ∃ A B : JetLeg × Q[Γ] → E,
      (∀ l r, J l r = ⟪A l, B r⟫_ℂ) ∧
      (∀ l, ‖A l‖ ≤ 1) ∧ (∀ r, ‖B r‖ ≤ 1) ∧
      ∀ l (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor l.1.1) z • A (l.1, l.2 + (z : Q[Γ])) - A l‖ ≤
          (a * s) * momentumNorm (rgIntegerDisplacement z) := by
  intro I p v hp hm E J
  obtain ⟨A, B, hJ, hA, hB, hLeft, _⟩ :=
    witnessEndpoint_sampledGramVectors_both_of_spectralMass Γ τ hτ g s cGram a hs hc ha hp hm
  exact ⟨A, B, hJ, hA, hB, hLeft⟩

/-- The physical shell's existing reciprocal-grid counting budget pays
for the shifted Gram vectors at the same unit-Gram normalization. The
Taylor gain is uniform in the shift of the reciprocal grid. -/
theorem witnessEndpoint_sampledGramVectors_both_of_shellBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar I : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hstar : 0 < cstar) (hI : 1 ≤ I)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell j) (hc : 0 < cGram)
    (hcost : (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * I ^ 2 * c₁ *
      (2 * I) ^ 4 ≤ cGram) :
    let s := infraredScale D.shell j
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    ∃ A B : JetLeg × Q[Γ] → E,
      (∀ l r, J l r = ⟪A l, B r⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ r, ‖B r‖ ≤ 1) ∧
      (∀ l (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor l.1.1) z • A (l.1, l.2 + (z : Q[Γ])) - A l‖ ≤
          (2 * I * s) * momentumNorm (rgIntegerDisplacement z)) ∧
      (∀ r (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor r.1.1) z • B (r.1, r.2 + (z : Q[Γ])) - B r‖ ≤
          (2 * I * s) * momentumNorm (rgIntegerDisplacement z)) := by
  intro s E J
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hI₀ : 0 < I := zero_lt_one.trans_le hI
  have hrad (w : Fin 2) (p : ℝ × ℝ) (hp : g w p ≠ 0) : momentumNorm p ≤ 2 * I * s := by
    let z : ℂ := ⟨p.1, p.2⟩
    have hz := jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hp)
    rw [← jetKernelOneStep_momentumNorm] at hz
    exact hz.trans (by
      rw [show 2 * I * s = I * (2 * s) by ring]
      exact mul_le_mul_of_nonneg_right hInv (by positivity))
  have hsup (w : Fin 2) (p : ℝ × ℝ) : ‖g w p‖ ≤ c₁ / s := by
    by_cases hp : g w p = 0
    · rw [hp, norm_zero]
      exact div_nonneg S.line_pos.le hs.le
    apply sourceRGShellBounds_symbol_norm_le D j κ c₁ cΓ g w hm hg
    let z : ℂ := ⟨p.1, p.2⟩
    have hz := (jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hp)).trans_lt hm
    exact ⟨(Complex.abs_re_le_norm z).trans hz.le, (Complex.abs_im_le_norm z).trans hz.le⟩
  refine witnessEndpoint_sampledGramVectors_both_of_spectralMass Γ τ hτ g s cGram (2 * I)
    hs hc (by linarith) (fun w _ => hrad w _) ?_
  intro w
  have hstop' : cstar ≤ N * (I * s) :=
    hstop.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le hI) hN.le)
  have hmass := infraredTorus_basis_symbol_mass Γ P B b N (I * s) cstar (c₁ / s)
    hB hb hN (mul_pos hI₀ hs) hstar (div_nonneg S.line_pos.le hs.le) hstop'
    hupper hlower (τ w) (hτ w) (g w) (hsup w) (fun p hp => by
      by_contra hn
      exact (not_lt_of_ge (hrad w p hn)) (by linarith only [hp]))
  let F := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2
  let m := ∑ χ : AddChar Q[Γ] ℂ, ‖g w (infraredCharacterMomentum (infraredShiftedCharacter Γ (τ w) χ))‖
  change (((Fintype.card Q[Γ] : ℝ)⁻¹ / (cGram * s)) * m) * (2 * I) ^ 4 ≤ 1
  rw [show (((Fintype.card Q[Γ] : ℝ)⁻¹ / (cGram * s)) * m) * (2 * I) ^ 4 =
      ((Fintype.card Q[Γ] : ℝ)⁻¹ * m) * (2 * I) ^ 4 / (cGram * s) by ring]
  apply (div_le_one (mul_pos hc hs)).mpr
  calc
    _ ≤ (F * (I * s) ^ 2 * (c₁ / s)) * (2 * I) ^ 4 :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = (F * I ^ 2 * c₁ * (2 * I) ^ 4) * s := by field_simp
    _ ≤ cGram * s := mul_le_mul_of_nonneg_right hcost hs.le

/-- The black-leg projection of the shell's Fourier Gram estimate. -/
theorem witnessEndpoint_sampledGramVectors_of_shellBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar I : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hstar : 0 < cstar) (hI : 1 ≤ I)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell j) (hc : 0 < cGram)
    (hcost : (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * I ^ 2 * c₁ *
      (2 * I) ^ 4 ≤ cGram) :
    let s := infraredScale D.shell j
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    ∃ A B : JetLeg × Q[Γ] → E,
      (∀ l r, J l r = ⟪A l, B r⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ r, ‖B r‖ ≤ 1) ∧
      ∀ l (z : ℤ × ℤ),
        ‖τ (infraredLabelFlavor l.1.1) z • A (l.1, l.2 + (z : Q[Γ])) - A l‖ ≤
          (2 * I * s) * momentumNorm (rgIntegerDisplacement z) := by
  intro s E J
  obtain ⟨A, B, hJ, hA, hB, hLeft, _⟩ :=
    witnessEndpoint_sampledGramVectors_both_of_shellBounds Γ P B b N cstar I
      hB hb hN hstar hI hupper hlower τ hτ D j κ c₁ cΓ cGram g hInv hm hg hstop hc hcost
  exact ⟨A, B, hJ, hA, hB, hLeft⟩

end TiltedIsing.Impl.Transfer
