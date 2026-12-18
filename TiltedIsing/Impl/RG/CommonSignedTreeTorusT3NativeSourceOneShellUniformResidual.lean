-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOneShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformImage
import Mathlib.Tactic

/-! # Uniform residual bound on a selected actual shell integrand

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The residual determinants are the two interpolated
blocks of the same selected tree and occurrence deletion history.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Normalize the short-image difference in the unit pairing, with constants
chosen from the inverse-chart cap. -/
theorem sourceRGShellBounds_unitPairing_short_le_uniform_of_inverseCap
    (I κ b cstar : ℝ) (hI : 1 ≤ I)
    (hκ : 0 < κ) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ), 0 < cGram →
        ∀ (g : Fin 2 → (ℝ × ℝ) → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g →
          cstar ≤ N * infraredScale D.shell k →
          ∀ (l m : JetLeg × (ℤ × ℤ)),
            momentumNorm ((l.2 - m.2).1, (l.2 - m.2).2) ≤ b * N / 4 →
            let s := infraredScale D.shell k
            ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
                (l.1, (l.2 : Q[Γ])) (m.1, (m.2 : Q[Γ])) -
              τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
                jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m‖ ≤
              (K * c₁ / cGram) * Real.exp (-a * Real.sqrt (N * s)) := by
  obtain ⟨K, a, hK, ha, hshort⟩ :=
    sourceRGShellBounds_shortImage_uniform_of_inverseCap I κ b cstar hI hκ hb hcstar
  refine ⟨K, a, hK, ha, ?_⟩
  intro D hD Γ inst P N hN hshape τ hτ k c₁ cΓ cGram hcGram g hm hg hstop l m hdist s
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let w := infraredLabelFlavor l.1.1
  let x := l.2 - m.2
  let q : Q[Γ] := x
  let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) l.1.2 m.1.2 w
  let e := l.1.2.order + m.1.2.order
  let d := cGram * s * s ^ e
  have hd : 0 < d := by dsimp [d]; positivity
  by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · have hm' : jetWickAdaptedRadius D k < Real.pi := by
      unfold jetWickAdaptedRadius
      have hs' : 0 < infraredScale D.shell k := hs
      have hn := norm_nonneg (jetAdaptedMomentumInverse D)
      nlinarith
    have hquot : (l.2 : Q[Γ]) - (m.2 : Q[Γ]) = q :=
      ((QuotientAddGroup.mk' Γ).map_sub l.2 m.2).symm
    have hgauge : finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.1.2 m.1.2 q =
        τ w x * infraredTorusImageCovariance Γ (τ w) f x := by
      rw [finiteVolumeJetGaugeShell, sourceRGShellBounds_grid_eq_periodization Γ
        (τ w) (hτ w) D k κ c₁ cΓ g w l.1.2 m.1.2 hm' hg,
        infraredTwistedPeriodization_gauge]
      unfold infraredTorusImageCovariance
      rw [← mul_assoc, mul_inv_cancel₀ ((τ w).val_isUnit x).ne_zero, one_mul]
    have hnorm :
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m =
          (d : ℂ)⁻¹ * f x := by
      simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
        jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, ite_eq_left h, f, w, x,
        d, e, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_inv_rev]
      ring
    simp only [finiteVolumeJetBBFUnitPairing, ite_eq_left h, hquot]
    rw [show infraredLabelFlavor l.1.1 = w from rfl, hgauge, hnorm]
    change ‖(d : ℂ)⁻¹ * (τ w x * infraredTorusImageCovariance Γ (τ w) f x) -
      τ w x * ((d : ℂ)⁻¹ * f x)‖ ≤ _
    rw [show (d : ℂ)⁻¹ * (τ w x * infraredTorusImageCovariance Γ (τ w) f x) -
      τ w x * ((d : ℂ)⁻¹ * f x) =
      (d : ℂ)⁻¹ * (τ w x * (infraredTorusImageCovariance Γ (τ w) f x - f x)) by ring,
      norm_mul, norm_mul, hτ, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
    have hh := hshort D hD Γ P N hN hshape (τ w) (hτ w) k c₁ cΓ g hm hg hstop
      w l.1.2 m.1.2 x hdist
    dsimp only at hh
    rw [Nat.add_assoc] at hh
    change ‖infraredTorusImageCovariance Γ (τ w) f x - f x‖ ≤
      K * c₁ * s ^ (1 + e) * Real.exp (-a * Real.sqrt (N * s)) at hh
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hd.le)).trans_eq
    dsimp only [d]
    rw [pow_add s 1 e, pow_one]
    field_simp
  · simp only [finiteVolumeJetBBFUnitPairing, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, ite_eq_right h, mul_zero, sub_zero, norm_zero]
    positivity

/-- The selected residual difference spends part of the spatial weight, with
constants fixed before the adapted chart. -/
theorem sourceRGShellBounds_selected_residual_defect_of_quotientGram_uniform_of_inverseCap
    (Icap κ b cstar : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Icap →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)),
        let proj := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        let C := jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z (Fin.castAdd n j))
        let C₀ := jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let x := fun j => rgIntegerDisplacement (z j).2
        let L := (∑ v, Real.sqrt (s * Metric.diam (Set.range (fun j => x ((a.words v).get j))))) +
          ∑ j : Fin h.1.val.toList.length, Real.sqrt (s * dist
            (x (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
            (x (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))
        let R := Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))
        (4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) * Real.exp (c * L) := by
  obtain ⟨K, c, hK, hc, he⟩ := sourceRGShellBounds_unitPairing_short_le_uniform_of_inverseCap Icap κ b cstar hIcap hκ hb hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro D hD Γ finP P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root z proj G C C₀ I x L R
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hcGram : 0 < cGram := S.gram_pos.trans_le hcost
  obtain ⟨E, hE, hE', U, V, hG, hU, hV⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  letI := hE
  letI := hE'
  let l i := z (Fin.castAdd n (Fin.castAdd q i))
  let m j := z (Fin.castAdd n (Fin.natAdd q j))
  have hC (i j) : C i j = ⟪A (proj (l i)), B (proj (m j))⟫_ℂ := hJ _ _
  have hC₀ (i j) : C₀ i j = ⟪U (l i), V (m j)⟫_ℂ := hG _ _
  have hR : R ≤ Real.sqrt (N * s) := by
    apply Real.sqrt_le_sqrt
    rw [mul_comm N s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hsqrt : 1 ≤ Real.sqrt 2 := by norm_num
    calc
      _ ≤ b * N / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) zero_lt_one
        linarith
      _ ≤ N := by rw [div_one]; nlinarith
  have hL : 0 ≤ L := add_nonneg
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have himage (hshort : L < R) (i j) :
      ‖C (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j) -
        C₀ (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j)‖ ≤
        (K * c₁ / cGram) * Real.exp (-c * R) := by
    let u := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h.2.val i))
    let v := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h.2.val j))
    have hd : momentumNorm (rgIntegerDisplacement ((z u).2 - (z v).2)) ≤ b * N / 4 := by
      by_contra! hd
      have hl := jetBBF_winding_charge_of_nonshort a h root (fun j => (z j).2)
        b N s hs.le u v hd.le
      exact (not_le_of_gt hshort) hl
    exact (he D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram hcGram g hm hg hstop (z u) (z v) hd).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr hc.le))) (by positivity [S.line_pos]))
  rw [show C = fun i j => ⟪A (proj (l i)), B (proj (m j))⟫_ℂ from Matrix.ext hC,
    show C₀ = fun i j => ⟪U (l i), V (m j)⟫_ℂ from Matrix.ext hC₀]
  apply wickResidualIntegral_lift_defect_le h.1.val a.blackVertex a.whiteVertex h.1.property h.2.val
    (by omega) (fun i => U (l i)) (fun j => V (m j)) (fun i => A (proj (l i))) (fun j => B (proj (m j)))
    (fun _ => hU _) (fun _ => hV _) (fun _ => hA _) (fun _ => hB _)
    (K * c₁ / cGram) c R L (by positivity [S.line_pos]) hc.le hL
  intro hshort i j
  rw [← hC, ← hC₀]
  exact himage hshort i j

end TiltedIsing.Impl.RG
