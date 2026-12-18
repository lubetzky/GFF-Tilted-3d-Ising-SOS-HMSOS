-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractDifferential
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellDecay
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
import Mathlib.Tactic

/-! # The signed datum estimate for the actual torus shell -/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On the actual shifted-grid shell, the signed datum is bounded by
the existing coefficient. Its only input masses are the
individual anchored quotient rows. The BBF contraction retains the
whole interpolated residual determinant. -/
theorem sourceRGShellBounds_quotient_datum_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell k)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (f e : Fin (r + 1) → ℕ) (mass : Fin (r + 1) → ℝ)
    (hlen : ∀ i, (a.words i).length = f i) (heven : ∀ i, Even (a.words i).length)
    (hret : n = ∑ i, e i)
    (hcap : ∀ i, Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex j = i} = f i - e i)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let s := infraredScale D.shell k
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let c := C * s * (2 * L) ^ 4
    let lam := c₁ * s / c
    let W := fun {d : ℕ} (x : Fin d → Q[Γ]) =>
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
    (∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
      W (fun j => (y.val j).2) * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤
        (f i).factorial * mass i) →
    jetKernelOneStepDatumNorm a (finiteVolumeJetBBFUnitPairing Γ τ g s c) K
      (fun _ x => W x) pin (4 / ((r + 1).factorial : ℝ) * ∏ i, u ^ (e i) * v ^ (f i - e i)) ≤
      (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        (∏ i, u ^ (e i) * v ^ (f i - e i)) * ∏ i, mass i := by
  intro s L C c lam W hinput
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlam : 0 ≤ lam := by dsimp [lam, c]; positivity
  obtain ⟨ht, hl, U, V, hUV, hU, hV⟩ :=
    sourceRGShellBounds_quotient_BBF Γ P B b N cstar hB hb hN hc hupper hlower
      τ hτ D k κ c₁ cΓ g hm hg hstop
  let datum := finiteVolumeJetBBFNormData Γ a f e mass hlen heven hret hcap
    (finiteVolumeJetBBFUnitPairing Γ τ g s c) ht U V hUV hU hV κ s lam S.kappa_nonneg hs
    hl K hK pin root pivot hpin hinput
  have hbound := datum.norm_le u v hu hv hlam
  simpa only [JetKernelOneStepNormData.norm, datum, finiteVolumeJetBBFNormData, W,
    Nat.add_sub_cancel] using hbound

/-- The selected actual unit pairing is a sum of gauged lattice
images in the same unit coordinates. This identity is applied to
tree lines while the residual determinant stays on the quotient. -/
theorem sourceRGShellBounds_unitPairing_eq_image_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (l m : JetLeg) (x y : Q[Γ]) :
    let s := infraredScale D.shell k
    let w := infraredLabelFlavor l.1
    let z := fun γ : Γ => infraredTorusImageEquiv Γ (x - y, γ)
    finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) (l, x) (m, y) =
      ∑' γ, τ w (z γ) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z γ) (m, 0) := by
  intro s w z
  have hi (u : ℤ × ℤ) :
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, u) (m, 0) =
        (((cGram * s) * s ^ (l.2.order + m.2.order) : ℝ) : ℂ)⁻¹ *
          jetKernelOneStepShellPairing
            (jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))) (l, u) (m, 0) := by
    simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_inv_rev]
    ring
  simp_rw [hi]
  unfold finiteVolumeJetBBFUnitPairing
  by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · simp only [jetKernelOneStepShellPairing, ite_eq_left h, sub_zero]
    rw [finiteVolumeJetGaugeShell, sourceRGShellBounds_grid_eq_periodization Γ
      (τ w) (hτ w) D k κ c₁ cΓ g w l.2 m.2 hm hg, infraredTwistedPeriodization_gauge,
      infraredTwistedPeriodization, ← tsum_mul_left]
    apply tsum_congr
    intro γ
    simp only [one_mul, z, w]
    ring
  · simp [h, jetKernelOneStepShellPairing]

/-- On every short lifted displacement, the actual quotient pairing
and the gauged bulk pairing in the same unit Gram coordinates differ
by the reserved exponential. The two derivative powers cancel. -/
theorem sourceRGShellBounds_unitPairing_short_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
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
    sourceRGShellBounds_shortImage_le D κ b cstar hκ hb hcstar
  refine ⟨K, a, hK, ha, ?_⟩
  intro Γ inst P N hN hshape τ hτ k c₁ cΓ cGram hcGram g hm hg hstop l m hdist s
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
    have hh := hshort Γ P N hN hshape (τ w) (hτ w) k c₁ cΓ g hm hg hstop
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

/-- The bulk pairing in the periodic gauge uses the original unit
Gram vectors at the lifted endpoints. Enlarging the common Gram
constant only decreases their norms. -/
theorem sourceRGShellBounds_gaugedBulk_unit_gram
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1) :
    ∃ H : Type, ∃ _ : NormedAddCommGroup H, ∃ _ : InnerProductSpace ℂ H,
      ∃ A B : JetLeg × (ℤ × ℤ) → H,
        let s := infraredScale D.shell k
        (∀ l m, τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m =
          ⟪A l, B m⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
  obtain ⟨S⟩ := hg.1.2
  letI := S.normedGroup
  letI := S.innerSpace
  let s := infraredScale D.shell k
  have hs : 0 < s := S.scale_pos
  let v := (sourceRGShellPairing D g).value
  have hbound (x : JetLeg × (ℤ × ℤ)) :
      Real.sqrt (cΓ * s) * s ^ x.1.2.order ≤ Real.sqrt (cGram * s) * s ^ x.1.2.order :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcost hs.le))
      (pow_nonneg hs.le _)
  obtain ⟨hG, hA, hB⟩ := jetKernelOneStep_unit_gram s cGram hs
    (S.gram_pos.trans_le hcost) v S.left S.right S.gram
    (fun l => (S.left_bound l).trans (hbound l)) (fun m => (S.right_bound m).trans (hbound m))
  let A := jetKernelOneStepUnitVector s cGram S.left
  let B := jetKernelOneStepUnitVector s cGram S.right
  let phase (l : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) l.2
  refine ⟨S.gramSpace, S.normedGroup, S.innerSpace,
    fun l => (starRingEnd ℂ (phase l)) • A l,
    fun m => (phase m)⁻¹ • B m, ?_, ?_, ?_⟩
  · intro l m
    simp only [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    have hunit : jetKernelOneStepUnitPairing s cGram v l m = ⟪A l, B m⟫_ℂ := hG l m
    rw [← hunit]
    by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
    · simp only [phase, ← h.2.2, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
      ring
    · have hz : jetKernelOneStepUnitPairing s cGram v l m = 0 := by
        simp [v, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
          sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, h]
      rw [hz]
      simp
  · intro l
    simpa only [norm_smul, Complex.norm_conj, phase, hτ, one_mul] using hA l
  · intro m
    simpa only [norm_smul, norm_inv, phase, hτ, inv_one, one_mul] using hB m

end TiltedIsing.Impl.RG
