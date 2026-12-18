-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
import Mathlib.Tactic

/-! # Momentum and boundary characters in the quotient shell -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Removing the Fermi phase shifts the period character separately
in each flavour. The physical boundary character is common. -/
noncomputable def finiteVolumeBBFFlavorTwist
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) :
    AddChar (ℤ × ℤ) ℂ :=
  finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) * θ

/-- The shifted flavour momentum plus its Fermi point is on the
original physical grid. This equality is on the integer lattice, so
Brillouin representatives of the shifted momenta are immaterial. -/
theorem finiteVolumeBBFGrid_physical_planeWave
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (w : Fin 2) (χ : AddChar Q[Γ] ℂ) (x : ℤ × ℤ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (w, χ)
    Complex.exp (Complex.I * (momentumPairing (p w + q) (x.1, x.2) : ℂ)) =
      (θ x)⁻¹ * χ (x : Q[Γ]) := by
  intro q
  let τ := finiteVolumeBBFFlavorTwist p θ
  have hτ (y : ℤ × ℤ) : ‖τ w y‖ = 1 := by
    rw [show τ w y = finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) y * θ y from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hp : finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x =
      Complex.exp (Complex.I * (momentumPairing (p w) (x.1, x.2) : ℂ)) := by
    change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
      momentumPairing (p w) (rgIntegerDisplacement x) : ℝ) : ℂ)) = _
    have hs : jetLabelSign (jetBlackLabel w) = 1 := by simp [jetLabelSign, jetBlackLabel]
    rw [hs, one_mul]
    rfl
  have hsplit : momentumPairing (p w + q) (x.1, x.2) =
      momentumPairing (p w) (x.1, x.2) + momentumPairing q (x.1, x.2) := by
    simp only [momentumPairing, Prod.fst_add, Prod.snd_add]
    ring
  rw [hsplit, Complex.ofReal_add, mul_add, Complex.exp_add, ← hp]
  change _ * Complex.exp (Complex.I * (momentumPairing
    (infraredCharacterMomentum (infraredShiftedCharacter Γ (τ w) χ)) (x.1, x.2) : ℂ)) = _
  rw [infraredShiftedCharacter_planeWave Γ (τ w) hτ]
  let f := finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w)
  change f x * ((f x * θ x)⁻¹ * χ (x : Q[Γ])) = _
  have hn := (f.val_isUnit x).ne_zero
  rw [mul_inv_rev, ← mul_assoc, mul_left_comm (f x), mul_inv_cancel₀ hn, mul_one]

/-- A lattice plane wave is trivial precisely at the reciprocal
momenta used by the source's exterior polynomial. -/
theorem finiteVolumeBBFGrid_reciprocal_iff
    (k : ℝ × ℝ) :
    InfraredReciprocalMomentum k ↔
      ∀ x : ℤ × ℤ, Complex.exp (Complex.I * (momentumPairing k (x.1, x.2) : ℂ)) = 1 := by
  constructor
  · intro h x
    exact infraredReciprocal_character_eq_one h x
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (h (1, 0))
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h (0, 1))
    refine ⟨m, n, Prod.ext ?_ ?_⟩
    · have hmi := congrArg Complex.im hm
      simp [momentumPairing, Complex.mul_im] at hmi
      linarith
    · have hni := congrArg Complex.im hn
      simp [momentumPairing, Complex.mul_im] at hni
      linarith

/-- For a balanced vertex, the common boundary twist cancels in its
total physical momentum. Thus the quotient-character projection is
exactly the momentum-conservation test in the finite exterior
polynomial, even for mixed flavour vertices. -/
theorem finiteVolumeBBFGrid_product_eq_one_iff
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {n : ℕ} (α : Fin n → Fin 4) (χ : Fin n → AddChar Q[Γ] ℂ)
    (hbal : InfraredBalancedLabels α) :
    let q i := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ)
      (infraredLabelFlavor (α i), χ i)
    (∏ i, if (α i).val % 2 = 0 then χ i else (χ i)⁻¹) = 1 ↔
      InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) := by
  intro q
  let c (i : Fin n) := (if (α i).val % 2 = 0 then χ i else (χ i)⁻¹)
  let t (i : Fin n) : AddChar (ℤ × ℤ) ℂ :=
    if (α i).val % 2 = 0 then θ⁻¹ else θ
  have ht (x : ℤ × ℤ) : (∏ i, t i x) = 1 := by
    have hfilter : (Finset.univ.filter fun i : Fin n => ¬ (α i).val % 2 = 0) =
        Finset.univ.filter fun i : Fin n => (α i).val % 2 = 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hh : (∏ i, t i x) =
        (θ x)⁻¹ ^ (Finset.univ.filter fun i : Fin n => (α i).val % 2 = 0).card *
          (θ x) ^ (Finset.univ.filter fun i : Fin n => (α i).val % 2 = 1).card := by
      have hval (i : Fin n) : t i x =
          (if (α i).val % 2 = 0 then (θ x)⁻¹ else θ x) := by
        by_cases hi : (α i).val % 2 = 0 <;> simp only [t, hi, ite_true, ite_false,
          AddChar.inv_apply']
      simp_rw [hval]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hfilter]
    rw [hh, show (Finset.univ.filter fun i : Fin n => (α i).val % 2 = 0).card =
      (Finset.univ.filter fun i : Fin n => (α i).val % 2 = 1).card from hbal,
      ← mul_pow, inv_mul_cancel₀ (θ.val_isUnit x).ne_zero, one_pow]
  have hleg (i : Fin n) (x : ℤ × ℤ) :
      Complex.exp (Complex.I * (momentumPairing (infraredPhysicalMomenta p α q i)
        (x.1, x.2) : ℂ)) = t i x * c i (x : Q[Γ]) := by
    have h := finiteVolumeBBFGrid_physical_planeWave Γ p θ hθ (infraredLabelFlavor (α i))
      (χ i) x
    change Complex.exp (Complex.I * (momentumPairing
      (p (infraredLabelFlavor (α i)) + q i) (x.1, x.2) : ℂ)) = _ at h
    by_cases hi : (α i).val % 2 = 0
    · simpa only [t, c, infraredPhysicalMomenta, infraredSignedMomentum, hi, ite_true,
        AddChar.inv_apply'] using h
    · rw [show infraredPhysicalMomenta p α q i =
        -(p (infraredLabelFlavor (α i)) + q i) by
          simp only [infraredPhysicalMomenta, infraredSignedMomentum, hi, ite_false]]
      rw [show momentumPairing (-(p (infraredLabelFlavor (α i)) + q i)) (x.1, x.2) =
          - momentumPairing (p (infraredLabelFlavor (α i)) + q i) (x.1, x.2) by
        simp [momentumPairing]; ring]
      simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg, h, mul_inv_rev, inv_inv,
        t, c, hi, ite_false, AddChar.inv_apply']
      exact mul_comm _ _
  have hphys (x : ℤ × ℤ) : Complex.exp (Complex.I * (momentumPairing
      (∑ i, infraredPhysicalMomenta p α q i) (x.1, x.2) : ℂ)) =
        (∏ i, c i) (x : Q[Γ]) := by
    have hsum : momentumPairing (∑ i, infraredPhysicalMomenta p α q i) (x.1, x.2) =
        ∑ i, momentumPairing (infraredPhysicalMomenta p α q i) (x.1, x.2) := by
      simp only [momentumPairing, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hsum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    simp only [hleg, AddChar.prod_apply, Finset.prod_mul_distrib, ht, one_mul]
  change (∏ i, c i) = 1 ↔ _
  rw [finiteVolumeBBFGrid_reciprocal_iff]
  simp_rw [hphys]
  constructor
  · intro h x
    rw [h, AddChar.one_apply]
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact h y

/-- The charged quotient character uses the black row convention and
the inverse character for a white column. -/
noncomputable def finiteVolumeBBFCharge
    {Γ : AddSubgroup (ℤ × ℤ)} (α : Fin 4) (χ : AddChar Q[Γ] ℂ) : AddChar Q[Γ] ℂ :=
  if α.val % 2 = 0 then χ else χ⁻¹

/-- The unit modulus change of gauge of an external leg, independent of
its Fourier mode. It converts the twisted-lift phase in a relative row
to the ordinary charged quotient character. -/
noncomputable def finiteVolumeBBFLegGauge
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (α : Fin 4) (x : Q[Γ]) : ℂ :=
  let z := infraredTorusImageEquiv Γ (x, 0)
  if α.val % 2 = 0 then (τ (infraredLabelFlavor α) z)⁻¹
  else τ (infraredLabelFlavor α) z

/-- The phase in the actual finite row readout is the product of the
quotient Fourier test and this mode-independent unit factor. -/
theorem finiteVolumeBBFCharge_mul_gauge_eq_lift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (α : Fin 4) (χ : AddChar Q[Γ] ℂ) (x : Q[Γ]) :
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor α, χ)
    finiteVolumeJetChargeCharacter α q (infraredTorusImageEquiv Γ (x, 0)) =
      finiteVolumeBBFLegGauge Γ τ α x * finiteVolumeBBFCharge α χ x := by
  intro q
  let z := infraredTorusImageEquiv Γ (x, 0)
  have hw := infraredShiftedCharacter_planeWave Γ (τ (infraredLabelFlavor α))
    (hτ _) χ z
  change Complex.exp (Complex.I * (momentumPairing q (z.1, z.2) : ℂ)) =
    (τ (infraredLabelFlavor α) z)⁻¹ * χ (z : Q[Γ]) at hw
  rw [show (z : Q[Γ]) = x from infraredTorusImageEquiv_quotient Γ x 0] at hw
  change Complex.exp (Complex.I * ((jetLabelSign α *
    momentumPairing q (z.1, z.2) : ℝ) : ℂ)) = _
  by_cases h : α.val % 2 = 0
  · simpa only [jetLabelSign, finiteVolumeBBFLegGauge, finiteVolumeBBFCharge,
      h, ite_true, one_mul] using hw
  · simp only [jetLabelSign, finiteVolumeBBFLegGauge, finiteVolumeBBFCharge,
      h, ite_false, neg_mul, one_mul, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
      hw, mul_inv_rev, inv_inv, AddChar.inv_apply']
    exact mul_comm _ _

/-- Gauging the coefficient of each nonroot field preserves the norm
of the anchored row. -/
theorem finiteVolumeBBFLegGauge_norm
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1) (α : Fin 4) (x : Q[Γ]) :
    ‖finiteVolumeBBFLegGauge Γ τ α x‖ = 1 := by
  unfold finiteVolumeBBFLegGauge
  split_ifs <;> simp [hτ]

/-- The ordered finite-volume symbol is now written using ordinary
quotient Fourier tests. The attached gauge phases belong entirely to
the input row, including all derivative orders. -/
theorem finiteVolumeJetRowSymbol_eq_gauged
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (K : FiniteVolumeJetRows Γ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (χ : Fin (n + 2) → AddChar Q[Γ] ℂ) :
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
    finiteVolumeJetRowSymbol Γ K n α q =
      ∑ m : Fin (n + 2) → JetMultiIndex,
        (∑ x : Fin (n + 1) → Q[Γ],
          (K n (fun i => (α i, m i)) x * ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j)) *
            ∏ j, finiteVolumeBBFCharge (α j.succ) (χ j.succ) (x j)) *
        jetWordMultiplier α m q := by
  intro q
  unfold finiteVolumeJetRowSymbol
  apply Finset.sum_congr rfl
  intro m _
  rw [tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hphase (j : Fin (n + 1)) :
      finiteVolumeJetChargeCharacter (α j.succ) (q j.succ)
        (infraredTorusImageEquiv Γ (x j, 0)) =
      finiteVolumeBBFLegGauge Γ τ (α j.succ) (x j) *
        finiteVolumeBBFCharge (α j.succ) (χ j.succ) (x j) :=
    finiteVolumeBBFCharge_mul_gauge_eq_lift Γ τ hτ (α j.succ) (χ j.succ) (x j)
  simp_rw [hphase]
  rw [Finset.prod_mul_distrib, mul_assoc]

end TiltedIsing.Impl.RG
