-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAnchorMass
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarriedPositions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Separate point and integrated costs on the measured contraction tree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

private theorem sampledMixed_anchorBudget_rescale
    {a p i F M : ℝ} (hp : 0 < p) (hi : 0 < i) {r k : ℕ} (hk : k ≤ r)
    (h : (a * (p / i)) ^ r * F ≤ M * (p ^ r * (a * (p / i)) ^ k)) :
    a ^ r * F ≤ M * ((p ^ k * i ^ (r - k)) * a ^ k) := by
  let t := p / i
  have ht : 0 < t := div_pos hp hi
  have hpt : p = t * i := (div_mul_cancel₀ p hi.ne').symm
  have hsum : k + (r - k) = r := Nat.add_sub_of_le hk
  have hpow : i ^ r = i ^ k * i ^ (r - k) := by
    rw [← pow_add, hsum]
  have hpb : p ^ k = t ^ k * i ^ k := by
    conv_lhs => rw [hpt, mul_pow]
  apply (mul_le_mul_iff_right₀ (pow_pos ht r)).mp
  calc
    _ = (a * t) ^ r * F := by rw [mul_pow]; ring
    _ ≤ M * (p ^ r * (a * t) ^ k) := h
    _ = _ := by
      rw [show p ^ r = t ^ r * i ^ r by conv_lhs => rw [hpt, mul_pow]]
      rw [mul_pow, hpow, hpb]
      ring

/-- In the pinned position sum, each additional pinned child uses a
point cost while the other tree edges use their integrated costs.
The normalized area still contributes one power of (s^2) per extra
pin. This lets the wide marked point reserve be used at its own
Gram normalization (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceAnchorMass_le_of_separateLineBudgets
    {V X : Type*} [Fintype V] [AddCommGroup X] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty)
    (head tail : G.edgeSet → V) (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → X → ℝ) {s P I : ℝ} (hs : 0 < s) (hP : 0 < P) (hI : 0 < I)
    (hline : ∀ e d, 0 ≤ line e d) (hpoint : ∀ e d, line e d ≤ P)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, s ^ 2 * (∑' d, line e d) ≤ I)
    (profile : pins → X → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let r := Fintype.card V - 1
    let k := pins.card - 1
    let f (x : V → X) := (∏ v : pins, profile v (x v.val)) *
      ∏ e, line e (x (head e) - x (tail e))
    Summable f ∧ (s ^ 2) ^ r * (∑' x, f x) ≤
      (∏ v : pins, ∑' a, profile v a) * ((P ^ k * I ^ (r - k)) * (s ^ 2) ^ k) := by
  intro r k f
  let t := P / I
  have ht : 0 < t := div_pos hP hI
  let σ := s * Real.sqrt t
  have hσ : 0 < σ := mul_pos hs (Real.sqrt_pos.mpr ht)
  have hσ₂ : σ ^ 2 = s ^ 2 * t := by
    rw [show σ = s * Real.sqrt t from rfl, mul_pow, Real.sq_sqrt ht.le]
  have hmass' (e : G.edgeSet) : σ ^ 2 * (∑' d, line e d) ≤ P := by
    calc
      _ = t * (s ^ 2 * ∑' d, line e d) := by rw [hσ₂]; ring
      _ ≤ t * I := mul_le_mul_of_nonneg_left (hmass e) ht.le
      _ = P := div_mul_cancel₀ P hI.ne'
  obtain ⟨hf, hfBound⟩ := hmsosSampledShell_sourceAnchorMass_le G hG pins hpins head tail hends
    line hσ hP.le hline hpoint hsum hmass' profile hprofile₀ hprofile
  refine ⟨hf, ?_⟩
  have hk : k ≤ r := Nat.sub_le_sub_right (Finset.card_le_univ pins) 1
  rw [hσ₂] at hfBound
  exact sampledMixed_anchorBudget_rescale hP hI hk hfBound

private theorem sampledMixed_spatialExponent_scale_eq
    (κ s σ d : ℝ) (hs : 0 ≤ s) (hσ : 0 < σ) :
    (κ * (Real.sqrt s / Real.sqrt σ)) * Real.sqrt (σ * d) = κ * Real.sqrt (s * d) := by
  rw [Real.sqrt_mul hσ.le, Real.sqrt_mul hs, mul_assoc κ, ← mul_assoc (Real.sqrt s / _),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hσ).ne']

/-- In the measured carried channel, the extra pinned children use the
point bound, while the ordinary children use the integrated line bound.
The output weight, the measured pairing, and the Wick signs are those of
the same history at its original physical scale (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_carriedChannel_anchorMass_le_of_separateLineBudgets
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {κ s P I : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hP : 0 < P) (hI : 0 < I)
    (J : JetLeg × ((ℤ × ℤ) ⧸ Γ) → JetLeg × ((ℤ × ℤ) ⧸ Γ) → ℂ)
    (htranslate : ∀ l m, J l m = J (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × ((ℤ × ℤ) ⧸ Γ) → H) (hJ : ∀ l m, J l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hpoint : ∀ l m t, ‖J (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ P)
    (hmass : ∀ l m, s ^ 2 *
      (∑ t, ‖J (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ I)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → (ℤ × ℤ) ⧸ Γ)
    (profile : pins → (ℤ × ℤ) ⧸ Γ → ℝ) (hprofile : ∀ v x, 0 ≤ profile v x)
    (coeff : (Fin (r + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ) (ordinary : ℝ) (hordinary : 0 ≤ ordinary) :
    let X := Fin (r + 1) → (ℤ × ℤ) ⧸ Γ
    let z (x : X) (j : Fin (q + q + n)) := (α j, x (a.owner j) + y j)
    let child (x : X) (i : Fin (r + 1)) := fun j => (z x ((a.words i).get j)).2
    (∀ x, ‖coeff x‖ * (∏ i, finiteVolumeJetBBFPositionWeight Γ κ s (child x i)) ≤
      ordinary * ∏ v : pins, profile v (x v.val)) →
    let C (x : X) := jetKernelOneStepCovariance J (fun j => z x (Fin.castAdd n j))
    let out (x : X) (i : Fin n) := (z x (Fin.natAdd (q + q) i)).2
    let k := pins.card - 1
    (s ^ 2) ^ r * (∑ x, finiteVolumeJetBBFPositionWeight Γ κ s (out x) *
        ‖coeff x * renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖) ≤
      (ordinary * ∏ v : pins, ∑ t, profile v t) *
        ((P ^ k * I ^ (r - k)) * (s ^ 2) ^ k) := by
  intro X z child hcoeff C out k
  let t := P / I
  have ht : 0 < t := div_pos hP hI
  let σ := s * Real.sqrt t
  have hσ : 0 < σ := mul_pos hs (Real.sqrt_pos.mpr ht)
  let κ' := κ * (Real.sqrt s / Real.sqrt σ)
  have hκ' : 0 ≤ κ' := mul_nonneg hκ (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hσ₂ : σ ^ 2 = s ^ 2 * t := by
    rw [show σ = s * Real.sqrt t from rfl, mul_pow, Real.sq_sqrt ht.le]
  have hPosition {l : ℕ} (x : Fin l → (ℤ × ℤ) ⧸ Γ) :
      finiteVolumeJetBBFPositionWeight Γ κ' σ x = finiteVolumeJetBBFPositionWeight Γ κ s x :=
    congrArg Real.exp (sampledMixed_spatialExponent_scale_eq κ s σ _ hs.le hσ)
  have hLine (x : (ℤ × ℤ) ⧸ Γ) :
      finiteVolumeJetBBFLineWeight Γ κ' σ x = finiteVolumeJetBBFLineWeight Γ κ s x :=
    congrArg Real.exp (sampledMixed_spatialExponent_scale_eq κ s σ _ hs.le hσ)
  have hmass' (l m : JetLeg) : σ ^ 2 *
      (∑ x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ' σ x) ≤ P := by
    simp_rw [hσ₂, hLine]
    rw [mul_comm (s ^ 2) t, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hmass l m) ht.le).trans_eq (div_mul_cancel₀ P hI.ne')
  have hBound := hmsosSampledShell_carriedChannel_anchorMass_le Γ hκ' hσ hP.le J htranslate A B hJ hA hB
    (fun l m x => (congrArg (‖J (l, x) (m, 0)‖ * ·) (hLine x)).le.trans (hpoint l m x))
    hmass' a h pins root hroot α y profile hprofile coeff ordinary hordinary
    (fun x => by simp only [hPosition]; exact hcoeff x)
  have hk : k ≤ r := by
    have hp : pins.card ≤ r + 1 := (Finset.card_le_univ pins).trans_eq (Fintype.card_fin _)
    exact Nat.sub_le_of_le_add hp
  simp only [hPosition, hσ₂] at hBound
  exact sampledMixed_anchorBudget_rescale hP hI hk hBound

/-- Put the two tree-line costs into the complete child masses. Each
ordinary child cancels one spatial area denominator in the measured
history, and every extra marked child contributes its own point cost.
The result leaves just one outside inverse point cost for the root
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_carriedProfile_budget_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (pins : Finset V) (hpins : pins.Nonempty)
    (a P I : ℝ) (hP : P ≠ 0) (ordinary marked : V → ℝ) :
    let r := Fintype.card V - 1
    let k := pins.card - 1
    ((P ^ k * I ^ (r - k)) * a ^ k) *
        ((∏ i ∈ pinsᶜ, a * ordinary i) * ∏ i ∈ pins, marked i) =
      a ^ r / P * ((∏ i ∈ pins, P * marked i) * ∏ i ∈ pinsᶜ, I * ordinary i) := by
  intro r k
  have hp : k + 1 = pins.card := Nat.sub_add_cancel (Finset.card_pos.mpr hpins)
  have hc : pinsᶜ.card + pins.card = Fintype.card V := by
    rw [add_comm, Finset.card_add_card_compl]
  have hk : k + pinsᶜ.card = r := by omega
  have hDiff : r - k = pinsᶜ.card := by omega
  have hArea : a ^ k * a ^ pinsᶜ.card = a ^ r := by rw [← pow_add, hk]
  have hPoint : P ^ pins.card = P ^ k * P := by rw [← pow_succ, hp]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hDiff, hPoint]
  calc
    _ = (a ^ k * a ^ pinsᶜ.card) *
        ((P ^ k * ∏ i ∈ pins, marked i) * (I ^ pinsᶜ.card * ∏ i ∈ pinsᶜ, ordinary i)) := by ring
    _ = _ := by
      rw [hArea]
      field_simp [hP]

end TiltedIsing.Impl.Transfer

end
