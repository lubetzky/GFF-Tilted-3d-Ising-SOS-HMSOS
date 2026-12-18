-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPinnedMass
import TiltedIsing.Impl.RG.UVOrderedExteriorReadout
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic

/-! # Geometric physical coefficient majorants at fixed period -/

public section

open scoped ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem enorm_wordSign_of_injective {f d : ℕ}
    (q : Fin f → Fin (4*d)) (hq : Function.Injective q) :
    let S := Finset.univ.image q
    ‖(basis d).repr ((List.ofFn fun i => gen (q i)).prod) S‖ₑ = 1 := by
  classical
  intro S
  have hcard : S.card = f := by
    simp [S, Finset.card_image_of_injective _ hq]
  let e : Fin f ≃ S := Equiv.ofBijective
    (fun i => ⟨q i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hq (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin f) := e.trans (S.orderIsoOfFin hcard).symm.toEquiv
  have hσ (i : Fin f) : q i = S.orderEmbOfFin hcard (σ i) := by
    change (e i).val = ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm (e i))).val
    rw [OrderIso.apply_symm_apply]
  rw [packet9UV_physicalWordSign_eq_perm S hcard σ q hσ]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

private theorem geometric_of_jointWeight {a b γ C B x : ℝ≥0∞} {f m r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ)
    (h : γ^r * b^m * a^f * x ≤ B^(m+r) * C) :
    let w := min 1 (min a (min b γ))
    x ≤ (C * w⁻¹^f) * (B * w⁻¹)^(m+r) := by
  intro w
  have hw : 0 < w := lt_min zero_lt_one (lt_min ha (lt_min hb hγ))
  have hwtop : w ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (min_le_left _ _)
  have hwa : w ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hwb : w ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwγ : w ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hWeighted : w^(f+(m+r)) * x ≤ B^(m+r)*C := by
    apply le_trans ?_ h
    rw [pow_add, pow_add]
    calc
      _ = w^r * w^m * w^f * x := by ac_rfl
      _ ≤ _ := by gcongr
  have hCancel := mul_le_mul' (le_refl (w^(f+(m+r)))⁻¹) hWeighted
  rw [ENNReal.inv_mul_cancel_left (pow_ne_zero _ hw.ne')
    (ENNReal.pow_ne_top hwtop)] at hCancel
  refine hCancel.trans_eq ?_
  rw [ENNReal.inv_pow, pow_add, mul_pow]
  ring

/-- At a fixed admissible period the actual physical retained Taylor
coordinate has a geometric majorant in the number of coupling and
source slots. The bound is uniform in the upper cutoff and the
independently chosen transfer labels. -/
theorem packet9UV_physicalTaylor_geometric_bound
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hs : 0 < packet7InitialRadius D / 2) [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L) (ε : ℝ)
    (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    {d : ℕ} (u : Finset (Fin (2*d))) (hu : Even u.card) (hf : 2 ≤ u.card) :
    let c := packet7InitialRadius D
    let s := c / 2
    let T := s*L
    let P := packet7C3Parameters D
    ∃ C ≥ (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation) (M : ℕ), 1 ≤ M →
      c ≤ gmt20NativeUVRadius ((M : ℤ)+k+1) →
      (∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff T top M n) →
      ∀ (m r : ℕ) [Nonempty (Fin (r+m))],
      ∀ (v : Fin u.card → IRPair c L × Bool), Function.Injective v →
      ∀ (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
        let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
        let S := Finset.univ.image fun i => phiIdx ((irEquiv c L) (v i).1) (v i).2
        let raw g t := coordV2 S (gmt20NativeRestrictModes c c L
          (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L ((M : ℤ)+k+1) t))
        ‖taylorV2 r raw‖ ≤ C * A^(m+r) := by
  intro c s T P
  let F : ℂ := Real.sqrt (s^3 * P.sqrtDisc)
  let B := max ‖((P.discriminant : ℂ)⁻¹)‖ₑ ‖(s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)‖ₑ
  obtain ⟨a, ha, b, hb, γ, hγ, C, hC, hBound⟩ :=
    packet9UV_signedTaylor_weighted_bound D hL hs hT₁ ε hε hsmall
  let w₀ := min 1 (min a (min b γ))
  let K := ‖F / (T : ℂ)^2‖ₑ^u.card * (2 * ‖(u.card.factorial : ℂ) * (T : ℂ)^2‖ₑ * C)
  let A := max 1 (B * w₀⁻¹)
  have hw : 0 < w₀ := lt_min zero_lt_one (lt_min ha (lt_min hb hγ))
  have hK : K ≠ ⊤ := by dsimp [K]; finiteness
  have hA : A ≠ ⊤ := by
    have hB : B ≠ ⊤ := by dsimp [B]; finiteness
    exact (max_lt_iff.mpr ⟨by simp,
      (ENNReal.mul_ne_top hB (ENNReal.inv_ne_top.mpr hw.ne')).lt_top⟩).ne
  have hBig : 0 < A.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (le_max_left _ _)).ne' hA
  have hCK : K*w₀⁻¹^u.card ≠ ⊤ :=
    ENNReal.mul_ne_top hK (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hw.ne'))
  refine ⟨(K*w₀⁻¹^u.card).toReal, ENNReal.toReal_nonneg, A.toReal, hBig, ?_⟩
  intro k hk top M hM hN htop m r _ v hv w n J S raw
  let q (i : Fin u.card) := phiIdx ((irEquiv c L) (v i).1) (v i).2
  have hq : Function.Injective q := by
    intro i j h
    obtain ⟨h₁, h₂⟩ := phiIdx_inj.mp h
    exact hv (Prod.ext ((irEquiv c L).injective h₁) h₂)
  have h := hBound k hk top M hM hN htop d m r u hu hf v hv w n
  let sign := (basis _).repr ((List.ofFn fun i => gen (q i)).prod) S
  change γ^r*b^m*a^u.card*‖sign*taylorV2 r raw‖ₑ ≤ B^(m+r)*K at h
  have hSign : ‖sign‖ₑ = 1 := enorm_wordSign_of_injective q hq
  rw [enorm_mul, hSign, one_mul] at h
  have h' : ‖taylorV2 r raw‖ₑ ≤ (K*w₀⁻¹^u.card) * A^(m+r) := by
    refine (geometric_of_jointWeight ha hb hγ h).trans ?_
    gcongr
    exact le_max_right _ _
  have hf := ENNReal.toReal_le_toReal (a := ‖taylorV2 r raw‖ₑ)
    (b := (K*w₀⁻¹^u.card) * A^(m+r)) (by finiteness)
    (ENNReal.mul_ne_top hCK (ENNReal.pow_ne_top hA))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] using hf.mpr h'

end TiltedIsing.Impl.RG.Weak51
