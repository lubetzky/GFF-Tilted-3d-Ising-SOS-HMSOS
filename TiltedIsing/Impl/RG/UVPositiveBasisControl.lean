-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectedBasisTaylor
public import TiltedIsing.Impl.RG.UVPhysicalPlaneWaveLimit
public import TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import all TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic

/-! # Actual positive-field basis coefficients on the fixed-period UV disc -/

public section

open Filter Topology
open scoped ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- Coupling direction followed by the independent source directions. -/
@[expose] noncomputable def packet9UV_jointBasis (m : ℕ) :
    Module.Basis (Unit ⊕ Fin m) ℂ (ℂ × (Fin m → ℂ)) :=
  (Module.Basis.singleton Unit ℂ).prod (Pi.basisFun ℂ (Fin m))

private theorem fracFactorial_norm_le_one (q r : ℕ) :
    ‖((r.factorial : ℂ)*(q.factorial : ℂ)/(Nat.factorial (q+r) : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    (by simpa only [Nat.add_comm] using Nat.factorial_mul_factorial_dvd_factorial_add r q)

/-- On the selected UV band, the actual polarized positive-field
coefficients have a uniform exponential bound in joint degree and
converge on every basis word. The profile list here consists of
labelled plane waves, with repeated uses of any label allowed. -/
theorem packet9UV_positiveBasisControl_of_selectedBand
    {m d : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (htop : ∀ M : ℕ, ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (hN : ∀ᶠ M : ℕ in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius ((M : ℤ)+k+1))
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ)
    (u : Finset (Fin (2*d))) (hu : Even u.card) (hf : 2 ≤ u.card)
    (v : Fin u.card → IRPair (packet7InitialRadius D) L × Bool) (hv : Function.Injective v) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let S := Finset.univ.image fun i => phiIdx ((irEquiv c L) (v i).1) (v i).2
    ∃ p : ℕ → FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
      (∀ M l z, p M l (fun _ => z) = (basis _).coord S
        (gmt20NativeRestrictModes (gmt20NativeUVRadius ((M : ℤ)+k+1)) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L ((M : ℤ)+k+1))
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L ((M : ℤ)+k+1) +
              gmt20SignedUVSourceTerm P packet7C3UVProfile L ((M : ℤ)+k+1) J z.2)) l))) ∧
      (∃ C ≥ (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ M : ℕ in atTop,
        ∀ l (i : Fin l → Unit ⊕ Fin m), ‖p M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^l) ∧
      ∀ l (i : Fin l → Unit ⊕ Fin m), ∃ z : ℂ,
        Tendsto (fun M => p M l (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z) := by
  classical
  intro c P J S
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  have hp (M : ℕ) := packet9UV_exists_projectedSeries_with_labelledCumulant D L (N M) J S
  let p (M : ℕ) := (hp M).choose
  have hDiag (M : ℕ) := (hp M).choose_spec.1
  have hSym (M : ℕ) := (hp M).choose_spec.2.1
  have hWord (M : ℕ) := (hp M).choose_spec.2.2
  let ix (i : Fin u.card) := phiIdx ((irEquiv c L) (v i).1) (v i).2
  have hS : S.Nonempty := ⟨ix ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hix : Function.Injective ix := by
    intro i j hij
    obtain ⟨ha, hb⟩ := phiIdx_inj.mp hij
    exact hv (Prod.ext ((irEquiv c L).injective ha) hb)
  let sign := (basis _).repr ((List.ofFn fun i => gen (ix i)).prod) S
  have hSign : sign ≠ 0 := by
    intro hz
    have h := enorm_wordSign_of_injective ix hix
    change ‖sign‖ₑ = 1 at h
    simp [hz] at h
  let word (q r : ℕ) (a : Fin q → Fin m) (i : Fin (q+r)) : ℂ × (Fin m → ℂ) :=
    if hi : i.val < r then (1, 0) else (0, Pi.single (a ⟨i.val-r, by omega⟩) 1)
  let raw (q : ℕ) (a : Fin q → Fin m) (M : ℕ) g t := coordV2 S
    (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g (J ∘ a) L (N M) t))
  let frac (q r : ℕ) : ℂ := (r.factorial : ℂ)*(q.factorial : ℂ)/(Nat.factorial (q+r) : ℂ)
  have hRead (M : ℕ) (hM : c ≤ gmt20NativeUVRadius (N M)) (q r : ℕ) (a : Fin q → Fin m) :
      p M (q+r) (word q r a) = frac q r * taylorV2 r (raw q a M) := by
    rw [hWord M q r a]
    rw [packet9UV_physicalTaylor_eq_nativeCumulant D hL (N M) hM (J ∘ a) r hS]
    let V : ℂ := (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius (N M)) c L
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal
        (gmt20NativeUVCovariance P packet7C3UVProfile c L (N M))) fun i : Fin (q+r) =>
          splitAlg (substitute (if hi : i.val < r then
            gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L (N M)
            else gmt20NativeProfileInsertion P packet7C3UVProfile L (N M)
              ((J ∘ a) ⟨i.val-r, by omega⟩))))))
    change (Nat.factorial (q+r) : ℂ)⁻¹ * V =
      frac q r * (((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * V)
    dsimp [frac]
    field_simp [show (r.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r,
      show (q.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero q,
      show (Nat.factorial (q+r) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (q+r)]
  have hOrder {l : ℕ} (i : Fin l → Unit ⊕ Fin m) :
      ∃ (q r : ℕ) (h : q+r = l) (a : Fin q → Fin m),
        ∀ M, p M l (packet9UV_jointBasis m ∘ i) =
          p M l (word q r a ∘ (finCongr h).symm) := by
    obtain ⟨q, r, e, a, he⟩ := packet9UV_reorder_jointBasisWord i
    have hl : q+r = l := by simpa using Fintype.card_congr e
    subst l
    refine ⟨q, r, rfl, a, fun M => ?_⟩
    rw [← hSym M (q+r) _ e]
    congr 1
    funext j
    simp only [Function.comp_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, he]
    by_cases hj : j.val < r <;>
      simp [packet9UV_jointBasis, word, hj, Module.Basis.prod_apply, Pi.basisFun_apply]
  have hZero (M : ℕ) (i : Fin 0 → Unit ⊕ Fin m) :
      p M 0 (packet9UV_jointBasis m ∘ i) = 0 := by
    rw [Subsingleton.elim (packet9UV_jointBasis m ∘ i)
      (fun _ : Fin 0 => (0 : ℂ × (Fin m → ℂ))), hDiag]
    simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  obtain ⟨C, hC, A, hA, hb⟩ :=
    packet9UV_physicalTaylor_geometric_bound D hL hs hT₁ ε hε hsmall u hu hf
  refine ⟨p, hDiag, ⟨C, hC, A, hA, ?_⟩, ?_⟩
  · filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with M hMN hM l i
    obtain ⟨q, r, hl, a, ha⟩ := hOrder i
    subst l
    by_cases hqr : q+r = 0
    · obtain ⟨rfl, rfl⟩ : q = 0 ∧ r = 0 := by omega
      simpa only [hZero, norm_zero, Nat.zero_add, pow_zero, mul_one] using hC
    · let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
      have h := hb k hk top M hM hMN (htop M) q r v hv (w ∘ a) (n ∘ a)
      change ‖taylorV2 r (raw q a M)‖ ≤ _ at h
      rw [ha M]
      change ‖p M (q+r) (word q r a)‖ ≤ _
      rw [hRead M hMN q r a, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fracFactorial_norm_le_one q r) (norm_nonneg _)).trans
        (by rwa [one_mul])
  · intro l i
    obtain ⟨q, r, hl, a, ha⟩ := hOrder i
    subst l
    by_cases hqr : q+r = 0
    · have hzero : q = 0 ∧ r = 0 := by omega
      obtain ⟨rfl, rfl⟩ := hzero
      exact ⟨0, tendsto_const_nhds.congr (fun M => (hZero M i).symm)⟩
    · let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨z, hz⟩ := packet9UV_signedTaylor_tendsto_of_selectedTopCarrier D hL k hs hk hT₁
        top htop ε hε hsmall (w ∘ a) (n ∘ a) r u hu hf v hv
      change Tendsto (fun M => sign * taylorV2 r (raw q a M)) atTop (𝓝 z) at hz
      have hr : Tendsto (fun M => taylorV2 r (raw q a M)) atTop (𝓝 (sign⁻¹*z)) :=
        (hz.const_mul sign⁻¹).congr fun M => by rw [← mul_assoc, inv_mul_cancel₀ hSign, one_mul]
      refine ⟨frac q r * (sign⁻¹*z), (hr.const_mul (frac q r)).congr' ?_⟩
      filter_upwards [hN] with M h
      rw [ha M]
      change _ = p M (q+r) (word q r a)
      exact (hRead M h q r a).symm

end TiltedIsing.Impl.RG.Weak51
