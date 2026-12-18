-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfilePositiveTaylorCompact
public import TiltedIsing.Impl.RG.UVProjectedBasisTaylor
public import TiltedIsing.Impl.RG.UVPositiveBasisControl
import all TiltedIsing.Impl.RG.UVPositiveBasisControl
import TiltedIsing.Impl.RG.UVProfileFourierGeometric
import TiltedIsing.Impl.RG.UVPhysicalTaylor
import Mathlib.Tactic

/-! # Rescaled positive-field basis words for unrestricted Schwartz profiles -/

public section

open Filter Set Topology
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- Rescaling the source coordinates by their Fourier mass gives a positive-field
basis majorant whose exponential rate remains the chart's coupling rate. -/
theorem packet9UV_positiveBasisControl_of_schwartz_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ A > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    ∃ n₀ : ℤ, ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
    ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ),
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      let F := packet9BareProfileFourier J cal
      ∃ δ > (0 : ℝ), δ ≤ 1 ∧
      ∀ {d : ℕ} (u : Finset (Fin (2*d))), Even u.card → 2 ≤ u.card →
      ∃ C ≥ (0 : ℝ), ∀ (v : Fin u.card → IRPair c L × Bool), Function.Injective v →
      let S := Finset.univ.image fun i => phiIdx ((irEquiv c L) (v i).1) (v i).2
      ∃ p : ℤ → FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
        (∀ N n z, p N n (fun _ => z) = (basis _).coord S
          (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
            (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
              (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
                gmt20SignedUVSourceTerm P packet7C3UVProfile L N F ((δ : ℂ) • z.2))) n))) ∧
        (∀ N, n₀ ≤ N → c ≤ gmt20NativeUVRadius N →
          ∀ n (i : Fin n → Unit ⊕ Fin m), ‖p N n (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^n) ∧
        ∀ n (i : Fin n → Unit ⊕ Fin m), ∃ z : ℂ,
          Tendsto (fun N => p N n (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z) := by
  classical
  obtain ⟨A, hA, hFamily⟩ :=
    packet9UV_profileTaylor_tendsto_and_bound_on_compact hlo hd₀ ε hε hsmall
  refine ⟨A, hA, ?_⟩
  intro D hWidth hDisc
  obtain ⟨n₀, H⟩ := hFamily D hWidth hDisc
  refine ⟨n₀, ?_⟩
  intro L hL hT₁ m J cal c P F
  obtain ⟨B, hB, hMass⟩ := packet9UV_profileTransferWord_mass_le_pow D hL J cal
  let δ := B⁻¹
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hδ : 0 < δ := inv_pos.mpr hBpos
  refine ⟨δ, hδ, inv_le_one_of_one_le₀ hB, ?_⟩
  intro d u hu hf
  obtain ⟨C, hC, hb⟩ := H hL hT₁ u hu hf
  refine ⟨C, hC, ?_⟩
  intro v hv S
  have hp (N : ℤ) := packet9UV_exists_projectedSeries_with_labelledCumulant D L N F S
  let p (N : ℤ) := (hp N).choose
  have hDiag (N : ℤ) := (hp N).choose_spec.1
  have hSym (N : ℤ) := (hp N).choose_spec.2.1
  have hWord (N : ℤ) := (hp N).choose_spec.2.2
  let ix (i : Fin u.card) := phiIdx ((irEquiv c L) (v i).1) (v i).2
  have hS : S.Nonempty := ⟨ix ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let word (q r : ℕ) (a : Fin q → Fin m) (i : Fin (q+r)) : ℂ × (Fin m → ℂ) :=
    if hi : i.val < r then (1, 0) else (0, Pi.single (a ⟨i.val-r, by omega⟩) 1)
  let raw (q : ℕ) (a : Fin q → Fin m) (N : ℤ) g t := coordV2 S
    (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g (F ∘ a) L N t))
  let frac (q r : ℕ) : ℂ := (r.factorial : ℂ)*(q.factorial : ℂ)/(Nat.factorial (q+r) : ℂ)
  have hRead (N : ℤ) (hM : c ≤ gmt20NativeUVRadius N) (q r : ℕ) (a : Fin q → Fin m) :
      p N (q+r) (word q r a) = frac q r * taylorV2 r (raw q a N) := by
    rw [hWord N q r a]
    rw [packet9UV_physicalTaylor_eq_nativeCumulant D hL N hM (F ∘ a) r hS]
    let V : ℂ := (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal
        (gmt20NativeUVCovariance P packet7C3UVProfile c L N)) fun i : Fin (q+r) =>
          splitAlg (substitute (if hi : i.val < r then
            gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
            else gmt20NativeProfileInsertion P packet7C3UVProfile L N
              ((F ∘ a) ⟨i.val-r, by omega⟩))))))
    change (Nat.factorial (q+r) : ℂ)⁻¹ * V =
      frac q r * (((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * V)
    dsimp [frac]
    field_simp [show (r.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r,
      show (q.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero q,
      show (Nat.factorial (q+r) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (q+r)]
  let E := ℂ × (Fin m → ℂ)
  let T : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((δ : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  have hTApply (x : E) : T x = (x.1, (δ : ℂ) • x.2) := rfl
  let p' (N : ℤ) (n : ℕ) := (p N n).compContinuousLinearMap (fun _ => T)
  have hZero (N : ℤ) (i : Fin 0 → Unit ⊕ Fin m) :
      p' N 0 (packet9UV_jointBasis m ∘ i) = 0 := by
    change p N 0 (fun j => T ((packet9UV_jointBasis m ∘ i) j)) = 0
    rw [show (fun j : Fin 0 => T ((packet9UV_jointBasis m ∘ i) j)) =
        (fun _ => (0 : E)) by funext j; exact Fin.elim0 j, hDiag]
    simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hScale (N : ℤ) (q r : ℕ) (a : Fin q → Fin m) :
      p' N (q+r) (word q r a) = (δ : ℂ)^q * p N (q+r) (word q r a) := by
    let w (i : Fin (q+r)) : ℂ := if i.val < r then 1 else (δ : ℂ)
    have hw (i : Fin (q+r)) : T (word q r a i) = w i • word q r a i := by
      by_cases hi : i.val < r <;> simp [hTApply, word, w, hi]
    have hProd : ∏ i, w i = (δ : ℂ)^q := by
      let e : Fin r ⊕ Fin q ≃ Fin (q+r) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm r q))
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      have hl (i : Fin r) : w (e (.inl i)) = 1 := ite_eq_left i.isLt
      have hr (i : Fin q) : w (e (.inr i)) = (δ : ℂ) :=
        ite_eq_right (show ¬ r+i.val < r by omega)
      simp [hl, hr]
    change p N (q+r) (fun i => T (word q r a i)) = _
    simp_rw [hw]
    change (p N (q+r)).toMultilinearMap (fun i => w i • word q r a i) = _
    rw [MultilinearMap.map_smul_univ, hProd]
    rfl
  have hSorted {l : ℕ} (i : Fin l → Unit ⊕ Fin m) :
      ∃ (q r : ℕ) (h : q+r = l) (a : Fin q → Fin m),
        ∀ N, p' N l (packet9UV_jointBasis m ∘ i) =
          p' N l (word q r a ∘ (finCongr h).symm) := by
    obtain ⟨q, r, e, a, he⟩ := packet9UV_reorder_jointBasisWord i
    have hl : q+r = l := by simpa using Fintype.card_congr e
    subst l
    refine ⟨q, r, rfl, a, fun N => ?_⟩
    have hSym' (x : Fin (q+r) → E) : p' N (q+r) (x ∘ e) = p' N (q+r) x :=
      hSym N (q+r) (fun j => T (x j)) e
    rw [← hSym']
    congr 1
    funext j
    simp only [Function.comp_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, he]
    by_cases hj : j.val < r <;>
      simp [packet9UV_jointBasis, word, hj, Module.Basis.prod_apply, Pi.basisFun_apply]
  have hCut : ∀ᶠ N : ℤ in atTop, c ≤ gmt20NativeUVRadius N := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hN : Tendsto (fun n : ℤ => (n+1).toNat) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun j => ⟨(j : ℤ), fun t ht => ?_⟩
      omega
    filter_upwards [(h.comp hN).eventually_ge_atTop c, eventually_ge_atTop (0 : ℤ)] with n hn hn₀
    simpa only [Function.comp_apply, gmt20NativeUVRadius, ← zpow_natCast,
      Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)] using hn
  refine ⟨p', ?_, ?_, ?_⟩
  · intro N n z
    exact hDiag N n (T z)
  · intro N hn hN n i
    obtain ⟨q, r, hl, a, horder⟩ := hSorted i
    subst n
    by_cases hqr : q+r = 0
    · obtain ⟨rfl, rfl⟩ : q = 0 ∧ r = 0 := by omega
      change ‖p' N 0 (packet9UV_jointBasis m ∘ i)‖ ≤ _
      rw [hZero, norm_zero]
      positivity
    · let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
      rw [horder N]
      change ‖p' N (q+r) (word q r a)‖ ≤ _
      rw [hScale]
      let f (j : Fin (q+r)) : Option (Fin q) :=
        if hi : j.val < r then none else some ⟨j.val-r, by omega⟩
      have hMap (j : Fin (q+r)) :
          (f j).map (packet9BareProfileFourier (J ∘ a) cal) =
            (if hi : j.val < r then none else some (a ⟨j.val-r, by omega⟩)).map F := by
        by_cases hj : j.val < r
        · simp only [f, dite_eq_left hj, Option.map_none]
        · simp only [f, dite_eq_right hj, Option.map_some]
          rfl
      have h := (hb r v hv (J ∘ a) cal).2 N hn hN
      have hMass' : (∑' x : Fin (q+r) → Option ((ℤ × ℤ) × ℤˣ),
          ∏ j, ‖packet9UV_transferAmplitude D L
            ((f j).map (packet9BareProfileFourier (J ∘ a) cal)) (x j)‖) ≤ B^q := by
        simp_rw [hMap]
        exact hMass q r a
      have hT : ‖taylorV2 r (raw q a N)‖ ≤ C*A^(q+r)*B^q :=
        h.trans (mul_le_mul_of_nonneg_left hMass' (by positivity))
      rw [hRead N hN q r a, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_mul]
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul (fracFactorial_norm_le_one q r) hT (norm_nonneg _) zero_le_one)
        (pow_nonneg hδ.le q)
      refine hh.trans_eq ?_
      rw [one_mul]
      calc
        δ^q * (C*A^(q+r)*B^q) = (δ*B)^q * (C*A^(q+r)) := by rw [mul_pow]; ring
        _ = _ := by simp [δ, hBpos.ne']
  · intro n i
    obtain ⟨q, r, hl, a, horder⟩ := hSorted i
    subst n
    by_cases hqr : q+r = 0
    · obtain ⟨rfl, rfl⟩ : q = 0 ∧ r = 0 := by omega
      exact ⟨0, tendsto_const_nhds.congr fun N => (hZero N i).symm⟩
    · let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨z, hz⟩ := (hb r v hv (J ∘ a) cal).1
      change Tendsto (fun N => taylorV2 r (raw q a N)) atTop (𝓝 z) at hz
      refine ⟨(δ : ℂ)^q * (frac q r*z), ((hz.const_mul (frac q r)).const_mul _).congr' ?_⟩
      filter_upwards [hCut] with N hn
      rw [horder N]
      change _ = p' N (q+r) (word q r a)
      rw [hScale, hRead N hn q r a]

end TiltedIsing.Impl.RG.Weak51
