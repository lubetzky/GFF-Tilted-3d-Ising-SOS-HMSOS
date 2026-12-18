-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedConstruction

/-! # Compatible linear prices for the stopped induction -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A single disc makes the actual, auxiliary and restored-atom
prices small. The degree reserves and the quartic bound precede
the disc and the coupling. -/
theorem stagedStopped_linearPrices_of_quarticCap
    (s ρ ρplus A₀ C K e a eK η : ℝ) (T CK : ℝ≥0∞)
    (hs : 0 < s) (hA₀ : 0 ≤ A₀) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (he : 0 < e) (ha : 0 < a) (heK : 0 < eK) (hη : 0 < η)
    (hT : T < ⊤) (hCK : CK < ⊤) :
    ∃ A ≥ A₀, ∃ M > (0 : ℝ), ∃ d > (0 : ℝ), ∀ g : ℝ, 0 < |g| → |g| < d →
      let m := M*|g|
      let cap := ENNReal.ofReal (m/2)
      let x := ENNReal.ofReal (A*|g|)
      let t := 2*(cap+cap)+x
      let σ := (2 : ℝ)^(-(3/4 : ℝ))
      0 < m ∧ m ≤ e ∧ ENNReal.ofReal (C*|g|) ≤ cap ∧ x ≤ ENNReal.ofReal a ∧
      t ≤ ENNReal.ofReal eK ∧ T*(6*t) ≤ 1/2 ∧ CK*x ≤ ENNReal.ofReal (min η (1/201)) ∧
      ENNReal.ofReal (ρ^4/s^2 * (K*|g|)) ≤ (1-ENNReal.ofReal σ)*x ∧
      ENNReal.ofReal (ρplus^4/s^2 * (K*|g|)) < cap := by
  let σ := (2 : ℝ)^(-(3/4 : ℝ))
  have hσ : 0 ≤ σ := Real.rpow_nonneg (by norm_num) _
  have hσ₁ : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let B := ρ^4/s^2*K
  let Bplus := ρplus^4/s^2*K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBplus : 0 ≤ Bplus := by dsimp [Bplus]; positivity
  let A := max A₀ (B/(1-σ))
  have hA : 0 ≤ A := hA₀.trans (le_max_left ..)
  let M := 2*(1+C+Bplus)
  have hM : 0 < M := by dsimp [M]; positivity
  let S := 2*M+A
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let E := min e (min a (min eK (min (min η (1/201)) (1/2))))
  have hE : 0 < E := lt_min he (lt_min ha (lt_min heK (lt_min (lt_min hη (by norm_num)) (by norm_num))))
  let D := 1+M+A+S+6*T.toReal*S+CK.toReal*A
  have hTK : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have hCK' : 0 ≤ CK.toReal := ENNReal.toReal_nonneg
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨A,le_max_left ..,M,hM,E/D,div_pos hE hD,?_⟩
  intro g hg hg' m cap x t σ'
  have hTiny (c : ℝ) (hc : c ≤ D) : c*|g| ≤ E :=
    (mul_le_mul_of_nonneg_right hc hg.le).trans
      (by simpa only [mul_comm D] using ((lt_div_iff₀ hD).mp hg').le)
  have hm : m ≤ E := hTiny M (by dsimp [D]; nlinarith)
  have hx : A*|g| ≤ E := hTiny A (by dsimp [D]; nlinarith)
  have ht : S*|g| ≤ E := hTiny S (by dsimp [D]; nlinarith)
  have htT : 6*T.toReal*S*|g| ≤ E := hTiny _ (by dsimp [D]; nlinarith)
  have hxK : CK.toReal*A*|g| ≤ E := hTiny _ (by dsimp [D]; nlinarith)
  have htEq : t = ENNReal.ofReal (S*|g|) := by
    have hm' : 0 ≤ m/2 := (half_pos (mul_pos hM hg)).le
    dsimp only [t,cap,x]
    rw [← ENNReal.ofReal_add hm' hm',← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hA hg.le)]
    congr 1
    dsimp [S,m]
    ring
  have hCC : C*|g| ≤ m/2 := by
    have hh : C ≤ M/2 := by dsimp [M]; linarith
    exact (mul_le_mul_of_nonneg_right hh hg.le).trans_eq (by dsimp [m]; ring)
  have hBB : B ≤ (1-σ)*A := by
    simpa only [mul_comm A] using
      (div_le_iff₀ (sub_pos.mpr hσ₁)).mp (show B/(1-σ) ≤ A from le_max_right ..)
  have hBB' : Bplus*|g| < m/2 := by
    have hh : Bplus < M/2 := by dsimp [M]; linarith
    exact (mul_lt_mul_of_pos_right hh hg).trans_eq (by dsimp [m]; ring)
  refine ⟨mul_pos hM hg,hm.trans (min_le_left ..),ENNReal.ofReal_le_ofReal hCC,
    ENNReal.ofReal_le_ofReal (hx.trans ((min_le_right ..).trans (min_le_left ..))),?_,?_,?_,?_,?_⟩
  · rw [htEq]
    exact ENNReal.ofReal_le_ofReal (ht.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))))
  · rw [htEq, ← ENNReal.ofReal_toReal hT.ne, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (6 : ℝ)), ← ENNReal.ofReal_mul hTK]
    have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
        ENNReal.ofReal_ofNat, one_div]
    rw [← hHalf]
    exact ENNReal.ofReal_le_ofReal ((by simpa only [mul_assoc,mul_left_comm,mul_comm] using htT :
      T.toReal*(6*(S*|g|)) ≤ E).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans (min_le_right ..)))))
  · dsimp only [x]
    rw [← ENNReal.ofReal_toReal hCK.ne, ← ENNReal.ofReal_mul hCK']
    exact ENNReal.ofReal_le_ofReal ((by simpa only [mul_assoc] using hxK :
      CK.toReal*(A*|g|) ≤ E).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans (min_le_left ..)))))
  · change _ ≤ (1-ENNReal.ofReal σ)*ENNReal.ofReal (A*|g|)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hσ,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hσ₁.le)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [B,mul_assoc] using (mul_le_mul_of_nonneg_right hBB hg.le)
  · change ENNReal.ofReal (ρplus^4/s^2 * (K*|g|)) < ENNReal.ofReal (m/2)
    refine (ENNReal.ofReal_lt_ofReal_iff (half_pos (mul_pos hM hg))).mpr ?_
    simpa only [Bplus,mul_assoc] using hBB'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
