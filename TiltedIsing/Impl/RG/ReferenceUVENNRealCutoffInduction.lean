-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCutoffInduction
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Cutoff memory induction for finite variation norms -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Apply the real cutoff induction to finite extended nonnegative
norms without any subtraction of infinite masses. -/
theorem referenceUV_cutoff_decay_of_ennreal_recurrences
    (N : ℕ) (B a u : ℝ) (I D A : ℕ → ℝ≥0∞)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hu₀ : 0 ≤ u) (hu : u ≤ (3/4 : ℝ)^N)
    (hsmall : a*(1+(35/16)*B) ≤ B/16)
    (hI : ∀ k ≤ N, I k ≠ ⊤) (hD : ∀ k ≤ N, D k ≠ ⊤) (hAf : ∀ k ≤ N, A k ≠ ⊤)
    (hinit : I 0+D 0 ≤ ENNReal.ofReal B) (hA : A 0 = 0)
    (hmem : ∀ k < N, A (k+1) = I k+D k+A k/4)
    (hirr : ∀ k < N, I (k+1) ≤ (11/16 : ℝ≥0∞)*(I k+D k))
    (hdang : ∀ k < N, D (k+1) ≤ ENNReal.ofReal a*(I (k+1)+ENNReal.ofReal u+A (k+1))) :
    ∀ k ≤ N, I k+D k ≤ ENNReal.ofReal (B*(3/4 : ℝ)^k) := by
  have hi₀ := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hI 0 (by omega), hD 0 (by omega)⟩)
    ENNReal.ofReal_ne_top).mpr hinit
  rw [ENNReal.toReal_add (hI 0 (by omega)) (hD 0 (by omega)), ENNReal.toReal_ofReal hB] at hi₀
  have hm (k : ℕ) (hk : k < N) :
      (A (k+1)).toReal = (I k).toReal+(D k).toReal+(A k).toReal/4 := by
    have hf : I k+D k ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI k hk.le,hD k hk.le⟩
    have hAf' : A k/4 ≠ ⊤ := ENNReal.div_ne_top (hAf k hk.le) (by norm_num)
    rw [hmem k hk, ENNReal.toReal_add hf hAf', ENNReal.toReal_add (hI k hk.le) (hD k hk.le),
      ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hi (k : ℕ) (hk : k < N) : (I (k+1)).toReal ≤ (11/16 : ℝ)*((I k).toReal+(D k).toReal) := by
    have hf : I k+D k ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI k hk.le,hD k hk.le⟩
    have h := (ENNReal.toReal_le_toReal (hI (k+1) (by omega))
      (ENNReal.mul_ne_top (by finiteness) hf)).mpr (hirr k hk)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_add
      (hI k hk.le) (hD k hk.le)] using h
  have hd (k : ℕ) (hk : k < N) : (D (k+1)).toReal ≤ a*((I (k+1)).toReal+u+(A (k+1)).toReal) := by
    have hk' : k+1 ≤ N := by omega
    have hf : I (k+1)+ENNReal.ofReal u ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI _ hk',ENNReal.ofReal_ne_top⟩
    have h := (ENNReal.toReal_le_toReal (hD _ hk') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hf,hAf _ hk'⟩))).mpr (hdang k hk)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_add hf (hAf _ hk'),
      ENNReal.toReal_add (hI _ hk') ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hu₀] using h
  have H := referenceUV_cutoff_decay_of_recurrences N B a u (fun k => (I k).toReal)
    (fun k => (D k).toReal) (fun k => (A k).toReal) hB ha hu hsmall hi₀
    (by rw [hA, ENNReal.toReal_zero]) hm hi hd
  intro k hk
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hI k hk,hD k hk⟩) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add (hI k hk) (hD k hk), ENNReal.toReal_ofReal (by positivity)]
  exact H k hk

end TiltedIsing.Impl.RG
