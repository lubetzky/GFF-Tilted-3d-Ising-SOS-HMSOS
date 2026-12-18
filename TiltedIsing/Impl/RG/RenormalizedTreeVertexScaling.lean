-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeEnvelope
import Mathlib.Tactic

/-!
# Exact scale factors at one renormalized vertex

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These identities separate the dimensional bookkeeping
from the spatial contraction estimate. No bound on a kernel is asserted
by a numerical scale identity.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Rescaling a child engineering mass and its localization gain produces
exactly the desired child exponent. The normalization loss is retained
as its own factor (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTree_child_scale_identity
    (f : ℕ) (σ τ loss : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    renormalizedTreeEngineeringMass f τ *
      (σ / τ) ^ (shortMemoryLocalizationGain f : ℝ) *
      (σ / τ) ^ (-(loss * f)) =
    renormalizedTreeEngineeringMass f σ *
      (σ / τ) ^ ((f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f) := by
  have hr := div_pos hσ hτ
  unfold renormalizedTreeEngineeringMass
  rw [mul_assoc, ← Real.rpow_add hr]
  have he : (f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f =
      ((shortMemoryLocalizationGain f : ℝ) + -(loss * f)) - (2 - (f : ℝ) / 2) := by ring
  rw [he, Real.rpow_sub hr]
  simp only [Real.div_rpow hσ.le hτ.le]
  field_simp

/-- A common initial scale makes the physical scale ratio exactly the
dyadic gap. Keeping D fixed is essential: shell data at different scales
must use the same initial cutoff radius (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTree_scale_ratio (D : InfraredShellData) (h k : ℕ) (hk : k ≤ h) :
    infraredScale D h / infraredScale D k = (2 : ℝ) ^ (-((h - k : ℕ) : ℝ)) := by
  have he : h = k + (h - k) := by omega
  rw [infraredScale, infraredScale, he, pow_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  have hd := ne_of_gt D.dStar.property
  field_simp
  simp

/-- The complete child factor equals the gap factor used by the envelope
induction, with no change to the exponent or normalization loss. -/
theorem renormalizedTree_child_scale_eq_gap
    (D : InfraredShellData) (h k f : ℕ) (hk : k ≤ h) (loss : ℝ) :
    renormalizedTreeEngineeringMass f (infraredScale D k) *
      (infraredScale D h / infraredScale D k) ^ (shortMemoryLocalizationGain f : ℝ) *
      (infraredScale D h / infraredScale D k) ^ (-(loss * f)) =
    renormalizedTreeEngineeringMass f (infraredScale D h) *
      renormalizedTreeEnvelopeGap loss f (h - k) := by
  rw [renormalizedTree_child_scale_identity f _ _ loss
    (by simp [infraredScale, D.dStar.property])
    (by simp [infraredScale, D.dStar.property]), renormalizedTree_scale_ratio D h k hk]
  unfold renormalizedTreeEnvelopeGap
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

/-- The occurrence partition supplies the field-count identity used in
power counting. It is derived from the actual words, not assumed as a
separate degree constraint (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertex_total_child_degree
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) :
    (∑ i, (a.words i).length) = q + q + n := by
  have hp := a.partition.length_eq
  simp only [List.length_flatten, List.map_map, List.length_finRange] at hp
  have hs := ((Finset.sort_perm_toList (s := (Finset.univ : Finset (Fin (s + 1))))
    (r := (· ≤ ·))).map (fun i => (a.words i).length)).sum_eq
  rw [Finset.sum_map_toList] at hs
  exact hs.symm.trans hp

/-- Gram pairs cost σ^(q-s), spanning shell rows cost σ^(-s),
and the child engineering masses leave precisely the root mass.
All degree dependence is retained; s≤q comes from an actual BBF history.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertex_engineering_balance
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (hsq : s ≤ q) (σ : ℝ) (hσ : 0 < σ) :
    σ ^ ((q - s : ℕ) : ℝ) * σ ^ (-(s : ℝ)) *
      (∏ i, renormalizedTreeEngineeringMass (a.words i).length σ) =
        renormalizedTreeEngineeringMass n σ := by
  unfold renormalizedTreeEngineeringMass
  rw [← Real.rpow_sum_of_pos hσ, ← Real.rpow_add hσ, ← Real.rpow_add hσ]
  congr 1
  have hd : (∑ i, ((a.words i).length : ℝ)) = (q : ℝ) + q + n := by
    exact_mod_cast renormalizedVertex_total_child_degree a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hsq, Nat.cast_add,
    Nat.cast_one]
  rw [← Finset.sum_div, hd]
  ring

end TiltedIsing.Impl.RG
