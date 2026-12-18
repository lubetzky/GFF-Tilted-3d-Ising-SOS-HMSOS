-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalCover
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalShape
public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import Mathlib.Tactic

/-! # Simultaneous reciprocal grid tests with conserved momentum -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped BigOperators Topology

private theorem signedMomentum_sum_affine {n : ℕ} (α : Fin n → Fin 4)
    (hbal : InfraredBalancedLabels α) (base : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    (∑ i, infraredSignedMomentum (α i) (base + z i)) =
      ∑ i, infraredSignedMomentum (α i) (z i) := by
  classical
  have hodd (i : Fin n) : (α i).val % 2 ≠ 0 ↔ (α i).val % 2 = 1 := by omega
  have hbase : (∑ i, infraredSignedMomentum (α i) base) = 0 := by
    unfold infraredSignedMomentum
    rw [Finset.sum_ite]
    simp only [hodd, Finset.sum_const]
    unfold InfraredBalancedLabels at hbal
    rw [hbal, smul_neg, add_neg_cancel]
  have hsplit (i : Fin n) : infraredSignedMomentum (α i) (base + z i) =
      infraredSignedMomentum (α i) base + infraredSignedMomentum (α i) (z i) := by
    unfold infraredSignedMomentum
    split_ifs <;> simp [add_comm]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hbase, zero_add]

private theorem signedDualCell_sum {n : ℕ} (B : RGPeriodBasis) (τ : AddChar (ℤ × ℤ) ℂ)
    (α : Fin n → Fin 4) (hbal : InfraredBalancedLabels α)
    (m : Fin n → ℤ × ℤ) :
    coefficientRgPeriodPairing B
        (∑ i, infraredSignedMomentum (α i) (coefficientRgDualCellCenter B τ 0 (m i))) =
      coefficientRgBrillouinShift (∑ i, if (α i).val % 2 = 0 then m i else -m i) := by
  let U := coefficientRgPeriodPairing B
  let b := U (infraredCharacterMomentum τ)
  let v := coefficientRgBrillouinShift
  let f : (ℤ × ℤ) →+ (ℝ × ℝ) :=
    { toFun := v
      map_zero' := by simp [v, coefficientRgBrillouinShift]
      map_add' := by intro x y; ext <;> simp [v, coefficientRgBrillouinShift, mul_add] }
  have hterm (i : Fin n) :
      U (infraredSignedMomentum (α i) (coefficientRgDualCellCenter B τ 0 (m i))) =
        infraredSignedMomentum (α i) (b + v (m i)) := by
    have he : U (coefficientRgDualCellCenter B τ 0 (m i)) = b + v (m i) := by
      simp [coefficientRgDualCellCenter, U, b, v]
    unfold infraredSignedMomentum
    split_ifs <;> simp only [map_neg, he]
  change U (∑ i, _) = f (∑ i, _)
  rw [map_sum, map_sum]
  simp_rw [hterm]
  rw [signedMomentum_sum_affine α hbal]
  apply Finset.sum_congr rfl
  intro i _
  change infraredSignedMomentum (α i) (f (m i)) =
    f (if (α i).val % 2 = 0 then m i else -m i)
  unfold infraredSignedMomentum
  split_ifs <;> simp

/-- A balanced reciprocal tuple can be approximated by a word on the
same shifted grid, preserving its signed physical total exactly.
Only one mode is corrected after choosing the individual nearest cells.
At a fixed degree the error is bounded by the bounded-shape mesh times
the degree, uniformly in the twist (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgReciprocalWord_approx_of_balanced
    (T : RGTorusShape) {C : ℝ} (hC : 0 < C) (hshape : rgTorusShapeNorm T ≤ C)
    (τ : AddChar (ℤ × ℤ) ℂ) {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (hbal : InfraredBalancedLabels α) (k : Fin (n + 1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredSignedMomentum (α i) (k i))) :
    ∃ m : Fin (n + 1) → ℤ × ℤ,
      let k' := fun i => coefficientRgDualCellCenter T.basis τ 0 (m i)
      (∑ i, infraredSignedMomentum (α i) (k' i)) =
        (∑ i, infraredSignedMomentum (α i) (k i)) ∧
      ∀ i, dist (k' i) (k i) ≤ (n + 1 : ℝ) * (2 * Real.pi * C / (T.scale : ℝ)) := by
  classical
  let U := coefficientRgPeriodPairing T.basis
  let mesh := 2 * Real.pi * C / (T.scale : ℝ)
  let z := fun i => infraredSignedMomentum (α i) (k i)
  have hmesh : 0 ≤ mesh := by positivity
  have hn : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose m hm using fun i => exists_mem_coefficientRgReciprocalCell_dual T.basis τ 0 (k i)
  let center := coefficientRgDualCellCenter T.basis τ 0
  let w (i : Fin (n + 1)) := infraredSignedMomentum (α i) (center (m i))
  have hnear (i : Fin (n + 1)) : dist (center (m i)) (k i) ≤ mesh := by
    rw [dist_comm]
    exact (coefficientRgReciprocalCell_bounded_shape T hC hshape _).2.1 _ (hm i)
  have hd (i : Fin (n + 1)) : ‖w i - z i‖ ≤ mesh := by
    have hh := hnear i
    rw [dist_eq_norm] at hh
    unfold w z infraredSignedMomentum
    split_ifs <;> simpa only [neg_sub_neg, norm_sub_rev] using hh
  obtain ⟨a, b, hab⟩ := hrec
  let total : ℤ × ℤ :=
    (T.basis.a * a + T.basis.c * b, T.basis.b * a + T.basis.d * b)
  have htotal : U (∑ i, z i) = coefficientRgBrillouinShift total := by
    change U (∑ i, infraredSignedMomentum (α i) (k i)) = _
    rw [hab]
    change ((2 * Real.pi * (a : ℝ)) * T.basis.a +
      (2 * Real.pi * (b : ℝ)) * T.basis.c,
      (2 * Real.pi * (a : ℝ)) * T.basis.b +
      (2 * Real.pi * (b : ℝ)) * T.basis.d) = coefficientRgBrillouinShift total
    ext <;> simp [total, coefficientRgBrillouinShift] <;> ring
  let signed (i : Fin (n + 1)) (u : ℤ × ℤ) :=
    if (α i).val % 2 = 0 then u else -u
  let m₀ := signed 0 (total - ∑ i : Fin n, signed i.succ (m i.succ))
  let m' : Fin (n + 1) → ℤ × ℤ := Fin.cons m₀ (fun i => m i.succ)
  have hid (u : ℤ × ℤ) : signed 0 (signed 0 u) = u := by
    unfold signed
    split_ifs <;> simp
  have hsum : (∑ i, signed i (m' i)) = total := by
    rw [Fin.sum_univ_succ]
    change signed 0 m₀ + (∑ i : Fin n, signed i.succ (m i.succ)) = total
    unfold m₀
    rw [hid, sub_add_cancel]
  let w' (i : Fin (n + 1)) := infraredSignedMomentum (α i) (center (m' i))
  have htotal' : (∑ i, w' i) = ∑ i, z i := by
    apply U.injective
    rw [signedDualCell_sum T.basis τ α hbal, htotal]
    change coefficientRgBrillouinShift (∑ i, signed i (m' i)) = _
    rw [hsum]
  refine ⟨m', htotal', ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hc : w' 0 - z 0 = ∑ j : Fin n, (z j.succ - w j.succ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at htotal'
      have he : (∑ j : Fin n, w' j.succ) = ∑ j : Fin n, w j.succ := rfl
      rw [he] at htotal'
      rw [Finset.sum_sub_distrib]
      calc
        _ = (w' 0 + ∑ j : Fin n, w j.succ) - (∑ j : Fin n, w j.succ) - z 0 := by abel
        _ = _ := by rw [htotal']; abel
    have hr : ‖w' 0 - z 0‖ ≤ (n : ℝ) * mesh := by
      rw [hc]
      calc
        _ ≤ ∑ j : Fin n, ‖z j.succ - w j.succ‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, mesh :=
          Finset.sum_le_sum fun j _ => by rw [norm_sub_rev]; exact hd j.succ
        _ = _ := by simp [nsmul_eq_mul]
    have hdist : dist (center (m' 0)) (k 0) = ‖w' 0 - z 0‖ := by
      rw [dist_eq_norm]
      unfold w' z infraredSignedMomentum
      split_ifs
      · rfl
      · rw [neg_sub_neg, norm_sub_rev]
    rw [hdist]
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) hmesh)
  · change dist (center (m j.succ)) (k j.succ) ≤ _
    exact (hnear j.succ).trans (le_mul_of_one_le_left hmesh hn)

/-- An interior adapted-shell test has reciprocal test words on every
sufficiently large torus of a cofinal bounded-shape family, with all
momenta converging jointly. Varying the twist does not affect the
approximation bound (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgReciprocalWord_tendsto_of_cofinal
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape)
    {C : ℝ} (hC : 0 < C) (hshape : ∀ v, rgTorusShapeNorm (T v) ≤ C)
    (hscale : Tendsto (fun v => ((T v).scale : ℝ)) l atTop)
    (τ : ι → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (hbal : InfraredBalancedLabels α) (q : Fin (n + 1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α q i))
    (hinside : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell j) :
    ∃ (χ : (v : ι) → Fin (n + 1) → AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice (T v).basis) ℂ)
      (wind : ι → Fin (n + 1) → ℤ × ℤ),
      let q' (v : ι) (i : Fin (n + 1)) :=
        infraredCharacterMomentum
          (infraredShiftedCharacter (rgPeriodLattice (T v).basis) (τ v) (χ v i)) +
          coefficientRgBrillouinShift (wind v i) - D.shell.p (infraredLabelFlavor (α i))
      Tendsto q' l (𝓝 q) ∧
      (∀ v, (∑ i, infraredPhysicalMomenta D.shell.p α (q' v) i) =
        ∑ i, infraredPhysicalMomenta D.shell.p α q i) ∧
      ∀ᶠ v in l, ∀ i, momentumNorm (D.A (q' v i)) < 2 * infraredScale D.shell j := by
  classical
  let p := fun i => D.shell.p (infraredLabelFlavor (α i))
  let k := fun i => p i + q i
  choose m hm using fun v => coefficientRgReciprocalWord_approx_of_balanced
    (T v) hC (hshape v) (τ v) α hbal k hrec
  let k' (v : ι) (i : Fin (n + 1)) :=
    coefficientRgDualCellCenter (T v).basis (τ v) 0 (m v i)
  choose χ wind hgrid using fun v i => exists_coefficientRgShiftedMomentum_of_dual_label
    (T v).basis (τ v) (hτ v) (m v i)
  have he (v : ι) (i : Fin (n + 1)) : k' v i =
      infraredCharacterMomentum
        (infraredShiftedCharacter (rgPeriodLattice (T v).basis) (τ v) (χ v i)) +
        coefficientRgBrillouinShift (wind v i) := by
    simpa only [k', coefficientRgDualCellCenter, sub_zero] using hgrid v i
  refine ⟨χ, wind, ?_⟩
  simp only [← he]
  have hmesh : Tendsto (fun v => (n + 1 : ℝ) * (2 * Real.pi * C / ((T v).scale : ℝ)))
      l (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop hscale
        (a := 2 * Real.pi * C)).const_mul (n + 1 : ℝ)
  have ht (i : Fin (n + 1)) : Tendsto (fun v => k' v i - p i) l (𝓝 (q i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun v => ?_) hmesh
    rw [show q i = k i - p i by simp [k, add_comm], dist_sub_right]
    exact (hm v).2 i
  refine ⟨tendsto_pi_nhds.mpr ht, ?_, ?_⟩
  · intro v
    have hpoint (i : Fin (n + 1)) : p i + (k' v i - p i) = k' v i := by abel
    change (∑ i, infraredSignedMomentum (α i) (p i + (k' v i - p i))) =
      ∑ i, infraredSignedMomentum (α i) (k i)
    simp_rw [hpoint]
    exact (hm v).1
  · apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun x : ℝ × ℝ => momentumNorm (D.A x)) :=
      (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
    exact ((hc.tendsto _).comp (ht i)).eventually_lt tendsto_const_nhds (hinside i)

end TiltedIsing.Impl.RG
