-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import Mathlib.Tactic

/-! # Anchored mass of the running representative at fixed degrees -/

public section

namespace TiltedIsing.Impl.RG

private theorem markedDisplacement_one_le {z : ℤ × ℤ} (hz : z ≠ 0) :
    1 ≤ ‖rgIntegerDisplacement z‖ := by
  rw [rgIntegerDisplacement, Prod.norm_def]
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun hh => hz (Prod.ext h hh)
    have hp : (0 : ℤ) < |z.2| := abs_pos.mpr h'
    apply le_max_of_le_right
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.2 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.2| by omega)
  · have hp : (0 : ℤ) < |z.1| := abs_pos.mpr h
    apply le_max_of_le_left
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.1 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.1| by omega)

/-- The whole anchored mass of each fixed label row of a centered
representative is finite. Away from the zero-weight contact the
absolute moment is bounded below on the lattice. The omitted row
entry itself contributes a single finite term
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRow_anchoredMass_summable_of_weightedCoordinates
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) :
    Summable fun x => sourceAnchoredAreaWeight κ s 0 x * ‖U (2 * k + 2) α x‖ := by
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let i (x : X) : SourceRGRawSourceIndex := ⟨k, α, x⟩
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd (Sigma.mk.inj h).2.eq
  let b := (ρ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) * s ^ (k + jetWordOrder α)
  let d := b * min 1 s
  have hd : 0 < d := mul_pos (by unfold b; positivity) (lt_min zero_lt_one hs)
  let C := (s ^ 2)⁻¹ / d
  have hC : 0 ≤ C := div_nonneg (inv_nonneg.mpr (sq_nonneg s)) hd.le
  let F (x : X) := sourceAnchoredAreaWeight κ s 0 x * ‖U (2 * k + 2) α x‖
  have hF (x : X) : 0 ≤ F x := by unfold F sourceAnchoredAreaWeight jetPositionWeight; positivity
  have hbound (x : X) (hx : x ≠ 0) : F x ≤ C * ‖v (i x)‖ := by
    let m := if k + jetWordOrder α = 0 then s * ∑ j, ‖rgIntegerDisplacement (x j)‖ else 1
    have hm : min 1 s ≤ m := by
      unfold m
      split
      · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
          by_contra! h
          exact hx (funext h)
        have hsum := (markedDisplacement_one_le hj).trans
          (Finset.single_le_sum (f := fun l => ‖rgIntegerDisplacement (x l)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        exact (min_le_right _ _).trans (le_mul_of_one_le_right hs.le hsum)
      · exact min_le_left _ _
    let J := jetPositionWeight κ s (Fin.cons 0 x)
    have hJ : 0 ≤ J := by unfold J jetPositionWeight; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have hw : sourceRGRawAnchoredRemainderWeight 0 κ ρ s (i x) = b * m * J := by
      simp only [i, m, b, J, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
        sourceRGRawSourceWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
    have hmw : 0 ≤ b * m * J := mul_nonneg
      (mul_nonneg hb ((le_min zero_le_one hs.le).trans hm)) hJ
    rw [hv (i x), hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmw]
    change (s ^ 2)⁻¹ * J * ‖U (2 * k + 2) α x‖ ≤ _
    have he : C * d = (s ^ 2)⁻¹ := div_mul_cancel₀ _ hd.ne'
    rw [← he]
    change (C * (b * min 1 s)) * J * ‖U (2 * k + 2) α x‖ ≤
      C * (b * m * J * ‖U (2 * k + 2) α x‖)
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm (mul_nonneg hJ (norm_nonneg _))) hb) hC
  have hsum : Summable (fun x => C * ‖v (i x)‖) :=
    ((show Summable (fun i => ‖v i‖) by simpa using v.2.summable).comp_injective hi).mul_left C
  have hoff : Summable (fun x => if x = 0 then 0 else F x) := hsum.of_nonneg_of_le
    (fun x => by split; exacts [le_rfl, hF x]) (fun x => by
      by_cases hx : x = 0
      · simp only [hx, ite_true]
        exact mul_nonneg hC (norm_nonneg _)
      · simpa only [ite_eq_right hx] using hbound x hx)
  have hcontact : Summable (fun x : X => if x = 0 then F 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun x hx => ite_eq_right (fun h => hx (Finset.mem_singleton.mpr h))
  change Summable F
  exact (hoff.add hcontact).congr fun x => by by_cases hx : x = 0 <;> simp [hx]

/-- At a fixed scale, every weighted representative has finite full
anchored degree mass. For noncontact coordinates disc weight is paid
by the remainder weight with one common scale-dependent factor. The
finitely many missing local contacts are summed at degree two. This
mass is used for signed interchanges at a fixed shell
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceRepresentative_discMass_of_weightedCoordinates
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) :
    Summable fun i : SourceRGRawSourceIndex =>
      hmsosSampledSourceDiscWeight κ ρ s 0 ⟨2 * i.1 + 2, i.2⟩ *
        ‖U (2 * i.1 + 2) i.2.1 i.2.2‖ := by
  classical
  let M (i : SourceRGRawSourceIndex) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 ⟨2 * i.1 + 2, i.2⟩ * ‖U (2 * i.1 + 2) i.2.1 i.2.2‖
  let contact (i : SourceRGRawSourceIndex) := i.1 + jetWordOrder i.2.1 = 0 ∧ i.2.2 = 0
  let d := s * min 1 s
  have hd : 0 < d := mul_pos hs (lt_min zero_lt_one hs)
  have hM (i : SourceRGRawSourceIndex) : 0 ≤ M i := by
    unfold M hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hdom (i : SourceRGRawSourceIndex) (hi : ¬ contact i) : M i ≤ d⁻¹ * ‖v i‖ := by
    obtain ⟨k, α, x⟩ := i
    let b := (ρ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) * s ^ (k + jetWordOrder α)
    let J := jetPositionWeight κ s (Fin.cons 0 x)
    let m := if k + jetWordOrder α = 0 then s * ∑ j, ‖rgIntegerDisplacement (x j)‖ else 1
    have hm : min 1 s ≤ m := by
      unfold m
      split
      · rename_i hh
        have hx : x ≠ 0 := fun hx => hi ⟨hh, hx⟩
        obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by by_contra! h; exact hx (funext h)
        have hsum := (markedDisplacement_one_le hl).trans (Finset.single_le_sum
          (f := fun j => ‖rgIntegerDisplacement (x j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l))
        exact (min_le_right _ _).trans (le_mul_of_one_le_right hs.le hsum)
      · exact min_le_left _ _
    have hw : sourceRGRawAnchoredRemainderWeight 0 κ ρ s ⟨k, α, x⟩ = b * m * J := by
      simp only [b, m, J, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
        sourceRGRawSourceWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
    have hJ : 0 ≤ J := by unfold J jetPositionWeight; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have hbox : d * hmsosSampledSourceDiscWeight κ ρ s 0 ⟨2 * k + 2, α, x⟩ = b * min 1 s * J := by
      have H : (Real.sqrt s) ^ (2 * k + 2) = s ^ k * s := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, Real.sq_sqrt hs.le, pow_succ]
      unfold d hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight b J
      simp only [mul_pow]
      rw [H, pow_add s k (jetWordOrder α)]
      field_simp [hs.ne']
    apply (le_inv_mul_iff₀ hd).mpr
    change d * (hmsosSampledSourceDiscWeight κ ρ s 0 ⟨2 * k + 2, α, x⟩ * _) ≤ ‖v ⟨k, α, x⟩‖
    rw [hv, hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hb ((le_min zero_le_one hs.le).trans hm)) hJ), ← mul_assoc, hbox]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb) hJ) (norm_nonneg _)
  have hOff : Summable (fun i => if contact i then 0 else M i) := by
    have hV : Summable fun i => ‖v i‖ := by simpa using v.2.summable
    refine (hV.mul_left d⁻¹).of_nonneg_of_le (fun i => by split; exacts [le_rfl, hM i]) ?_
    intro i
    by_cases hi : contact i
    · simp only [hi, ite_true]; positivity
    · exact (ite_eq_right hi).trans_le (hdom i hi)
  let contacts : Finset SourceRGRawSourceIndex :=
    Finset.univ.image (fun α : Fin 2 → JetLeg => ⟨0, α, 0⟩)
  have hOn : Summable (fun i => if contact i then M i else 0) := by
    apply summable_of_ne_finset_zero (s := contacts)
    rintro ⟨k, α, x⟩ hi
    apply ite_eq_right
    rintro ⟨hk, hx⟩
    change k + jetWordOrder α = 0 at hk
    change x = 0 at hx
    have hk' : k = 0 := by omega
    subst k
    subst x
    exact hi (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩)
  change Summable M
  exact (hOff.add hOn).congr fun i => by by_cases hi : contact i <;> simp [hi]

end TiltedIsing.Impl.RG
